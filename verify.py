"""Recheck the project offline with Lean 4.36.0-rc1 and a built mathlib package tree."""
import argparse
import concurrent.futures
import os
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parent
os.chdir(root)
imports = {}
def source(name):
    return Path(name.replace('.', '/') + '.lean')

def visit(name):
    if name in imports or name.startswith('Mathlib.') or name == 'Mathlib':
        return
    path = source(name)
    if not path.is_file():
        raise FileNotFoundError(path)
    body = path.read_text()
    if re.search(r'\b(sorry|admit|native_decide|axiom)\b', body):
        raise ValueError(f'Check proof dependencies in {path}')
    imports[name] = set()
    for dep in re.findall(r'^(?:public )?(?:meta )?import\s+([\w.]+)', body, re.MULTILINE):
        if not (dep.startswith(('Mathlib.', 'Lean.', 'Std.', 'Init.')) or dep in ('Mathlib','Lean','Std','Init')):
            visit(dep)
            imports[name].add(dep)

def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('packages', type=Path, nargs='?', default=Path('.lake/packages'))
    parser.add_argument('--jobs', type=int, default=3)
    parser.add_argument("--out",type=Path,help="Use a new empty directory and retain the checked modules")
    parser.add_argument('--files', action='store_true')
    parser.add_argument('--replay', action='store_true',help='Replay the project in a new Lean kernel after compilation')
    args = parser.parse_args()
    visit('Audit')
    if args.files:
        for name in sorted(imports):
            print(source(name))
        return
    version = subprocess.check_output(['lean','--version'], text=True).strip()
    print(version, flush=True)
    if 'version 4.36.0-rc1' not in version:
        raise RuntimeError('Expected Lean 4.36.0-rc1 on PATH')
    packages = args.packages.resolve()
    deps = sorted(packages.glob('*/.lake/build/lib/lean'))
    if not (packages/'mathlib/.lake/build/lib/lean/Mathlib.olean').is_file():
        raise RuntimeError('Expected built mathlib in ' + str(packages))
    print(f'Checking {len(imports)} modules in a clean output directory', flush=True)
    import contextlib
    if args.out:
        args.out.mkdir(parents=True,exist_ok=False)
    with (contextlib.nullcontext(str(args.out.resolve())) if args.out else tempfile.TemporaryDirectory(prefix="check-fe-")) as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[tmp]+deps)))
        def compile_one(name):
            dest = Path(tmp)/source(name).with_suffix('.olean')
            dest.parent.mkdir(parents=True,exist_ok=True)
            p = subprocess.run(['lean','-o',str(dest),str(source(name))],env=env,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT,text=True)
            if p.returncode or 'sorryAx' in p.stdout or 'declaration uses' in p.stdout:
                print(p.stdout,flush=True)
                raise RuntimeError('Check failed in ' + name)
            if name == 'Audit':
                print(p.stdout,flush=True)
                allowed = {"propext", "Classical.choice", "Quot.sound"}
                checked = re.findall(r"depends on axioms: \[([^\]]*)\]", p.stdout)
                if len(checked) != source("Audit").read_text().count("#print axioms"):
                    raise RuntimeError("Missing axiom report")
                for group in checked:
                    unexpected = set(map(str.strip, group.split(","))) - allowed
                    if unexpected:
                        raise RuntimeError(f"Unexpected axiom dependencies: {unexpected}")
        done = set()
        running = {}
        with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
            while len(done) != len(imports):
                for name, depset in reversed(list(imports.items())):
                    if len(running) >= args.jobs:
                        break
                    if name not in done and name not in running.values() and depset <= done:
                        running[pool.submit(compile_one, name)] = name
                if not running:
                    raise RuntimeError('Circular imports')
                for f in concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED).done:
                    f.result()
                    name = running.pop(f)
                    done.add(name)
                    print(f'{len(done)}/{len(imports)} {name}',flush=True)
        if args.replay:
            import replay
            replay.run(env)
    print('All checks completed.',flush=True)

if __name__ == '__main__':
    run()
