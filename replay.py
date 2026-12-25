"""Replay the locally compiled import closure of Audit in a new Lean kernel."""
from pathlib import Path
import re
import subprocess
import tempfile
import verify


def run(env=None):
    verify.visit('Audit')
    modules = set(verify.imports)
    external = set()
    for mod in modules:
        external.update(re.findall(r'^(?:public )?(?:meta )?import\s+([\w.]+)',
                                   verify.source(mod).read_text(), re.MULTILINE))
    external -= modules
    with tempfile.TemporaryDirectory(prefix='kernel-fe-') as tmp:
        base, local = (Path(tmp) / s for s in ('base', 'local'))
        for dest, names in ((base, external), (local, modules)):
            dest.write_text('\n'.join(sorted(names)) + '\n')
        subprocess.run(['lean', '--run', 'Replay.lean', str(base), str(local)], env=env, check=True)


if __name__ == '__main__':
    run()
