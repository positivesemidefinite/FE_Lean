"""Local format checks only. Run after choosing the repository license."""
from pathlib import Path
import json, re, sys
root = Path(__file__).resolve().parent
problems = []
files = [p for p in root.rglob('*.lean') if not {'.git','.lake'}.intersection(p.parts)]
for p in files:
    s = p.read_text()
    if p.is_symlink() or not s.startswith('module\n') or len(s.splitlines()) > 10000:
        problems.append(str(p.relative_to(root)))
    if p.name != 'Challenge.lean' and re.search(r'\b(sorry|admit|native_decide|axiom)\b',s):
        problems.append('Inspect proof dependencies in '+str(p.relative_to(root)))
c = (root/'Challenge.lean').read_text()
if len(c.splitlines()) > 1000 or len(c.encode()) > 102400 or len(re.findall(r'\bsorry\b', c)) != 1:
    problems.append('Challenge size or hole count')
if any(not m.startswith('Mathlib.') for m in re.findall(r'^(?:public )?import (\S+)', c, re.M)):
    problems.append('Challenge imports')
cfg = json.loads((root/'comparator.json').read_text())
for k in ['challenge_module','solution_module']:
    src = (root/(cfg[k]+'.lean')).read_text()
    for name in cfg['theorem_names']:
        if 'theorem '+name+' : CompactFE.Target.Theorem41' not in src:
            problems.append('Missing target in '+cfg[k])
manifest = json.loads((root/'lake-manifest.json').read_text())
if any(not re.fullmatch('[a-f0-9]{40}',p['rev']) for p in manifest['packages']):
    problems.append('Dependency pin')
print(len(files),'Lean files,',len(c.splitlines()),'Challenge lines,',len(c.encode()),'bytes')
if not (root/'LICENSE').is_file() or 'license: null' in (root/'formalization.yaml').read_text():
    problems.append('Repository license pending. Add LICENSE and set project.license.')
for msg in problems:
    print(msg)
sys.exit(bool(problems))
