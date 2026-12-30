"""From lean/, run lake env python3 -IB ../verification/check.py in a clean checkout."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys

def require(test, message):
    if not test:
        raise RuntimeError(message)

def run(*args):
    print('+',*args,flush=True)
    p=sp.run(args,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    if p.returncode:
        print(p.stdout,flush=True)
        raise RuntimeError(f'command failed ({p.returncode})')
    return p.stdout

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

root=Path.cwd()
out=root/'.lake/build/lib/lean'
out.mkdir(parents=True,exist_ok=True)
os.environ['LEAN_NUM_THREADS']='1'
os.environ['LEAN_PATH']=str(out)+os.pathsep+os.environ['LEAN_PATH']
sources={s.stem:s for s in root.glob('*.lean')}
require(not any(out.rglob('*.olean')), 'Use a clean project build directory')
pins=json.loads(Path('lake-manifest.json').read_text())['packages']
for row in pins:
    require(row['type']=='git','Non-git dependency')
    repo='.lake/packages/'+row['name']
    sha=run('git','-C',repo,'rev-parse','HEAD').strip()
    require(sha==row['rev'],repo+' revision mismatch')
    require(not run('git','-C',repo,'status','--porcelain','--untracked-files=no'),repo+' changed')
    print('dependency',row['name'],sha)
print(run('lean','--version'),end='')
order=[]
def add(m):
    if m not in order:
        for dep in re.findall(r'^import (\S+)',sources[m].read_text(),re.M):
            if dep in sources:
                add(dep)
        order.append(m)
add('Solution')
require(set(order)==set(sources),'Orphaned source module')
before={m:digest(sources[m]) for m in order}
for m in order:
    name=m+'.olean'
    print('source',m,before[m],flush=True)
    print(run('lean','-j1','-DwarningAsError=true','-o','.lake/build/lib/lean/'+name,m+'.lean'),end='')
    require((out/name).is_file(),'missing '+name)
    print('compiled',m,flush=True)
targets=run('lean','-j1','-DwarningAsError=true','../verification/Targets.lean')
print(targets,end='')
require("'P66.solution' depends on axioms:" in targets,'Missing solution')
(out.parents[1]/'targets.txt').write_text(targets)
rows=run('lean','-j1','-DwarningAsError=true','../verification/Inspect.lean')
records=[json.loads(l) for l in rows.splitlines()]
names=set()
for rec in records:
    n=rec['decl']
    require(n not in names and rec['type'].strip(),n+' missing type or duplicate')
    names.add(n)
    require(set(rec['axioms'])<={'propext','Quot.sound','Classical.choice'},n+' unexpected axiom')
require({'P66.solution','P66.main','P66.complete','P66.independence_number','P66.exception_list','P66.early','P66.tableCoeff_eq'} <= names,'incomplete audit')
audit=out.parents[1]/'audit.jsonl'
audit.write_text(rows)
print('audited',len(names),digest(audit),flush=True)
kernel=out.parents[1]/'kernel.log'
with kernel.open('w') as log:
    for m in order:
        s=run('leanchecker','--verbose',m)
        require(s.strip()=='replaying '+m,repr(s))
        print(s,end='',flush=True)
        log.write(s)
        log.flush()
require(all(digest(sources[m])==before[m] for m in order),'source changed')
print('PASS',len(order),'compiled and replayed',len(names),'types and axiom closures')
