from pathlib import Path as P
if not __debug__:
 raise SystemExit('Optimised Python is unsupported. Run python3 -IB S/test.py ./fresh-output')
import json,os,hashlib,subprocess as sp,sys,shutil,re,time,datetime,tomllib
s=P(__file__).parent.resolve()
l=s/'lean';v=P(sys.argv[1]).resolve()
if not (v.parent==s.parent and not v.exists()):
 raise RuntimeError('Choose a new output directory next to S.')
os.umask(0o077)
def h(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def lock():
 m=''.join(h(p)+'  '+str(p.relative_to(s))+'\n'for p in sorted(s.rglob('*')) if p.is_file()and p!=s/'SHA256SUMS')
 if not (m==(s/'SHA256SUMS').read_text()):
  raise RuntimeError('Verification failed at step 10')
 return h(s/'SHA256SUMS')
sid=lock();ref=json.load(open(s/'reference.json'))
pkgs=P(os.environ['PKGS']).resolve(strict=True)
tc=P(os.environ['TC']).resolve(strict=True)
pins={x['name']:x['rev']for x in json.load(open(l/'lake-manifest.json'))['packages']}
if not (pins==ref['dependency_commits']):
 raise RuntimeError('Verification failed at step 16')
def checkdeps():
 for k,n in pins.items():
  base=['git','-C',pkgs/k]
  if not (sp.check_output(base+['rev-parse','HEAD'],text=True).strip()==n):
   raise RuntimeError('Verification failed at step 20')
  if not (not sp.check_output(base+['status','--porcelain','-uno','--ignore-submodules=all'])):
   raise RuntimeError('Verification failed at step 21')
checkdeps()
order=ref['local_replay_modules']+['P66Boundary']+['P66Cases', 'PaperMarks', 'PaperInverse']+['P66Bound', 'P66Maximum', 'P66Controls']
if not (len(order)==len(set(order))==38):
 raise RuntimeError('Verification failed at step 24')
if not (set(order)==set(tomllib.loads((l/'lakefile.toml').read_text())['lean_lib'][0]['globs'])=={p.stem for p in l.glob('*.lean')}):
 raise RuntimeError('Verification failed at step 25')
for i,n in enumerate(order):
 a=(l/(n+'.lean')).read_text()
 deps=re.findall(r'^import ([A-Za-z0-9_.]+)',a,re.M)
 if not (deps and all(k in order[:i]or k.startswith('Mathlib.') for k in deps)):
  raise RuntimeError((n,deps))
 if not (not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b',a)):
  raise RuntimeError(n)
v.mkdir()
for sub in ('obj','logs','tmp','home','cache'):(v/sub).mkdir()
obj=v/'obj'
libs=[pkgs/n/'.lake/build/lib/lean'for n in sorted(pins) if n!='Cli']
env=dict(HOME=str(v/'home'),LANG='C.UTF-8',PATH=str(tc/'bin')+':/usr/bin:/bin',TMPDIR=str(v/'tmp'),LAKE_CACHE_DIR=str(v/'cache'),LEAN_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',LEAN_PATH=os.pathsep.join(map(str,[obj]+libs)))
def run(tag,args):
 start=time.monotonic()
 p=sp.run(args,cwd=obj,env=env,capture_output=True)
 log=v/'logs'/(tag+'.log');log.write_bytes(p.stdout+p.stderr)
 with open(v/'commands.jsonl','a') as f:print(json.dumps(dict(tag=tag,args=args,S=sid,status=p.returncode,elapsed=time.monotonic()-start,digest=h(log),utc=datetime.datetime.now(datetime.timezone.utc).isoformat())),file=f)
 if not (p.returncode==0 and not p.stderr and b'warning:' not in p.stdout and b'error:' not in p.stdout):
  raise RuntimeError(tag)
 print('PASS',tag,flush=True)
 return p.stdout.decode()
if not ('version 4.33.1' in run('version',['lean','--version'])):
 raise RuntimeError('Verification failed at step 44')
for n in order:
 f=n+'.lean';shutil.copyfile(l/f,obj/f)
 if not (h(l/f)==h(obj/f) and not (obj/(n+'.olean')).exists()):
  raise RuntimeError('Verification failed at step 47')
 run('build-'+n,['lean','-j1','-DwarningAsError=true','-o',n+'.olean',f])
for n in order:
 if not (run('replay-'+n,['leanchecker','-v',n]).strip()=='replaying '+n):
  raise RuntimeError('Verification failed at step 50')
allnames={}
for n,rk in [('Inspect','types_and_axioms_sha256'),('Extra','extra'),('Targets','targets_sha256')]+[('P66Cases', 'P66Cases'), ('PaperMarks', 'PaperMarks'), ('PaperInverse', 'PaperInverse'),('BoundCheck','BoundCheck')]:
 out=run(n,['lean','-j1','-DwarningAsError=true',str(s/'verification'/(n+'.lean'))])
 if not (hashlib.sha256(out.encode()).hexdigest()==ref[rk]):
  raise RuntimeError(n+' mismatch')
 if n=='Targets':continue
 entries=[json.loads(t)for t in out.splitlines()]
 if n=='Extra':
  names={x['decl']for x in entries}
  if not (len(entries)==len(names)==116 and names&allnames.keys()=={'P66.solution'}):
   raise RuntimeError('Verification failed at step 59')
  thms=set(re.findall(r'^theorem (\w+)',(l/'P66Boundary.lean').read_text(),re.M))
  if not (len(thms)==53 and all('P66.Revision.'+z in names for z in thms)):
   raise RuntimeError('Verification failed at step 61')
 for r in entries:
  if not (set(r['axioms'])<={'propext','Quot.sound','Classical.choice'}):
   raise RuntimeError(r)
  if r['decl'] in allnames:
   if not (allnames[r['decl']]==r):
    raise RuntimeError('Verification failed at step 64')
  allnames[r['decl']]=r
if not (sid==lock()):
 raise RuntimeError('Verification failed at step 66')
checkdeps()
logs=[json.loads(t) for t in (v/'commands.jsonl').read_text().splitlines()]
if not (len(logs)==84 and all(r['status']==0 and h(v/'logs'/(r['tag']+'.log'))==r['digest'] for r in logs)):
 raise RuntimeError('Verification failed at step 69')
result=dict(source=sid,modules=order,pins=pins,commands=h(v/'commands.jsonl'),constants=len(allnames),output={str(x.relative_to(v)):h(x) for x in v.rglob('*')if x.is_file()})
(v/'result.json').write_text(json.dumps(result,indent=2))
print('PASS',sid,len(allnames),len(logs))
