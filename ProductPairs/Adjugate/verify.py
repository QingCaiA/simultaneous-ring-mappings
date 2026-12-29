"""Rebuild into an empty directory. The only external dependencies are the pinned Lean distribution and the supplied package path list for Lean 4.19."""
import json,re,subprocess as sp,os,sys,hashlib,tempfile,shutil,datetime,ctypes,time
from pathlib import Path
r=Path(__file__).resolve().parent
mods=json.loads((r/'modules.json').read_bytes())
last=mods[-1];new=last=='JointRule'
cfg=dict(lean=os.environ['LEAN_EXE'],packages=os.environ['LEAN_PATH'].split(os.pathsep))
exe=Path(cfg['lean'] if not new else cfg['lean'].replace('github-4','github-5').replace('4.19.0','4.36.0'))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def src(m):
 f=m.replace('.','/')+'.lean'
 return next(r/k/f for k in ['Lean','support'] if (r/k/f).exists())
def free():
 a=(ctypes.c_ulonglong*8)();a[0]=64
 if os.name=='nt' and ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(a)):return a[2]//1048576
 return 100000
def run(w,save):
 assert not list(w.iterdir()) and len(mods)==len(set(mods)) and __debug__
 deps={};ev={};logs=[];roots=[]
 env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(w),*[]] if new else [str(w),*cfg['packages']]),LEAN_NUM_THREADS='1')
 env['PATH']=str(exe.parent)+os.pathsep+env['PATH']
 for x in ('LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_OPTIONS','LEAN_OPTS','LEAN_ABORT_ON_PANIC'):env.pop(x,None)
 def log(*a):
  s=' '.join(map(str,a));print(s,flush=True);logs.append(s)
 def call(*a,tool=exe):
  wait=0
  while free()<(4900 if '--run' in a else 2800) and wait<600:time.sleep(4);wait+=4
  p=sp.run([tool,*a],cwd=w,env=env,encoding='utf8',capture_output=True)
  if p.returncode or p.stderr.strip() or re.search(r'error:|warning:|panic|uncaught exception|sorryAx|failed to replay',p.stdout,re.I):
   raise RuntimeError((a[:8],p.returncode,p.stdout[-1600:],p.stderr[-900:]))
  return p.stdout.strip()
 version=call('--version');log(version)
 assert ('4.36.0' if new else '4.19.0') in version
 if new:
  sys.path.insert(0,str(r/'support'));import toolchain
  log(toolchain.check(exe.parent,r/'support/distribution.sha256'))
 args=['-j1','-s131072','-DwarningAsError=true','-DElab.async=false']
 for m in mods+['Replay']:
  f=src(m);s=f.read_text(encoding='utf8')
  if m!='Replay':
   assert not re.search(r'\b(unsafe|partial|axiom|admit|sorry|sorryAx|native_decide|ofReduce\w*|implemented_by|skipKernelTC|run_tac|run_cmd|extern|trustCompiler|initialize)\b|#(?:eval|run)',s),m
   for dep in re.findall(r'^import +([\w.]+)',s,re.M):
    assert dep in ev or dep=='Std' or (not new and dep.startswith('Mathlib.')),(m,dep)
  g=m.replace('.','/')+'.lean';t=w/g;t.parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(f,t)
  ev[m]=dict(src=sha(f));assert sha(t)==sha(f)
  if m!='Replay':
   output=call(*args,'-o',g[:-5]+'.olean',g)
   ev[m].update(obj=sha(t.with_suffix('.olean')),stdout=output)
   log('BUILT',m,output)
   if m==last:
    roots=re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",output)
    assert roots and all(set(ax.split(', '))=={'propext','Classical.choice','Quot.sound'} for _,ax in roots)
  else:
   result=call(*args,'--run','Replay.lean',*([last,*mods] if new else []))
   lines=result.splitlines();assert lines[-1].startswith('PASS kernel replay: '+str(len(mods))+' modules,')
   assert len([l for l in lines if l.startswith('BATCH ')])==len(mods)
   ev[m]['raw_log_sha256']=hashlib.sha256(result.encode()).hexdigest()
   ev[m]['theorems']=sum(l.startswith(('THEOREM ','THM ')) for l in lines)
   ev[m]['log']=[]
   for l in lines:
    if l.startswith('IMPORT\t'):
     _,name,path=l.split('\t');deps[name]=sha(Path(path))
    elif not l.startswith(('SLOT ','AX ','THM ','DECL ','THEOREM ','REPLAY ')):ev[m]['log'].append(l)
   log(lines[-1],ev[m]['theorems'],'theorems')
   if new:
    checker=call('--fresh','--verbose',last,tool=exe.parent/'leanchecker.exe')
    assert 'replaying '+last+' with --fresh' in checker
    ev[m]['leanchecker']=checker.splitlines()[-3:];log('leanchecker --fresh passed')
   else:assert len(deps)>500
 assert all(sha(src(m))==ev[m]['src'] for m in ev)
 record=dict(time=datetime.datetime.now(datetime.timezone.utc).isoformat(),version=version,tool=sha(exe),verify=sha(Path(__file__)),modules=ev,roots=roots,external=deps,log=logs)
 if save:Path(save).write_text(json.dumps(record,ensure_ascii=False,indent=1),encoding='utf8')
 else:
  old=json.loads((r/'receipt.json').read_bytes())
  assert record['verify']==(r/'public-driver.sha256').read_text().strip()
  for k in ['version','tool','external','roots']:assert record[k]==old[k],k
  assert all(old['modules'][m]['src']==a['src'] for m,a in ev.items())
  print('Checked source, dependency and theorem manifests.')
if __name__=='__main__':
 if not __debug__:raise RuntimeError('Do not disable checks')
 if (r/'independent.py').exists():sp.run([sys.executable,'-B','-X','utf8',r/'independent.py'],check=True)
 save=sys.argv[sys.argv.index('--save')+1] if '--save' in sys.argv else None
 if '--build' in sys.argv:
  w=Path(sys.argv[sys.argv.index('--build')+1]).resolve();w.mkdir();run(w,save)
 else:
  with tempfile.TemporaryDirectory() as t:run(Path(t),save)
