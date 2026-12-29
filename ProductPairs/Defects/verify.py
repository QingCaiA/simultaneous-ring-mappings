"""Offline, fresh Lean build and kernel replay. Uses LEAN_EXE and LEAN_PATH."""
import json,hashlib,shutil,subprocess,os,tempfile,sys,re
from pathlib import Path
from check import tables
d=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
cfg=dict(lean=os.environ['LEAN_EXE'],packages=os.environ['LEAN_PATH'].split(os.pathsep))
exe=Path(cfg['lean'])
mods=['R10Core','FieldInstance','Gap3','Gap5','Gap7']
def main():
 ev={};deps={}
 for q in (3,5,7):
  t=json.loads((d/f'cert{q}.json').read_bytes())
  if tables(q,' '.join(map(str,t['s'])))!=t:raise RuntimeError('table')
  text=(d/'Lean'/f'Gap{q}.lean').read_text(encoding='utf8')
  w=(q**4).bit_length()
  if 'def vals : ℕ := '+hex(sum(x<<(i*w) for i,x in enumerate(t['F'])))+'\n' not in text:raise RuntimeError('Lean F')
 with tempfile.TemporaryDirectory() as tmp:
  wd=Path(tmp)
  env=dict(os.environ,LEAN_PATH=os.pathsep.join([tmp,*cfg['packages']]),LEAN_NUM_THREADS='1')
  for key in ['LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_OPTIONS','LEAN_OPTS']:env.pop(key,None)
  def run(*args):
   p=subprocess.run([exe,*args],cwd=wd,env=env,capture_output=True,encoding='utf8')
   if p.returncode or p.stderr.strip():raise RuntimeError((p.returncode,p.stdout[-1200:],p.stderr[-1200:]))
   return p.stdout.strip()
  version=run('--version');print(version,flush=True)
  assert '4.19.0' in version
  for m in mods+['Replay']:
   path=next(x for x in (d/'Lean'/(m+'.lean'),d/'support'/(m+'.lean')) if x.exists())
   shutil.copyfile(path,wd/path.name)
   ev[m]={'src':sha(path)}
   args=['-j1','-s131072','-t0','-DwarningAsError=true','-DElab.async=false']
   if m!='Replay':
    result=run(*args,'-o',m+'.olean',m+'.lean')
    if m.startswith('Gap'):assert "'"+m+".sharp' depends on axioms: [propext, Classical.choice, Quot.sound]"==result,result
    ev[m].update(obj=sha(wd/(m+'.olean')),result=result)
    print('BUILT',m,result,flush=True)
   else:
    result=run(*args,'--run','Replay.lean')
    log=[]
    for l in result.splitlines():
     if l.startswith('IMPORT\t'):
      _,key,file=l.split('\t')
      deps[key]=sha(Path(file))
     elif not l.startswith(('DECL ','THEOREM ')):log.append(l)
    assert log[-1].startswith('PASS kernel replay: 5 modules') and len(deps)>500
    print(*log,sep='\n')
    ev[m]['log']=log
  record={'version':version,'modules':ev,'dependencies':deps}
  print('imports',len(deps))
  if '--save' in sys.argv:
   f=Path(sys.argv[sys.argv.index('--save')+1]);f.write_text(json.dumps(record,indent=1),encoding='utf8')
  elif (d/'receipt.json').exists():
   old=json.loads((d/'receipt.json').read_bytes())
   assert old['dependencies']==deps and all(old['modules'][m]['src']==ev[m]['src'] for m in ev)
   print('source and dependency hashes match')
if __name__=='__main__':
 if not __debug__:raise RuntimeError('do not use -O')
 main()
