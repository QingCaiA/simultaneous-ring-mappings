"""Offline Lean check. No lake update, no writes to the package cache.
On Windows invoke via python -B -X utf8 windows_limit.py rebuild.py [options].
"""
from pathlib import Path
from collections import Counter
import time, argparse, hashlib, json, os, re, shutil, subprocess, sys, tempfile
root=Path(__file__).resolve().parent
src=root/'Lean'
verify=root/'verification'
home=Path.home()/'Documents/Codex/2026-12-12'
def require(ok,why):
    if not ok:
        raise SystemExit('FAILED '+str(why))
def sha(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(2**20),b''):
            h.update(b)
    return h.hexdigest()
def rd(p):
    return p.read_text(encoding='utf-8-sig')
def run(args,cwd,env):
    p=subprocess.run(args,cwd=cwd,env=env,capture_output=True)
    txt=(p.stdout+p.stderr).decode('utf8',errors='replace').replace('\r\n','\n').strip()
    diagnostic=re.search(r'(?i)\bpanic\b|duplicate normalized declaration|uncaught exception|internal error|\berror:|\bwarning:',txt)
    if p.returncode or p.stderr.strip() or diagnostic:
        print(txt[-10000:])
        raise SystemExit('exit '+str(p.returncode)+' or diagnostic/stderr '+str(args))
    return txt
def main():
    a=argparse.ArgumentParser()
    a.add_argument('--bin',type=Path,default=home/'github-4/work/lean-4.19.0-windows/bin')
    a.add_argument('--packages',type=Path,default=home/'github-2/work/lean/.lake/packages')
    a.add_argument('--record-dir',type=Path,help='write fresh evidence to a new directory')
    a.add_argument('--scratch',type=Path,help='parent for a new temporary build, outside Lean/')
    args=a.parse_args()
    bn=args.bin.resolve()
    pk=args.packages.resolve()
    exe=bn/('lean.exe' if os.name=='nt' else 'lean')
    require(exe.is_file(),exe)
    if args.record_dir:
        require(not args.record_dir.exists(),'record directory must be new')
    env=dict(os.environ,LEAN_NUM_THREADS='1',GIT_OPTIONAL_LOCKS='0',PYTHONUTF8='1',
             PATH=str(bn)+os.pathsep+os.environ['PATH'])
    for v in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_OPTIONS','LEAN_OPTS'):
        env.pop(v,None)
    log=[]
    def note(x):
        log.append(x)
        print(x,flush=True)
    version=run([exe,'--version'],root,env)
    require('version 4.19.0,' in version and '6caaee842e94' in version,'Lean version')
    note(version)
    require(rd(src/'lean-toolchain').strip()=='leanprover/lean4:v4.19.0','pin')
    pn=json.loads(rd(src/'lake-manifest.json'))['packages']
    require(len(pn)==9 and len({p['name'] for p in pn})==9,'package count')
    lib={'toolchain':(bn.parent/'lib/lean').resolve()}
    for package in pn:
        n=package['name']
        require(re.fullmatch('[A-Za-z0-9_]+',n),n)
        folder=pk/n
        git=['git','--no-optional-locks','-C',folder]
        rev=run(git+['rev-parse','HEAD'],root,env)
        require(rev==package['rev'],n+' revision')
        require(not run(git+['status','--porcelain','--untracked-files=no'],root,env),n+' tracked changes')
        lib[n]=(folder/'.lake/build/lib/lean').resolve()
        if not lib[n].is_dir():
            note('UNBUILT '+n+' absent from the import path')
            del lib[n]
        note('PIN '+n+' '+rev+' tracked-clean')
    modules=["A1","Optimal","R10Core","R10Construction","R10Consequences","FieldInstance","Tables","Scanner","Cover","Exhaust","Seed","Balance","Book","Transport","Weight","Graph","Sharp","Binary"]
    proofs=[m+'.lean' for m in modules]
    files=proofs+['audit/Interface.lean','audit/Replay.lean','lean-toolchain','lakefile.toml','lake-manifest.json']
    require(set(p.relative_to(src).as_posix() for p in src.rglob('*.lean') if '.lake' not in p.parts)
            ==set(files[:len(proofs)+2]),'unexpected project modules')
    initial={f:sha(src/f) for f in files}
    text='\n'.join(rd(src/f) for f in proofs)
    forbid=r'\b(sorry|sorryAx|admit|axiom|axioms|unsafe|partial|native_decide|ofReduceBool|ofReduceNat|implemented_by|extern|run_tac|run_cmd|proof_wanted|implementedBy|trustCompiler|opaque|elab|macro|initialize)\b'
    require(not re.search(forbid,text),'unexpected proof construct')
    require(all(i in modules or i.startswith('Mathlib.') for i in re.findall(r'^import (\S+)',text,re.M)),'import')
    names=[]
    for m in modules:
        ns='R10' if m.startswith('R10') else 'A1' if m in ('A1','Optimal') else 'Binary' if m=='Binary' else 'Eight'
        names.extend(ns+'.'+n for n in re.findall(r'^(?:@\[simp\] )?theorem ([\w.]+)',rd(src/(m+'.lean')),re.M))
    require(rd(src/'FieldInstance.lean').strip().replace('noncomputable instance : Field', 'instance : Field')==rd(pk/'mathlib/Mathlib/Algebra/Field/ZMod.lean').strip(),'field source differs from pin')
    interface=rd(src/files[len(proofs)])
    require(len(names)==len(set(names))==273 and sorted(names)==sorted(re.findall(r'^#print axioms ([\w.]+)',interface,re.M)),'theorem list')
    note('PASS source audit and 273 public theorem names')
    for f in files:
        note('SOURCE '+initial[f]+'  '+f)
    # No project .olean files are accepted as input.
    with tempfile.TemporaryDirectory(dir=args.scratch,prefix='eight-') as td:
        tmp=Path(td).resolve()
        require(not list(tmp.iterdir()),'scratch must be empty')
        (tmp/'audit').mkdir()
        for f in files[:len(proofs)+2]:
            shutil.copyfile(src/f,tmp/f)
            require(initial[f]==sha(tmp/f),f)
        env['LEAN_PATH']=os.pathsep.join(str(p) for p in [tmp,*list(lib.values())[1:]])
        for m in modules:
            require(not any((d/(m+'.olean')).exists() for d in lib.values()),m+' external collision')
        def lean(*args):
            flags=['-j1','-t0','-DElab.async=false','-DwarningAsError=true']
            note('RUN lean '+' '.join(flags+list(args)))
            t=time.monotonic()
            out=run([exe,*flags,*args],tmp,env)
            note('EXIT 0 elapsed %.2fs stderr empty diagnostics none' % (time.monotonic()-t))
            return out
        for f in proofs:
            target=f[:-5]+'.olean'
            require(not (tmp/target).exists(),target)
            out=lean('-o',target,f)
            require(not out and (tmp/target).is_file(),out or target)
            note('BUILT '+target+' '+sha(tmp/target))
        statements=lean(files[len(proofs)])
        for n in names:
            require("'"+n+"' " in statements,'no axiom output '+n)
        note('PASS literal interface and axiom reports')
        runout=lean('--run',files[len(proofs)+1])
        imports=[]; inventory=[]
        for line in runout.splitlines():
            if line.startswith('IMPORT\t'):
                _,name,path=line.split('\t')
                p=Path(path)
                p=(tmp/p).resolve()
                owners=[n for n,d in lib.items() if p.is_relative_to(d)]
                require(len(owners)==1 and p.suffix=='.olean',name)
                n=owners[0]
                imports.append((name,n,p.relative_to(lib[n]).as_posix(),p))
            else:
                inventory.append(line)
        require(len(imports)>500 and len({m[0] for m in imports})==len(imports),'import inventory')
        match=re.search(r'PASS kernel replay: 18 modules, (\d+) declarations, (\d+) theorems',runout)
        require(match,'replay summary')
        nd,nt=map(int,match.groups())
        require(sum(i.startswith(('THEOREM ','DECL ')) for i in inventory)==nd,'incomplete declaration list')
        require(sum(i.startswith('THEOREM ') for i in inventory)==nt,'incomplete theorem list')
        require(all('THEOREM '+n in inventory for n in names),'missing public proof')
        require(len(re.findall(r'^AXIOMS '+str(nd)+r' declarations,',runout,re.M))==2,'axiom audit')
        parts={s.split()[1]:int(s.split()[2]) for s in inventory if s.startswith('MODULE ')}
        require(set(parts)==set(modules) and len(parts)==18,'physical modules')
        batches=[s for s in inventory if s.startswith('BATCH ')]
        require(batches==['BATCH '+m+' '+str(parts[m]) for m in modules],'batch coverage')
        require((nd,nt)==(1172,1031) and sum(parts.values())==nd,'expected complete immutable mathematical content')
        require(inventory[-1]==match.group(0),'output after replay verdict')
        require(all(s.startswith(('THEOREM ','DECL ','PHYSICAL ','MODULE ','BATCH ','AXIOMS ','PASS ')) for s in inventory),'unrecognized replay diagnostics')
        duplicates=sum(i.startswith('DUPLICATE ') for i in inventory)
        require(sum(parts.values())==nd+duplicates,'physical declarations')
        require(f'PHYSICAL {nd+duplicates} unique {nd} duplicates {duplicates}' in inventory,'summary')
        for line in inventory:
            if line.startswith(('MODULE ','BATCH ','AXIOMS ','PASS ','PHYSICAL ')):
                note(line)
        note('IMPORTED '+str(len(imports))+' '+str(sorted(Counter(r[1] for r in imports).items())))
        rows=['module\towner\tpath\tbytes\tsha256']
        for module,n,rel,p in sorted(imports):
            rows.append('\t'.join([module,n,rel,str(p.stat().st_size),sha(p)]))
        assets=[exe,*sorted(bn.glob('*.dll'))]
        for p in assets:
            rows.append('\t'.join(['@binary','toolchain','bin/'+p.name,str(p.stat().st_size),sha(p)]))
        deps='\n'.join(rows)+'\n'
        note('IMPORTS_SHA256 '+hashlib.sha256(deps.encode('utf8')).hexdigest())
        require(all(sha(src/f)==initial[f] for f in files),'input changed')
        require(all(sha(tmp/f)==initial[f] for f in files[:len(proofs)+2]),'source changed in scratch')
        if (verify/'dependencies.tsv').is_file():
            require(rd(verify/'dependencies.tsv')==deps,'precompiled dependencies differ from packaged evidence')
            require(rd(verify/'interface.txt').strip()==statements,'interface changed')
            require(sorted(rd(verify/'replay.txt').splitlines())==sorted(inventory),'replay inventory changed')
            note('PASS equal dependency hashes, statements and replay inventory')
        note('PASS isolated compilation and verification')
        if args.record_dir:
            d=args.record_dir
            d.mkdir(parents=True)
            for n,t in {'dependencies.tsv':deps,'interface.txt':statements+'\n',
                        'replay.txt':'\n'.join(inventory)+'\n','build.txt':'\n'.join(log)+'\n'}.items():
                (d/n).write_bytes(t.encode('utf8'))
if __name__=='__main__':
    main()
