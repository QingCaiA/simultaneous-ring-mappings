"""Check finite certificates, saved replay evidence, and the distribution manifest.
No access to a network or previous projects is needed. --lean adds log review.
--search optionally recompiles the small C solver to a temporary directory.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
evidence = root/'evidence'


def require(condition, msg):
    if not condition:
        raise ValueError(msg)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def load(p):
    return json.loads(p.read_bytes())


def run(script, *args):
    p = subprocess.run([sys.executable,'-B','-X','utf8',str(root/script),*args],
                       cwd=root,stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=False)
    if p.stderr:
        print(p.stderr.decode('utf8'),end='',file=sys.stderr)
    require(p.returncode==0,script)
    return json.loads(p.stdout)


def main():
    a = argparse.ArgumentParser()
    a.add_argument('--lean',action='store_true',help='also compare saved clean builds')
    a.add_argument('--search',action='store_true',help='also regenerate both seed files')
    a.add_argument('--scratch',type=Path,help='parent for a temporary build directory')
    a.add_argument('--bin',type=Path,help='Windows compiler directory containing clang.exe and lld.exe')
    args = a.parse_args()
    manifest = root/'SHA256SUMS.txt'
    if manifest.exists():
        names = set()
        for line in manifest.read_text('utf8').splitlines():
            h,name = line.split('  ',1)
            f = (root/name).resolve()
            require(f.is_relative_to(root) and sha(f)==h and name not in names,name)
            names.add(name)
        print('PASS',len(names),'manifest entries')
    for py,log in [('recheck','independent'),('tight_check','tight-check'),('boundary','boundary'),('family','family')]:
        v = run(py+'.py')
        require(v==load(evidence/(log+'.json')),log)
        print('PASS',py,v.get('distinct','') if isinstance(v,dict) else len(v))
    if args.search:
        require(run('construct.py')==load(root/'seeds.json'),'first seeds')
        with tempfile.TemporaryDirectory(prefix='r10_',dir=args.scratch) as temp:
            path = Path(temp).resolve()
            src = root/'cover.c'
            if os.name=='nt':
                if not args.bin:
                    raise SystemExit('Windows search requires --bin DIR with clang.exe and lld.exe')
                lib = path/'cover.dll'
                subprocess.run([str(args.bin/'clang.exe'),'-target','x86_64-pc-windows-msvc','-c','-O3',
                                '-ffreestanding','-o','cover.obj',str(src)],cwd=path,check=True)
                subprocess.run([str(args.bin/'lld.exe'),'-flavor','link','/dll','/noentry','/nodefaultlib',
                                '/out:cover.dll','cover.obj'],cwd=path,check=True)
            else:
                lib = path/'cover.so'
                subprocess.run(['cc','-O3','-shared','-fPIC',str(src),'-o',str(lib)],cwd=path,check=True)
            require(run('tight_search.py',str(lib))==load(root/'tight-seeds.json'),'second seeds')
        print('PASS both seed searches')
    if args.lean:
        v = run('compare.py')
        require(v==load(evidence/'comparison.json'),'archived comparison')
        print('PASS archived kernel replay',v['declarations'],v['theorems'],v['axioms'])


if __name__=='__main__':
    main()
