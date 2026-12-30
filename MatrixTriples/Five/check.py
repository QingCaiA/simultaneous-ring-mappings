"""Verify the distributed files and local computations. Does not build Lean."""
from pathlib import Path
import hashlib, json, re, subprocess, sys

root=Path(__file__).resolve().parent


def require(b,k):
    if not b:
        raise RuntimeError(k)


def run(script,*args):
    p=subprocess.run([sys.executable,'-B','-X','utf8',str(root/script),*args],
                     cwd=root,stdin=subprocess.DEVNULL,capture_output=True,timeout=180)
    require(p.returncode==0 and not p.stderr,p.stderr.decode(errors='replace')+p.stdout.decode(errors='replace')[-300:])
    return p.stdout.decode('utf8')


def main():
    files={}
    for line in (root/'SHA256SUMS.txt').read_text('utf8').splitlines():
        h,name=line.split('  ',1)
        require(name not in files and re.fullmatch('[0-9a-f]{64}',h),name)
        p=(root/name).resolve()
        require(p.is_relative_to(root) and p.is_file(),name)
        require(hashlib.sha256(p.read_bytes()).hexdigest()==h,name+' hash')
        files[name]=h
    for name in ['certificate.py','verify.py','compare.py','Replay.lean','recheck.py','check.py',
                 'evidence/comparison.json','evidence/independent.json','witness625.json','lock.json',
                 'construction/seeds.json','construction/search.py','rows.csv','baseline.json']:
        require(name in files,name+' absent')
    print('PASS SHA-256',len(files),'files')
    for md in root.glob('*.md'):
        for rel in re.findall(r'\]\(([^)]+)\)',md.read_text('utf8')):
            if not rel.startswith(('https://','#')):
                require((md.parent/rel.split('#')[0]).is_file(),rel)
    require(json.loads(run('certificate.py','--json'))==json.loads((root/'witness625.json').read_bytes()),'standalone')
    print('PASS standalone certificate matches all six JSON fields')
    print(run('recheck.py','--search').strip())
    c=json.loads(run('compare.py'))
    require(c==json.loads((root/'evidence/comparison.json').read_bytes()),'comparison')
    require(c['passed'] and c['declarations']==335 and c['theorems']==258 and c['visited']==11439,'counts')
    print('PASS two recorded builds and kernel replays, 335 declarations each')


if __name__=='__main__':
    main()
