"""Check supplied discrete data, original-matrix interface and saved Lean receipts.
--all also verifies every input and every H action of every table, including inverses.
For a full Lean rebuild use verify_lean.py --fresh instead.
"""
from pathlib import Path
import tempfile,subprocess,json,hashlib,sys,zipfile,csv
import audit
from audit import check,root
def load(n):return json.loads((root/n).read_bytes())
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def go(*args):
    subprocess.run([sys.executable,'-B','-X','utf8',*args],cwd=root,check=True)
def csvcheck():
    f=load('witness.json')
    check(len(f)==19**4,'witness length')
    r=load('evidence/main.json')
    check(sha(root/'witness.json')==r['F_sha256'],'F digest')
    audit.setup(19)
    check(audit.one(load('seeds.json'),main=True)==r,'main replay')
    s=[audit.J[y] for y in f]
    digits=list(__import__('itertools').product(range(19),repeat=4))
    def pack(a,b,c,d):return sum((v%19)*k for v,k in zip((a,b,c,d),(6859,361,19,1)))
    rev=set()
    with (root/'rows.csv').open('r',encoding='ascii',newline='') as stream:
        reader=csv.reader(stream)
        check(next(reader)==['input','F','product','sum','adjF','adjF2','detInput','detSum','bad'],'headers')
        n=0
        for i,line in enumerate(reader):
            a,b,c,d=digits[i];e,g,h,k=digits[f[i]]
            v=pack(a+e,b+g,c+h,d+k)
            p=pack(a*e+b*h,a*g+b*k,c*e+d*h,c*g+d*k)
            rev.add(pack(e*a+g*c,e*b+g*d,h*a+k*c,h*b+k*d))
            check(list(map(int,line))==[i,f[i],p,v,s[i],s[s[i]],audit.det[i],audit.det[v],int(s[s[i]]!=i)],('CSV',i))
            n+=1
    check(n==19**4 and len(rev)==82990,'rows or reversed')
    print('PASS primary, CSV, and four packed Lean arrays',flush=True)
def main():
    if (root/'SHA256SUMS.txt').exists():
        for row in (root/'SHA256SUMS.txt').read_text('utf8').splitlines():
            digest,name=row.split('  ',1)
            check(sha(root/name)==digest,name)
    csvcheck()
    go('verify_lean.py')
    go('templates.py')
    with tempfile.TemporaryDirectory(prefix='proof_') as d:
        p=Path(d)/'bridge.json'
        go('bridge.py','--out',str(p))
        check(json.loads(p.read_bytes())==load('evidence/bridge.json'),'lift')
    for q in (7,19,23):
        doc=load('evidence/family%d.json'%q)
        if q!=19:check(sha(root/f'witness{q}.json')==doc['tables'][0]['F_sha256'],'sample digest')
        audit.setup(q)
        good={(a,b) for a,b,l,u in audit.quadratics()}
        check(len(good)==(8 if q==19 else 0),'criterion')
        check(doc['quadratics']==[list(v) for v in audit.quadratics()],'roots')
        check({(t['h'],t['t']) for t in doc['tables']}==set(__import__('itertools').product(audit.H,audit.H[1:])),'profiles')
        archive=root/f'family{q}.zip'
        with zipfile.ZipFile(archive) as z:
            check(z.testzip() is None,'archive')
            check({(r['source'],r['inverse']) for r in doc['tables']}=={(n,k) for n in z.namelist() for k in (True,False)},'inventory')
        for t in doc['tables']:
            target=(q*q-1)//2+(0 if (t['h'],t['t']) in good else q-1)
            check(t['distinct']==[q**4]*3 and t['unit']==2*(q-1) and t['bad']==3*(q-1) and t['crossing']==t['opposite']==target,'counts')
        if '--all' in sys.argv:
            r=audit.family(archive)
            check(json.loads(json.dumps(r))==doc,'recheck')
        print('PASS family',q,doc['profiles'],len(doc['tables']),flush=True)
    go('next19.py')
    print('PASS')
if __name__=='__main__':main()
