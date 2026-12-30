"""Export one table. The h,t pair is read in the requested direction."""
from pathlib import Path
import json,argparse,zipfile
import audit
def select(q,h,t,second=False,lam=None):
    audit.setup(q)
    name=f'family{q}.zip'
    if second and q==19 and (h,t) in {u[:2] for u in audit.quadratics()}:name='next19.zip'
    with zipfile.ZipFile(audit.root/name) as z:
        for k in sorted(z.namelist()):
            d=json.loads(z.read(k))
            a,b,l=d['params'][:3]
            if (a,b)==(h,t):inv=False
            elif (pow(a,-1,q),pow(b,-1,q))==(h,t):
                inv=True
                if l:l=pow(l,-1,q)
            else:continue
            if lam is not None and (q!=19 or l!=lam):continue
            s=audit.arrows(d)
            if inv:s=audit.reverse(s)
            c=(q*q-1)//2
            if second or (h,t) not in {u[:2] for u in audit.quadratics()}:c+=q-1
            return name,k,inv,c,s
    raise ValueError('No entry for the requested parameters')
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('q',type=int,choices=[7,19,23])
    p.add_argument('h',type=int)
    p.add_argument('t',type=int)
    p.add_argument('dest',type=Path)
    p.add_argument('--next',action='store_true',help='choose C=198 at order 19')
    p.add_argument('--lam',type=int,help='choose a normal form at order 19')
    a=p.parse_args()
    name,k,inv,c,s=select(a.q,a.h,a.t,a.next,a.lam)
    a.dest.mkdir(parents=True,exist_ok=False)
    res=audit.verify(s,a.h,a.t,c,export=a.dest)
    print(name,k,'inverse' if inv else 'direct',res)
