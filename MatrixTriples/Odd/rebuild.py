"""Replay stored successful search branches. Does not use proposed pairs to guide search."""
import sys,json
from pathlib import Path
import extend,zipfile,argparse
import build as b
from build import num,scale,add,mul,det,J,tr,inv
def core(h,t,r,v,L,b0):
    q=b.q;d=(1+(L*r)**2)*inv(L*L+v*v)%q
    A=num(r,0,0,-r);B=num(0,1,d,0);C=num(0,-v,v*d,0);I=num(1,0,0,1)
    T=add(add(I,C),scale(add(B,scale(A,-1)),L))
    xx=[mul(R,T) for R in (A,B,I,C)]
    rows=list(zip(xx,xx[1:]+[scale(xx[0],h)]))
    s=[add(x,J(y)) for x,y in rows];U,V=s[1],scale(s[3],b0)
    x=scale(add(V,scale(J(U),-1)),inv(t-1));z=J(add(J(U),scale(x,-1)))
    rows.extend([(x,z),(z,scale(x,t))])
    for i in (1,-1):
        w=next(num(a,1,a*(i-a)-i,i-a) for a in range(q) if b.orb[num(a,1,a*(i-a)-i,i-a)] not in {b.orb[j] for j,k in rows})
        rows.append((w,w))
    print(h,t,x,z,'traces',tr(x),tr(z),tr(mul(x,J(z))),'det',det(U),det(s[0]),'cost',2*int(bool(det(U)))+int(not tr(mul(x,J(z))))-int(not tr(x))-int(not tr(z)),flush=True)
    return rows

def recover(lib,d):
    if d.get('pattern'):return extend.extend(lib,d['params'],d['fast'],True,True)
    if d['q']==7:
        seed=d['seeds'][0];c=core(*d['params'])
        r,sr=b.search(lib,c,1,seed,30000,5)
        X,P,S=b.free(c+r,0);stat=(b.ct.c_int*8)();out=(b.ct.c_int*(3*len(P)))()
        res=lib.search(4,len(X),len(P),len(S),*b.arrays(X,P,S),out,stat,18000,seed,70)
        b.require(res==len(P),'seven')
        return dict(q=7,params=d['params'],core=c,pairs=r+b.decode(out),seeds=[seed],stats=[sr,stat[:]])
    b.require(d['q']==19,'field')
    rs,ps,ts=d['seeds'];c=b.core(*d['params'])
    r,sr=b.search(lib,c,1,rs,150000,6)
    a=b.prefix(lib,c+r,d['tail'],ps)
    y,sy=b.search(lib,c+r+a,0,ts,d['budget'],d['tries'])
    X,P,S=b.free(c+r+a+y,0);stat=(b.ct.c_int*8)();out=(b.ct.c_int*(3*len(P)))()
    res=lib.search(7,len(X),len(P),len(S),*b.arrays(X,P,S),out,stat,d['budget'],ts,d['tries'])
    b.require(res==len(P),'nineteen')
    return dict(q=19,params=d['params'],tail=d['tail'],seeds=d['seeds'],budget=d['budget'],tries=d['tries'],
                core=c,pairs=r+a+y+b.decode(out),stats=[sr,sy,stat[:]])
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--dest',type=Path,required=True)
    p.add_argument('--all',action='store_true')
    p.add_argument('--q',type=int,choices=(7,19,23))
    a=p.parse_args();base=Path(__file__).resolve().parent
    for q in ([a.q] if a.q else [7,19,23]):
        b.setup(q);lib=b.library(q,a.dest.resolve())
        tables={}
        if q==19:tables['primary']=json.loads((base/'seeds.json').read_bytes())
        with zipfile.ZipFile(base/f'family{q}.zip') as z:
            for i,n in enumerate(sorted(z.namelist())):
                if i==0 or q==7 or a.all or (q==19 and n.startswith('h07-t09-l05')):
                    tables[n]=json.loads(z.read(n))
        for key,t in tables.items():
            r=recover(lib,t)
            b.require(json.loads(json.dumps(r))==t,key)
            print('PASS',q,key,flush=True)
if __name__=='__main__':main()
