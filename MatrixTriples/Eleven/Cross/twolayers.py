"""Test the two-column equality construction over odd prime fields and a nonprime field.
The proof for arbitrary finite fields is in the accompanying mathematical notes.
"""
from itertools import product
import json

def test(q):
    K=range(q);B=range(1,q)
    if q==9:
        # a + 3b encodes a+ib, i^2=-1
        def add(x,y):return (x+y)%3+3*((x//3+y//3)%3)
        def mul(x,y):return (x*y-(x//3)*(y//3))%3+3*((x*(y//3)+y*(x//3))%3)
    else:
        def add(x,y):return (x+y)%q
        def mul(x,y):return x*y%q
    neg=[next(y for y in K if not add(x,y)) for x in K]
    inv=[0]+[next(y for y in B if mul(x,y)==1) for x in B]
    def power(x,n):
        u=1
        for _ in range(n):u=mul(x,u)
        return u
    m=q-1
    while m%2==0:m//=2
    H=[x for x in B if power(x,m)==1]
    tau=next(x for x in B if x not in {mul(y,y) for y in B})
    A={x for x in B if min(mul(h,x) for h in H)<min(mul(h,neg[x]) for h in H)}
    D={mul(neg[x],inv[tau]) for x in A}
    beta=lambda x:int(x in A)
    sc=lambda x,y:tuple(mul(x,c) for c in y)
    def mat(x,y):
        return tuple(add(mul(x[i],y[j]),mul(x[i+1],y[2+j])) for i in (0,2) for j in (0,1))
    def det(x):return add(mul(x[0],x[3]),neg[mul(x[1],x[2])])
    def lines(i):return (i,1) if i!=q else (1,0)
    def U(a,b,x,y):return (mul(a,x),add(mul(mul(a,x),y),b),a,mul(a,y))
    zero=(0,)*4
    f={zero:zero}
    for a,b,x in product(B,B,K):
        d=mul(power(b,m+2),inv[a])
        f[a,x,0,b]=(b,mul(mul(x,d),inv[a]),0,d)
        for y in K:f[U(a,b,x,y)]=U(b,d,add(1,neg[y]),add(x,y))
    for i in range(q+1):
        a,b=lines(i);c,d=lines(i^1)
        R=(a,c,b,d)
        L=sc(inv[det(R)],(d,neg[c],neg[b],a))
        def key(x):return mat(mat(R,x),L)
        def put(x,y):
            j=key(x)
            if j in f:raise ValueError('duplicate input')
            f[j]=key(y)
        for u in B:
            r=mul(u,tau)
            put((0,u,0,0),(0,0,u,0) if u in A else (0,0,0,u))
            put((u,0,0,0),(0,r,0,0) if u in D else (r,0,0,0))
        for z in B:
            if z>neg[z]:continue
            for bit,u in product((0,1),B):
                r=mul(u,tau if bit else 1)
                pair=(z,neg[z])
                v=pair[bit^beta(r)]
                put((u,mul(u,pair[bit]),0,0),(r,mul(r,v),0,0))
    if len(f)!=q**4 or set(f)!=set(f.values()) or {mat(x,y) for x,y in f.items()}!=set(f):
        raise ValueError(('columns',q))
    if not all(f[sc(h,x)]==sc(h,y) for h in H for x,y in f.items()):
        raise ValueError(('scalars',q))
    count=sum(1 for x,y in f.items() if not det(x) and det(tuple(map(add,x,y))))
    if 2*count!=q*q-1:raise ValueError(('cross',q,count))
    return dict(q=q,H=H,columns=[len(f),len(f)],cross=count)

if __name__=='__main__':print(json.dumps([test(q) for q in (3,5,7,9,11,13,17,19)],indent=1))

