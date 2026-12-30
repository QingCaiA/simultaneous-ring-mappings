"""Test the uniform two-column construction in prime fields and F_9.
The paper and Lean arguments, not these examples, prove the general claim.
"""
from itertools import product
import json


def check(test, what):
    if not test:
        raise ValueError(what)


def example(q):
    # F_9 is represented as a + bi, encoded by a + 3b with i^2=-1.
    K = range(q)
    nz = range(1,q)

    def plus(a,b):
        return ((a+b)%3+3*((a//3+b//3)%3)) if q==9 else (a+b)%q

    def times(a,b):
        return ((a*b-a//3*(b//3))%3+3*((a*(b//3)+b*(a//3))%3)) if q==9 else (a*b)%q

    neg = [next(v for v in K if plus(x,v)==0) for x in K]
    inv = [0]+[next(v for v in nz if times(x,v)==1) for x in nz]

    def powr(a,k):
        v = 1
        for _ in range(k):
            v = times(v,a)
        return v

    def scale(a,x):
        return tuple(times(a,u) for u in x)

    def mul(x,y):
        return tuple(plus(times(x[2*i],y[j]),times(x[2*i+1],y[2+j]))
                     for i in (0,1) for j in (0,1))

    def block(i,j,a):
        u,v = (i,1) if i!=q else (1,0)
        s,t = (1,neg[j]) if j!=q else (0,1)
        return scale(a,(times(u,s),times(u,t),times(v,s),times(v,t)))

    def beta(j,k):
        if j==q or k==q:
            return 1
        return plus(k,neg[j])

    def big(a,b,x,y):
        return times(x,a),plus(times(times(x,a),y),b),a,times(a,y)

    n = q-1
    while n%2==0:
        n //= 2
    H = [a for a in nz if powr(a,n)==1]
    tau = min(set(nz)-{times(x,x) for x in nz})
    f = {(0,0,0,0):(0,0,0,0)}
    for a,b,x in product(nz,nz,K):
        d = times(powr(b,n+2),inv[a])
        f[(a,x,0,b)] = b,times(times(x,d),inv[a]),0,d
        for y in K:
            f[big(a,b,x,y)] = big(b,d,plus(1,neg[y]),plus(x,y))
    for x,y,a in product(range(q+1),range(q+1),nz):
        i = (x^y)&1
        r = times(tau if i else 1,a)
        t = powr(r,n)
        bit = i^int(t<neg[t])
        z = 2*((x//2+y//2)%((q+1)//2))+bit
        v = y^1
        f[block(x,y,a)] = block(v,z,times(r,inv[beta(y,v)]))
    count = len(f)
    check(count==q**4 and len(set(f.values()))==count,'first')
    check(len({mul(x,y) for x,y in f.items()})==count,'second')
    check(len(H)==n and all(f[scale(h,x)]==scale(h,y) for x,y in f.items() for h in H),'homogeneous')
    return dict(q=q,H=H,cardinality=count,distinctF=count,distinctProduct=count,
                distinctSums=len({tuple(map(plus,x,y)) for x,y in f.items()}))


if __name__=='__main__':
    print(json.dumps([example(q) for q in [3,5,7,9,11,13]],indent=1))
