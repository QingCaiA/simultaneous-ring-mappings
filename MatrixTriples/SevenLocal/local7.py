"""Directed triangle and quadrangle, checked over odd prime fields."""
import json
from pathlib import Path
def verify(p,t):
    def m(a,b,c,d):return (a%p,b%p,c%p,d%p)
    def j(x):
        a,b,c,d=x
        return m(d,-b,-c,a)
    def mul(x,y):
        a,b,c,d=x;u,v,w,z=y
        return m(a*u+b*w,a*v+b*z,c*u+d*w,c*v+d*z)
    def sc(s,x):return m(*(s*a for a in x))
    def plus(x,y):return m(*(a+b for a,b in zip(x,y)))
    r=t+1;s=1-t;c=t*t-1;b=t*(t-1)
    H=m(1,0,0,-1);I=m(1,0,0,1);A=m(0,1,1,0);B=m(0,1,-1,0)
    R=m(r,c,0,b);D=m(r,0,0,s)
    loops=[[mul(H,R),R,mul(A,R)],[sc(t,mul(H,D)),D,sc(t,D),mul(A,D)]]
    z=[(x,j(y)) for L in loops for x,y in zip(L,L[1:]+L[:1])]
    P=[mul(x,y) for x,y in z];S=[plus(x,y) for x,y in z]
    u=m(r+b,0,0,r-b);v=m(t*r,-s,-r,b);w=m(-b,s,r,t*r)
    if P!=[sc(r*b,x) for x in [H,sc(-1,A),B,sc(-1,H),sc(-1,I),A,sc(-1,B)]]:raise ValueError((p,t,'P'))
    if S!=[u,v,w,sc(t*t+1,I),j(u),j(w),j(v)]:raise ValueError((p,t,'S'))
    if any(len(set(l))!=7 for l in [sum(loops,[]),P,S]):raise ValueError((p,t,'collision'))
    if p==7 and t==2:
        seed=json.loads(Path(__file__).with_name('seeds7.json').read_bytes())
        g=m(1,1,0,5);h=m(1,-3,0,3)
        def num(x):return sum(i*7**(3-j) for j,i in enumerate(x))
        if [[num(sc(5,mul(mul(g,x),h))) for x in L] for L in loops]!=seed['cycles']:raise ValueError('branch')
if __name__=='__main__':
    n=0
    primes=[p for p in range(5,201,2) if all(p%i for i in range(2,int(p**0.5)+1))]
    for p in primes:
        for t in range(2,p-1):
            if (t*t+1)%p:
                verify(p,t)
                n+=1
    print(json.dumps(dict(primes=primes,instances=n,passed=True)))
