"""Local construction for primes 7 mod 8. No claim of completing the general complement."""
from pathlib import Path
import json
def check(p):
    if p%8!=7 or any(p%r==0 for r in range(2,1+int(p**0.5))):raise ValueError('prime 7 mod 8')
    def e(*a):return tuple(v%p for v in a)
    def inv(a):return pow(a,-1,p)
    def J(x):
        a,b,c,d=x
        return e(d,-b,-c,a)
    def prod(x,y):
        a,b,c,d=x;u,v,w,z=y
        return e(a*u+b*w,a*v+b*z,c*u+d*w,c*v+d*z)
    def plus(x,y):return e(*(a+b for a,b in zip(x,y)))
    def shear(x,t):
        a,b,c,d=x
        return e(a+t*c,b+t*(d-a)-t*t*c,c,d-t*c)
    def D(x):return (x[0]*x[3]-x[1]*x[2])%p
    s={}
    def put(x,y):
        if x in s:raise ValueError('overlap')
        s[x]=y
    def pair(x,y):
        put(x,y);put(y,x)
    zero=e(0,0,0,0);put(zero,zero)
    A=e(0,1,1,0);B=e(0,1,-1,0)
    C=e(1,0,0,1);H=e(1,0,0,-1)
    Y=e(0,0,-1,1);W=e(-1,0,1,0);U=e(1,-1,0,0);V=e(0,-1,0,1)
    for loop in [[A,B,C,H],[Y,W,U,V]]:
        for x,y in zip(loop,loop[1:]+loop[:1]):put(x,y)
    for t in range(1,p):
        for x,y in [(A,B),(Y,V),(W,U)]:pair(shear(x,t),shear(y,t))
    G={x*x%p for x in range(1,p)}
    h=3 if p==7 else next(x for x in G if x*x%p==2)
    def R(r,d):return e(r-d,h*((r-d)*d+1),inv(h),d)
    b=h*inv(2)
    for r in [0,h]:
        for k in range(1,p,2):pair(R(r,b+k*h),R(r,b+(k+1)*h))
    pair(R(0,b),R(h,b))
    if len(s)!=8*p+3:raise ValueError('short block')
    if p==7:
        c=2
        data=list(zip((3,5,6),(2,5,3),(2,3,6),(1,4,5)))
    else:
        c=3
        u=9*inv(16)%p
        data=[(-i,-i*inv(u-1),-i*i*inv((u-1)**2*(u+1)),i) for i in sorted(G)]
    for a,t,r,z in data:
        for j in range(p):
            x=e(a,(a*(t-j)-r)*inv(c),0,0) if j else e(0,-r*inv(c),0,0)
            pair(x,e(j,j*(t-j)*inv(c),c,t-j))
        pair(e(a,(a*t-r)*inv(c),0,0),e(0,-z*inv(c),0,0))
    if set(s)!=set(s.values()) or len(s)!=p*p+8*p+2:raise ValueError('inputs')
    f={x:J(y) for x,y in s.items()}
    P={x:prod(x,f[x]) for x in s};S={x:plus(x,f[x]) for x in s}
    for col in [f,P,S]:
        if len(set(col.values()))!=len(s):raise ValueError('repeated column')
    for col in [s,P,S]:
        if {shear(x,1) for x in col.values() if x[2]}!={x for x in col.values() if x[2]}:
            raise ValueError('nonupper orbit')
    for col in [P,S]:
        if {J(x) for x in col.values()}!=set(col.values()):raise ValueError('adjugate')
    count=[sum(s[s[x]]!=x and bool(D(x))==k for x in s) for k in [1,0]]
    if count!=[4,4]:raise ValueError(count)
    if p==7:
        def num(x):return sum(i*7**(3-j) for j,i in enumerate(x))
        z=json.loads(Path(__file__).with_name('seeds.json').read_bytes())
        w={0:0}
        for cyc in z['cycles']:w.update(zip(cyc,cyc[1:]+cyc[:1]))
        for k in ['units','singular','three']:
            for x,y in z[k]:w[x]=y;w[y]=x
        if w!={num(a):num(b) for a,b in s.items()}:raise ValueError('seed mismatch')
    return dict(prime=p,h=h,rows=len(s),exceptions=count,nonupper=[sum(bool(x[2]) for x in c.values()) for c in [s,P,S]])
if __name__=='__main__':print(json.dumps([check(p) for p in [7,23,31,47,71,79,103,127]],indent=1))
