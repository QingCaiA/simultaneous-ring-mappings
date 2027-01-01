"""Finite stress tests of the switching, fibre and integer correction arguments."""
from itertools import product
from collections import Counter
from random import Random

rng = Random(1729)

def require(ok, message):
    if not ok:
        raise ArithmeticError(message)

def field(p):
    def det(x):
        a,b,c,d=x
        return (a*d-b*c)%p
    def sub(x,y):
        return tuple((a-b)%p for a,b in zip(x,y))
    def mul(x,y):
        a,b,c,d=x
        e,f,g,h=y
        return ((a*e+b*g)%p, (a*f+b*h)%p, (c*e+d*g)%p, (c*f+d*h)%p)
    def inv(x):
        a,b,c,d=x
        r=pow(det(x),-1,p)
        return tuple(e*r%p for e in (d,-b,-c,a))
    mats=list(product(range(p),repeat=4))
    if p<=5:
        maximum=raw=0
        for s in mats:
            good=Counter()
            total=Counter()
            for x in mats:
                t=(x[0]+x[3])%p
                u=mul(x,sub(s,x))
                total[u]+=1
                if det(sub(s,(t,0,0,t))):
                    good[u]+=1
            maximum=max(maximum,max(good.values(),default=0))
            raw=max(raw,max(total.values()))
        require(maximum<=6 and raw>6, 'fibre bound or negative control')
        print(p,'max fibres (restricted, unrestricted)',maximum,raw)
    d=(p-1)&-(p-1)
    G=[x for x in mats if pow(det(x),d,p)==1]
    require(len(G)==d*p*(p*p-1),'group size')
    tests=0
    for _ in range(10000):
        a,r,u,t=(rng.choice(G) for _ in range(4))
        v=mul(u,t)
        w=mul(v,inv(u))
        c=mul(mul(w,a),inv(t))
        require(det(c)==det(a),'terminal determinant')
        if c==a:
            continue
        left=(r,mul(mul(v,inv(a)),r),mul(w,r))
        right=(mul(inv(r),a),mul(mul(inv(r),a),inv(t)),mul(inv(r),u))
        def diag(k):
            return tuple(mul(left[(i+k)%3],right[i]) for i in range(3))
        require(diag(0)==(a,u,v) and diag(1)==(v,c,u),'switch')
        require(diag(2)==(mul(w,a),mul(mul(a,inv(v)),u),mul(mul(v,inv(a)),u)),'cross products')
        require(len(set(left))==len(set(right))==3,'position collision')
        tests+=1
    print(p,'nontrivial switch tests',tests)

def correction(d):
    def margins(table):
        out=[[0]*d for _ in range(3)]
        for i,row in enumerate(table):
            for j,y in enumerate(row):
                out[0][i]+=y
                out[1][j]+=y
                out[2][(i+j)%d]+=y
        return out
    for _ in range(100):
        r,s,t=margins([[rng.randint(-9,9) for _ in range(d)] for _ in range(d)])
        a=[[0]*d for _ in range(d)]
        for j in range(d):
            a[j][0]+=r[j]
            a[0][j]+=s[j]
        a[0][0]-=sum(r)
        w=[x-y for x,y in zip(t,margins(a)[2])]
        L,rem=divmod(sum(i*y for i,y in enumerate(w)),d)
        require(rem==0,'integrality')
        for i in range(1,d):
            c=sum(w[i+1:])-L
            a[i][1]+=c
            a[0][0]+=c
            a[i][0]-=c
            a[0][1]-=c
        require(margins(a)==[r,s,t],'margin correction')
    print(d,'integer corrections',100)

if __name__=='__main__':
    for p in (3,5,13):
        field(p)
    for d in (4,8,16,32,64):
        correction(d)
