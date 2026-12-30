"""Check the elementary six-orbit formula, with arbitrary h and prescribed nonidentity t.
The q=7 parameters are a finite supplement. For q=11 see the full solutions.
Integer field labels in extensions use base 3, low digit = constant coefficient.
"""
from itertools import product
import json

def require(ok,label):
    if not ok: raise ValueError(label)

def field(q):
    Q=range(q)
    if q not in (27,243):
        plus=[[(i+j)%q for j in Q] for i in Q]
        times=[[(i*j)%q for j in Q] for i in Q]
        poly=None
    else:
        n=3 if q==27 else 5
        # Digits in increasing order are coefficients of powers of T.
        plus=[[sum(((i//p+j//p)%3)*p for p in (3**k for k in range(n)))
               for j in Q] for i in Q]
        # Choose the first monic T^n-r(T) for which multiplication by T is a
        # single cycle of length q-1 on the nonzero field elements.
        for poly in range(1,q):
            cycle=[];x=1
            while x not in cycle and x:
                cycle.append(x)
                a=x*3//q
                x=x*3%q
                for _ in range(a): x=plus[x][poly]
            if x==1 and len(cycle)==q-1:break
        require(len(cycle)==q-1 and x==1,'primitive polynomial')
        times=[[0]*q for i in Q]
        for i,x in enumerate(cycle):
            for j,y in enumerate(cycle):times[x][y]=cycle[(i+j)%(q-1)]
    neg=[row.index(0) for row in plus]
    inv=[0]+[row.index(1) for row in times[1:]]
    return lambda x,y:plus[x][y],lambda *x:fold(times,x),neg.__getitem__,inv.__getitem__,poly

def fold(table,x):
    r=1
    for u in x:r=table[r][u]
    return r

def test(q):
    add,mul,neg,inv,mod=field(q)
    sub=lambda a,b:add(a,neg(b))
    sq=lambda a:mul(a,a)
    div=lambda a,b:mul(a,inv(b)) if b else None
    H=sorted({sq(x) for x in range(1,q)})
    require(len(H)*2==q-1 and neg(1) not in H,'square subgroup')
    Z=(0,0,0,0)
    def sc(h,x):return tuple(mul(h,u) for u in x)
    def plus(x,y):return tuple(add(a,b) for a,b in zip(x,y))
    def J(x):
        a,b,c,d=x
        return (d,neg(b),neg(c),a)
    def times(x,y):
        a,b,c,d=x;e,f,g,l=y
        dot=lambda i,j,k,r:add(mul(i,j),mul(k,r))
        return (dot(a,e,b,g),dot(a,f,b,l),dot(c,e,d,g),dot(c,f,d,l))
    def det(x):return sub(mul(x[0],x[3]),mul(x[1],x[2]))
    def key(x):
        if x==Z:return Z
        a=next(z for z in x if z)
        return sc(inv(a if a in H else neg(a)),x)
    def good(L):
        return Z not in L and len(set(map(key,L)))==len(L)
    def closed(L):
        return good(L) and {key(J(x)) for x in L}==set(map(key,L)) and all(J(x)!=x for x in L)

    roots={sq(a):a for a in H}
    def verify(h,t,r,d,v,T,b,slots):
        A=(r,0,0,neg(r)); B=(0,1,d,0); C=(0,neg(v),mul(v,d),0)
        X=[times(A,T),times(B,T),T,times(C,T)]
        Y=X[1:]+[sc(h,X[0])]
        P=[times(x,J(y)) for x,y in zip(X,Y)]
        S=[plus(x,J(y)) for x,y in zip(X,Y)]
        U,V=[S[i] for i in slots]
        x=sc(inv(sub(t,1)),plus(sc(b,V),sc(neg(1),J(U))))
        z=J(plus(J(U),sc(neg(1),x)))
        ext=X+[x,z];nexts=Y+[z,sc(t,x)]
        require(h in H and t in H[1:] and b in H,(h,t))
        require(det(T) and d and r in H and v in H and not det(x) and not det(z),'ranks')
        require(good(ext) and {key(e) for e in ext}=={key(e) for e in nexts},'inputs')
        onlyP=P+[times(x,J(z)),times(z,J(sc(t,x)))]
        onlyS=S+[plus(x,J(z)),plus(z,J(sc(t,x)))]
        require(closed(onlyP) and closed(onlyS),('closure',q,h,t,r,d,v,T,b))
        return [h,t,r,d,v,T,b,ext]
    checked=[]
    if q==7:
        # h,t,r,v,L,b. T is the adjugate of I-C+L(A-B).
        for h,t,r,v,L,b in [(1,2,2,2,2,4),(1,4,2,2,2,2),(2,2,1,4,1,1),
                            (2,4,1,4,1,4),(4,2,1,2,2,2),(4,4,1,2,2,1)]:
            d=div(add(1,sq(mul(L,r))),add(sq(L),sq(v)))
            T=(sub(1,mul(L,r)),sub(L,v),mul(d,add(L,v)),add(1,mul(L,r)))
            checked.append(verify(h,t,r,d,v,T,b,(1,3)))
    else:
        require(q>=19,'use explicit certificates in order 11')
        for h,t in product(H,H[1:]):
            r=inv(h); w=div(add(1,t),sub(1,t))
            eligible=[e for e in H[1:] if div(w,sub(sq(e),1)) in roots]
            require(len(eligible)==(q-3)//4,'two square classes')
            e=next(e for e in eligible if e!=r and e!=inv(t))
            L=mul(e,h);d=div(sub(sq(e),1),sq(sub(L,1)))
            v=roots[div(w,d)]
            T=(add(1,e),sub(1,L),mul(d,sub(1,L)),sub(1,e))
            checked.append(verify(h,t,r,d,v,T,1,(2,3)))
    require(len(checked)==len(H)*(len(H)-1),'count')
    return dict(q=q,modulus=mod,checked=len(checked),example=checked if q==7 else checked[0])

if __name__=='__main__':
    print(json.dumps([test(q) for q in (7,19,23,27,31,43,47,59,67,71,79,83)],indent=1))
