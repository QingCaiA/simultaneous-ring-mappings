"""Exhaust both six-orbit constructions over the indicated small prime fields."""
from itertools import product
from collections import Counter

def check(ok):
    if not ok:
        raise ValueError("core identity failed")

def run(q):
    H={i*i%q for i in range(1,q)}
    root={i*i%q:i for i in H}
    inv=lambda x:pow(x,-1,q)
    def sc(a,X):return tuple(a*x%q for x in X)
    def add(*Xs):return tuple(sum(e)%q for e in zip(*Xs))
    def J(X):
        a,b,c,d=X
        return (d,-b%q,-c%q,a)
    def mul(X,Y):
        a,b,c,d=X
        e,f,g,h=Y
        return tuple(i%q for i in [a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h])
    def det(X):
        a,b,c,d=X
        return (a*d-b*c)%q
    def tr(X):return (X[0]+X[-1])%q
    def key(X):
        lead=next(t for t in X if t)
        return sc(inv(lead) if lead in H else -inv(lead),X)
    def six(h,t,r,d,v,l,alpha,opposite):
        A=(r,0,0,-r%q)
        B=(0,1,d,0)
        C=(0,-v%q,v*d%q,0)
        I=(1,0,0,1)
        T=add(I,C,sc(-l,A),sc(l,B)) if opposite else add(I,sc(l,A),sc(1-l,B))
        X=[mul(M,T) for M in [A,B,I,C,sc(h,A)]]
        S=[add(a,J(b)) for a,b in zip(X,X[1:])]
        check(S[2 if opposite else 1]==sc(l,J(S[0])))
        U,V=S[1 if opposite else 2],S[3]
        check(det(T)!=0 and det(U)*det(V)!=0)
        if opposite:
            check(tr(mul(U,V))==8*h*(1+l)*inv(h+l)%q)
            check(det(U)==2*(1+l*l)*inv(l)%q)
            check(det(V)==2*h*(1+l)**2*(h*h+l*l)*inv(l*(h+l)**2)%q)
            check(det(S[0])==2*(1+l)*(h+1)*inv(l*(h+l))%q)
        else:
            check(tr(mul(U,V))==2*d*v*v*det(T)%q)
            check(det(S[0])==det(T)*(1-r*r)*inv((l-1)**2)%q)
        b=inv(alpha)
        x=sc(inv(t-1),add(sc(b,V),sc(-1,J(U))))
        z=J(add(J(U),sc(-1,x)))
        check(det(x)==det(z)==0 and det(U)*det(V)!=0 and tr(mul(x,J(z)))!=0)
        if opposite:
            check(tr(x)==tr(z)==0 and det(S[0])!=0)
            check(tr(mul(x,J(z)))==(-det(U))%q)
        else:
            check(tr(x)*tr(z)!=0 and (det(S[0])==0)==(h==1))
            if h==1:check(x==sc(-(l-1)*inv(t-1),J(S[0])))
        pairs=list(zip(X,X[1:]))+[(x,z),(z,sc(t,x))]
        P=[mul(i,J(j)) for i,j in pairs]
        check(P[:4]==[sc(det(T),M) for M in (sc(-1,mul(A,B)),B,sc(-1,C),sc(-h*v*r,B))])
        check(len({key(i) for i,j in pairs})==6)
        for column in [P,[add(i,J(j)) for i,j in pairs]]:
            keys={key(i) for i in column}
            check(len(keys)==6 and {key(J(i)) for i in column}==keys)
            check(all(J(i)!=i for i in column))
    counts=Counter()
    for h,t in product(H,H-{1}):
        r=inv(h)
        w=(1+t)*inv(1-t)%q
        cases=0
        for e in H-{1,r,t,inv(t)}:
            l=e*h%q
            d=(e*e-1)*inv((l-1)**2)%q
            y=w*inv(d)%q
            if y in H:
                six(h,t,r,d,root[y],l,1,False)
                counts['adjacent']+=1
                cases+=1
        check(cases>0)
    for h,l in product(H,H):
        R=-(1+l)*inv(l*(h+l))%q
        if R not in H:continue
        roots=[y for y in H if ((1+l*l)*(h+l)**2*y*y-4*h*l*(1+l)*(h+l)*y+h*(1+l)**2*(h*h+l*l))%q==0]
        if len(roots)!=2:continue
        for a,b in [roots,roots[::-1]]:
            six(h,b*inv(a)%q,root[R],-inv(l)%q,root[h*l*l*R%q],l,a,True)
            counts['opposite']+=1
    print(q,dict(counts))
if __name__=='__main__':
    for q in [19,23,31,43,47]:run(q)
