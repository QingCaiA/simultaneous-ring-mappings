"""The quadratic criterion for simultaneous local saturation, over some prime fields.
Enumerates every (h,lambda) and checks all positive cases as actual six-orbit tables.
"""
from itertools import product
import json

def check(q):
    H=sorted({i*i%q for i in range(1,q)})
    sq={v*v%q:v for v in H}
    def ratio(a,b):return a*pow(b,-1,q)%q
    I=(1,0,0,1)
    def times(x,y):
        a,b,c,d=x;e,f,g,h=y
        return ((a*e+b*g)%q,(a*f+b*h)%q,(c*e+d*g)%q,(c*f+d*h)%q)
    def scale(a,x):return tuple(a*b%q for b in x)
    def add(x,y):return tuple((a+b)%q for a,b in zip(x,y))
    def J(x):return (x[3],-x[1]%q,-x[2]%q,x[0])
    def det(x):return (x[0]*x[3]-x[1]*x[2])%q
    def tr(x):return (x[0]+x[3])%q
    def orbit(x):return min(scale(a,x) for a in H)
    def need(b):
        if not b:raise ValueError((q,h,l))
    cases=[];profiles=set()
    for h,l in product(H,H):
        R=ratio(-(1+l),l*(h+l))
        if R not in H:continue
        a=ratio(2*(1+l*l),l)
        c=ratio(2*h*(1+l)**2*(h*h+l*l),l*(h+l)**2)
        b=ratio(8*h*(1+l),h+l)
        roots=[y for y in H if (a*y*y-b*y+c)%q==0]
        if len(roots)!=2:continue
        cases.append([h,l,*roots])
        r=sq[R];d=ratio(-1,l);v=sq[h*l*l*R%q]
        A=(r,0,0,-r);B=(0,1,d,0);C=(0,-v,v*d,0)
        T=add(add(I,C),scale(l,add(B,scale(-1,A))))
        X=[times(z,T) for z in (A,B,I,C)]
        Y=X[1:]+[scale(h,X[0])]
        S=[add(x,J(y)) for x,y in zip(X,Y)]
        U,V=S[1],S[3]
        need(S[2]==scale(l,J(S[0])) and tr(U)==tr(V)==0)
        need(det(U)==a and tr(times(U,V))==b and det(V)==c)
        for u,w in (roots,roots[::-1]):
            t=ratio(w,u);k=ratio(1,u)
            profiles.add((h,t))
            x=scale(ratio(1,t-1),add(scale(k,V),scale(-1,J(U))))
            z=J(add(J(U),scale(-1,x)))
            need(det(x)==det(z)==tr(x)==tr(z)==0 and any(times(x,J(z))))
            xx=X+[x,z];yy=Y+[z,scale(t,x)]
            need(len(set(map(orbit,xx)))==6 and all(any(e) for e in xx))
            for col in ([times(i,J(j)) for i,j in zip(xx,yy)],[add(i,J(j)) for i,j in zip(xx,yy)]):
                vals=set(map(orbit,col))
                need(len(vals)==6 and all(J(p)!=p and orbit(J(p)) in vals for p in col))
    return dict(q=q,count=len(cases),profiles=len(profiles),parameters=cases if q<30 else cases[:1])

if __name__=='__main__':
    print(json.dumps([check(q) for q in (7,11,19,23,31,43,47,59,67,71,79,83)],indent=1))

