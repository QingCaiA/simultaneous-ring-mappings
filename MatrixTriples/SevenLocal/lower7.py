"""Finite cross-check of the four case reductions in the paper proof, q=7.
Only Python standard library. Normalizations are applied before the wedge check.
For sum checks we restore every projective right factor.
"""
from itertools import product, permutations, combinations
from collections import Counter
import json
q=7
K=range(1,7)
M=list(product(range(7),repeat=4))
def sc(r,x):return tuple(z*r%7 for z in x)
def mat(a,b,c,d):return a%7,b%7,c%7,d%7
def mul(x,y):
    a,b,c,d=x;e,f,g,h=y
    return mat(a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
def add(x,y):return tuple((a+b)%7 for a,b in zip(x,y))
def project(x):return sc(pow(next(t for t in x if t),-1,7),x)
I=(1,0,0,1)
J={x:mat(d,-b,-c,a) for x in M for a,b,c,d in [x]}
D={x:(a*d-b*c)%7 for x in M for a,b,c,d in [x]}
G=[x for x in M if D[x]]
R=[x for x in G if project(x)==x]
inv={x:sc(pow(D[x],-1,7),J[x]) for x in G}
T=[x for x in G if (x[0]+x[3])%7==0]
def reps(proj):
    X=[x for x in T if not proj or project(x)==x]
    pool={(u,v) for u in X for v in X if mul(u,v)==sc(-1,mul(v,u))}
    n=len(pool);ans=[]
    for u,v in sorted(pool):
        if (u,v) not in pool:continue
        ans.append((u,v))
        for r in R:
            a,b=(mul(mul(r,i),inv[r]) for i in [u,v])
            pool.discard((project(a),project(b)) if proj else (a,b))
    return n,ans
def edges(c):
    return list(zip(c,c[1:]+c[:1]))
def wedge(E):
    return all(sum(x[i]*y[j]-y[i]*x[j] for x,y in E)%7==0 for i,j in combinations(range(4),2))
def match(seq):
    if not seq:
        yield []
        return
    x=seq[0]
    for y in seq[1:]:
        if (y-x)%6 in (1,5):continue
        for m in match([z for z in seq[1:] if z!=y]):yield [(x,y)]+m
def main():
    np,projective=reps(True)
    ne,actual=reps(False)
    out=Counter(projective_anti_pairs=np,projective_reps=len(projective),anti_pairs=ne,reps=len(actual))
    # Four noncentral images. Relax all constraints on the coefficients except nonzero.
    for u,v in projective:
        basis=[I,u,mul(v,u),v]
        for sizes in product([1,2,3],repeat=4):
            n=sum(sizes)
            if n>6:continue
            lines=[x for i,x in enumerate(basis) for _ in range(sizes[i])]
            choices=[[sc(t,x) for t in K] for x in lines[1:]]
            for tail in product(*choices):
                E=edges([I]+list(tail))
                out['four_size_'+str(n)]+=1
                if wedge(E):raise ValueError('four-line area')
    # Every possible six-cycle matching of inverse labels with no adjacent inverse.
    for m in match(list(range(6))):
        if all(y-x==3 for x,y in m):out['opposite']+=1
        elif sorted(min(y-x,6-y+x) for x,y in m)==[2,2,3]:out['mixed']+=1
        else:raise ValueError(m)
    # Non-opposite six-cycle, with vertices x,I,B,xB/d_B,AB,A.
    for A,B in actual:
        if D[A]!=6:continue
        for x in G:
            l=[x,I,B,sc(pow(D[B],-1,7),mul(x,B)),mul(A,B),A]
            out['mixed_test']+=1
            if wedge(edges(l)):raise ValueError('mixed area')
    # Two triangles in equal cyclic order. Products in the second triangle are
    # the adjugates in order. Normalized middle vertices are I and t, det(t)=-1.
    for x,y in actual:
        first=[x,I,y]
        for t in G:
            if D[t]!=6:continue
            second=[mul(a,t) for a in first]
            E=edges(first)+edges(second)
            out['triangles_test']+=1
            if len(set(first+second))<6 or not wedge(E):continue
            out['triangles_area_pass']+=1
            for r in R:
                out['right_factors_tested']+=1
                H={add(mul(a,r),J[mul(b,r)]) for a,b in E}
                if len(H)==6 and all(J[z]!=z and J[z] in H for z in H):raise ValueError('triangles survived')
    if (out['opposite'],out['mixed'])!=(1,3):raise ValueError(out)
    return dict(counts=out,passed=True)
if __name__=='__main__':print(json.dumps(main(),indent=1))
