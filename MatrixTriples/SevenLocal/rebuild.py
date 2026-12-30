"""Expand both certificates without consulting either table, then cross-check.
Each candidate for a moving orbit consumes two input orbits and one joint
orbit in each of the product and sum columns. No solver is needed.
"""
from pathlib import Path
from itertools import product
from collections import Counter
from math import prod
import json,sys
base=Path(__file__).resolve().parent
q=7
Q=range(7)
K=range(1,7)
R=range(2401)
v=list(product(Q,repeat=4))
def read(path):return json.loads((base/path).read_bytes())
def e(a,b,c,d):return 343*(a%7)+49*(b%7)+7*(c%7)+d%7
def P(x,y):
    a,b,c,d=v[x];u,r,t,w=v[y]
    return e(a*w-b*t,b*u-a*r,c*w-d*t,d*u-c*r)
def S(x,y):
    a,b,c,d=v[x];u,r,t,w=v[y]
    return e(a+w,b-r,c-t,d+u)
def shear(x,i):
    a,b,c,d=v[x]
    return e(a+i*c,b+i*(d-a)-c*i*i,c,d-i*c)
J=[e(d,-b,-c,a) for a,b,c,d in v]
D=[(a*d-b*c)%7 for a,b,c,d in v]
T=[(a+d)%7 for a,b,c,d in v]
O=[min(shear(x,i) for i in Q) for x in R]
B=[min(O[x],O[J[x]]) for x in R]
pt=[min(x,J[x]) for x in R]
F={x for x in R if shear(x,1)==x}
def require(test,msg):
    if not test:raise ValueError(msg)
def verify(E):
    X=[x for x,y in E];A=[P(x,y) for x,y in E];C=[S(x,y) for x,y in E]
    require(sorted(X)==sorted(y for x,y in E),'partner domain')
    for col in [X,A,C]:require(len(set(col))==len(E),'matrix collision')
    for col in [A,C]:require(set(col)=={J[i] for i in col},'adjugates')
    return X,A,C
def expand_pairs(pairs):return [(x,y) for x,y in pairs]+[(y,x) for x,y in pairs if x!=y]
def start(z):
    E=[(0,0)]
    for c in z['cycles']:E.extend(zip(c,c[1:]+c[:1]))
    for key in ['units','singular','local','three']:E+=expand_pairs(z.get(key,[]))
    verify(E)
    return E
def rem(core):
    result=[]
    for col,rep in zip(verify(core),(O,B,B)):
        require(F<=set(col),'fixed orbit')
        require(set(col)=={shear(x,1) for x in col},'core not closed')
        taken=set(col)
        result.append({rep[x] for x in R if x not in taken})
    return result
def balance(core):
    X,Y,Z=rem(core)
    def qsum(a):return sum(T[i]**2-2*D[i] for i in a)%7
    def tr(a):return sum(T[i] for i in a)%7
    def pr(a):return prod(D[i] for i in a if D[i])%7
    return dict(core=len(core),residual=[len(X),len(Y),len(Z)],traces=[tr(X),tr(Z)],
                determinants=[pr(X),pr(Y)],quadratic_inputs=[qsum(X),tr(Y),qsum(Z)],
                quadratic=[(qsum(X)+2*tr(Y))%7,qsum(Z)])
def inspect(z):
    E=start(z)+expand_pairs(z['upper'])
    data=balance(E)
    for a in ['traces','determinants','quadratic']:require(len(set(data[a]))==1,a)
    X,Y,Z=rem(E)
    data['candidates']=sum(1 for x in X for y in R if x<O[y] and O[y] in X and
        bool(D[x])==bool(D[y]) and B[P(x,y)] in Y and B[S(x,y)] in Z)
    for x,y in z['orbits']:
        X.remove(O[x]);X.remove(O[y])
        Y.remove(B[P(x,y)]);Z.remove(B[S(x,y)])
        E+=expand_pairs([(shear(x,i),shear(y,i)) for i in Q])
    require(not X and not Y and not Z,'uncovered labels')
    verify(E)
    s=dict(E)
    f=[J[s[i]] for i in R]
    require(sorted(f)==list(R),'function')
    data.update(moved=sorted(x for x in R if s[s[x]]!=x),paired_rows=len(E))
    return data,f
def main():
    a,f=inspect(read('seeds.json'));b,g=inspect(read('seeds7.json'))
    failed=balance(read('search/rejected231.json'))
    require(failed['traces']==[6,6] and failed['determinants']==[6,6] and
            failed['quadratic']==[4,1],'failed case')
    require(f==read('witness2401.json') and g==read('total7.json'),'saved tables')
    print(json.dumps(dict(four=a,seven=b,rejected=failed,passed=True),indent=1))
if __name__=='__main__':main()
