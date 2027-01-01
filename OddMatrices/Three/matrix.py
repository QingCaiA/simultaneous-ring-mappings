"""Full pointwise verification and independent replay of the cuts. Standard library, no solvers."""
import json,sys,argparse,hashlib
from array import array
from pathlib import Path
from arithmetic import arithmetic,check,ROOT

class Verify:
 def __init__(self,q):
    self.q=q;self.n=q**4;self.m=q*q
    A,P=arithmetic(q);self.A=A;self.P=P
    M=self.M=[r.index(0) for r in A]
    self.H=H=sorted({P[i][i] for i in range(1,q)})
    check(len(H)*2==q-1 and M[1] not in H and {P[h][h] for h in H}==set(H))
    self.norm={P[e][P[h][h]]:(e,P[h].index(1)) for e in [1,M[1]] for h in H}
    self.sc=[[P[h][u//q]*q+P[h][u%q] for u in range(self.m)] for h in range(q)]
    self.gen=next(g for g in H if len(self.powers(g))==len(H))
 def powers(self,g):
    s={1};a=g
    while a not in s:s.add(a);a=self.P[a][g]
    return s
 def pack(self,a,b,c,d):return ((a*self.q+b)*self.q+c)*self.q+d
 def dec(self,x):
    u,v=divmod(x,self.m);return (*divmod(u,self.q),*divmod(v,self.q))
 def J(self,x):
    a,b,c,d=self.dec(x);return self.pack(d,self.M[b],self.M[c],a)
 def times(self,x,y):
    a,b,c,d=self.dec(x);e,f,g,h=self.dec(y);A,P=self.A,self.P
    return self.pack(A[P[a][e]][P[b][g]],A[P[a][f]][P[b][h]],A[P[c][e]][P[d][g]],A[P[c][f]][P[d][h]])
 def plus(self,x,y):
    return self.pack(*(self.A[a][b] for a,b in zip(self.dec(x),self.dec(y))))
 def scale(self,h,x):
    r=self.sc[h];return self.m*r[x//self.m]+r[x%self.m]
 def det(self,x):
    a,b,c,d=self.dec(x);return self.A[self.P[a][d]][self.M[self.P[b][c]]]
 def C(self,x,inp=False):
    a,b,c,d=self.dec(x);check(c and self.det(x))
    e,r=self.norm[self.det(x)]
    return (e,self.P[r][self.A[a][d]])+((int(c in self.H),) if inp else ())
 def develop(self,rows):
    for x,z in rows:
        for h in self.H:
            for u in range(self.q):
                g=self.pack(h,u,0,1);inv=self.scale(self.P[h].index(1),self.J(g))
                yield (self.times(self.times(g,x),inv),self.times(self.times(g,z),inv))
 def reserve(self,doc):
    P=self.P
    for a,b,c,d in doc['blocks']:
        check(a*b*c*d and a!=c and P[a][d]!=P[b][c])
        i,j=self.A[a][d],self.A[b][c]
        check(i*j and i!=j and self.A[i][j])
        k=next(k for k in range(2,self.q) if P[a][k]!=c)
        for v in range(self.q):yield (self.pack(a,v,0,b),self.pack(c,P[k][v],0,d))
 def fill(self,core,pairs):
    N=self.n;f=array('I',[N])*N;f[0]=0
    def setrow(x,z):
        check(0<x<N and 0<z<N)
        y=self.J(z)
        for h in self.H:
            i=self.scale(h,x);check(f[i]==N,'reused input',x,i)
            f[i]=self.scale(h,y)
    for x,z in core:setrow(x,z)
    for x,z in pairs:setrow(x,z);setrow(z,x)
    check(N not in f)
    return f
 def audit(self,f):
    q=self.q;m=q*q;N=m*m;A=self.A;P=self.P;M=self.M
    g=self.sc[self.gen]
    ff=bytearray(N);pp=bytearray(N);ss=bytearray(N)
    unit=bad=cross=0
    for x,y in enumerate(f):
        a,b,c,d=self.dec(x);e,t,v,w=self.dec(y)
        p=self.pack(A[P[a][e]][P[b][v]],A[P[a][t]][P[b][w]],A[P[c][e]][P[d][v]],A[P[c][t]][P[d][w]])
        i,j,k,l=A[a][e],A[b][t],A[c][v],A[d][w];s=self.pack(i,j,k,l)
        if ff[y] or pp[p] or ss[s]:raise ValueError(('collision',x,y,p,s))
        ff[y]=pp[p]=ss[s]=1
        if f[g[x//m]*m+g[x%m]]!=g[y//m]*m+g[y%m]:raise ValueError('hom')
        isunit=P[a][d]!=P[b][c]
        if not isunit and P[i][l]!=P[j][k]:cross+=1
        if f[self.pack(w,M[t],M[v],e)]!=self.pack(d,M[b],M[c],a):
            bad+=1;unit+=int(isunit)
    check(unit==4*len(self.H) and bad==6*len(self.H))
    check(sys.byteorder=='little' and f.itemsize==4)
    return dict(distinct=list(map(sum,[ff,pp,ss])),generator=self.gen,exceptions=[unit,bad],cross=cross,F_sha256=hashlib.sha256(f).hexdigest())
 def bulk(self,doc,tests):
    X=[];B=[];S=[]
    def record(x,z):
        X.extend([self.C(x,True),self.C(z,True)])
        B.append(self.C(self.times(x,self.J(z))))
        S.append(self.C(self.plus(x,self.J(z))))
    rows=doc['bulk']
    for x,z in rows:record(x,z)
    for L in [X,B,S]:check(len(set(L))==len(L))
    m=len(self.H);q=self.q;n=len(rows)
    check(n==2*q-doc['holes'] and len(doc['blocks'])>=1)
    check(sum(v[0]!=1 for v in X)%2==sum(v[0]!=1 for v in B)%2)
    check(all(self.det(x)==0 and self.det(y)==0 for x,y in doc['rank']))
    check(all(self.det(x) and self.det(y) for x,y in doc['boundary']))
    core=doc['core'];rank=doc['rank'];boundary=doc['boundary'];reserve=list(self.reserve(doc))
    h,t=doc['h'],doc['t']
    for start,stop,c in [(0,4,h),(4,6,t)]:
        check(c in self.H)
        check(all(core[j][1]==core[j+1][0] for j in range(start,stop-1)) and core[stop-1][1]==self.scale(c,core[start][0]))
    check(len(core)==8 and all(a==b for a,b in core[6:]))
    f=self.fill(core,rank+boundary+reserve+list(self.develop(rows)))
    return f,dict(blocks=n,expanded_pairs=n*q*m,upper=len(reserve),boundary=len(boundary),rank=len(rank),singular_debt=sum(not self.det(self.plus(x,self.J(z))) for x,z in boundary),wrap=[h,t],input_minus=sum(e!=1 for e,_,_ in X),product_minus=sum(e!=1 for e,t in B))
