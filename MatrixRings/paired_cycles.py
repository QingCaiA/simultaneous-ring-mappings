"""Second exclusion. Fix only a common right factor. Match product positions first,
without canonical conjugation, additive-orbit matching templates or the reverse-sum prune.
Counts are marked patterns and assignments, not global solution counts.
"""
if not __debug__:raise RuntimeError('do not run with -O')

from itertools import combinations,product
def patterns(cyc,k):
 n=len(cyc)
 def it(t,r):
    if len(t)<r:return
    if not t:
       yield {};return
    i=t[0]
    for j in t:
      if (j==i and not r) or cyc[i]==j or cyc[j]==i:continue
      for a in it([x for x in t if x!=i and x!=j],r-(i==j)):
          a[i]=j;a[j]=i; yield a
 return [tuple(t[i] for i in range(n)) for t in it(list(range(n)),k)]
def succ(n,s):
 return tuple(i+1 if i+1 not in (s,n) else 0 if i+1==s else s for i in range(n))
def sign(c,p):
 n=len(c)
 for ds in product((1,-1),repeat=n):
    if any(ds[i]*ds[c[i]]!=ds[j]*ds[c[j]] or i==j and ds[i]!=ds[c[i]] for i,j in enumerate(p)):continue
    if len({ds[i] for i,j in enumerate(p) if i==j})!=sum(i==j for i,j in enumerate(p)):continue
    if (sum(ds[i]==ds[c[i]]==-1 for i in c)+sum(ds[i]==1 and i==j for i,j in enumerate(p)))%2:yield ds
from collections import Counter
M=list(product(range(3),repeat=4))
def enc(a,b,c,d): return 27*(a%3)+9*(b%3)+3*(c%3)+d%3
J=[enc(d,-b,-c,a) for a,b,c,d in M]
D=[(a*d-b*c)%3 for a,b,c,d in M]
U=[i for i in range(81) if D[i]]
I=28
def mul(x,y):
 a,b,c,d=M[x];e,f,g,h=M[y]
 return enc(a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
X=[[mul(x,y) for y in range(81)] for x in range(81)]
neg=[enc(-a,-b,-c,-d) for a,b,c,d in M]
inv=[J[x] if D[x]==1 else neg[J[x]] for x in range(81)]

def add(x,y):return enc(*(a+b for a,b in zip(M[x],M[y])))
S=[[add(x,J[y]) for y in range(81)]for x in range(81)]
def compatible(a,c,h):
 b=[X[x][h]for x in a]
 u=[S[b[i]][b[c[i]]] for i in c]
 return 0 not in u and len(set(u))==len(c) and set(u)=={J[x] for x in u}
def trial(n,m,c,p):
 count=Counter()
 a=[I]*n;w=[0]*n
 def recur(i,r):
    if i==n:
      count[0]+=1
      if any(compatible(a,c,h) for h in U):count[1]+=1
      return
    u=a[i]
    it=[X[w[p[i]]][u] if D[u]==1 else neg[X[w[p[i]]][u]]] if p[i]<i else [neg[u]] if p[i]==i else U
    if c[i]<=i and p[i]>i:it=[a[c[i]]]
    for v in it:
      if c[i]<=i:
        if v!=a[c[i]]:continue
      elif v in a[:i+1]:continue
      t=X[u][J[v]]
      if t in w[:i] or (p[i]!=i and J[t]==t):continue
      if p[i]>i and J[t] in w[:i]:continue
      w[i]=t
      r2=r^int(D[u]==D[v]==2)^int(t==56)
      if i==n-1 and r2==0:continue
      if c[i]>i:a[c[i]]=v
      if i+1==m:
        for z in U:
          if z not in a[:m]:
            a[m]=z;recur(i+1,r2)
      else:recur(i+1,r2)
 recur(0,0)
 return count

def audit():
  print('n, first cycle length (0=single), permitted marked patterns, sign-feasible assignments, passing S')
  for n,m in [(4,0),(5,0),(6,0),(6,3),(7,0),(7,3)]:
     c=succ(n,m)
     cases=candidates=hits=0
     for k in range(n%2,3,2):
        for p in patterns(c,k):
           if k and not (p[0]==0 or (m and p[m]==m)):continue
           if not any(sign(c,p)):continue
           cases+=1
           hit=trial(n,m,c,p)
           candidates+=hit[0];hits+=hit[1]
     print(n,m,cases,candidates,hits,flush=True)
     assert hits==0
  print('PASS all marked cycle types excluded')
if __name__=='__main__':audit()
