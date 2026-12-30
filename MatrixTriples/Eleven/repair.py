"""Reconstruct the minimum-change certificates from parent.csv alone.
Run with no arguments to compare all outputs with the stored proof data.
Use --write DIR to create the six reconstructed files in a new folder.
"""
from itertools import product, permutations
from collections import Counter, defaultdict
from pathlib import Path
import csv, json
root=Path(__file__).resolve().parent
H=(1,3,4,5,9)
Z=(0,)*4
M=list(product(range(11),repeat=4))
N={x:i for i,x in enumerate(M)}
def sc(x,h):return tuple(c*h%11 for c in x)
def plus(x,y):return tuple((a+b)%11 for a,b in zip(x,y))
def times(x,y):
 a,b,c,d=x;e,f,g,h=y
 return ((a*e+b*g)%11,(a*f+b*h)%11,(c*e+d*g)%11,(c*f+d*h)%11)
def unit(x):return bool((x[0]*x[3]-x[1]*x[2])%11)
def J(x):return (x[3],-x[1]%11,-x[2]%11,x[0])
with (root/'parent.csv').open(encoding='utf-8-sig') as f:
 r=csv.reader(f);next(r)
 rows=[tuple(map(int,line)) for line in r]
X=[a[:4] for a in rows];Y=[a[4:8] for a in rows];A=[a[8] for a in rows]
V=range(len(X))
O={sc(x,h):i for i,x in enumerate(X) for h in H}
f={O[Y[i]]:i for i in V};p={O[times(X[i],Y[i])]:i for i in V}
def opts(x,y):return {O[u]:a for a in H if (u:=plus(x,sc(y,a)))!=Z}
G=[opts(x,y) for x,y in zip(X,Y)]
D=sorted(set(V)-set().union(*G))
def tasks(d):
 for i,x in enumerate(X):
  for a in H:
   y=plus(sc(X[d],a),sc(x,-1))
   if y==Z or unit(x)!=unit(y) or (z:=times(x,y))==Z:continue
   yield i,f[O[y]],p[O[z]]
T=[list(tasks(d)) for d in D]
def check(t):
 return all(len(set(s))==len(t) for s in zip(*t))
def fit(ts):
 s=set().union(*ts)
 a,b,c=map(set,zip(*ts))
 for l in permutations(sorted(s-b)):
  ext=[]
  for i,j in zip(sorted(s-a),l):
   if i==j or unit(X[i])!=unit(Y[j]) or (z:=times(X[i],Y[j]))==Z:break
   ext.append((i,j,p[O[z]]))
  else:
   if {z for i,j,z in ext}==s-c:yield ts+ext
from collections import deque
import argparse
def search():
 idx=[defaultdict(list) for _ in D]
 for w,r in zip(T,idx):
  for e in w:r[e[0]].append(e)
 for h in range(3):
  for o in [w for w in range(3) if w!=h]:
   t=3-h-o
   inx=defaultdict(set)
   for z in T[t]:
    for u in z:inx[u].add(z)
   low=[g for g in T[t] if len(set(g))==2]
   for e in T[h]:
    for f in idx[o][e[1]]:
     if not check([e,f]):continue
     S=set(e+f)
     C=set().union(*(inx[a] for a in S))
     if len(S)==3:C.update(low)
     if len(S)==2:C=T[t]
     for g in C:
      if len(S.union(g))>5 or not check([e,f,g]):continue
      R=[u for i,u in sorted([(h,e),(o,f),(t,g)])]
      if (h,o)!=min((i,j) for i in range(3) for j in range(3) if R[i][1]==R[j][0]):continue
      yield R
def solve(L):
 # Menu indexed by sum label. Preserve the old multiplier if two options coincide.
 OY=[O.get(plus(X[i],sc(Y[i],A[i]))) if i not in L else None for i in V]
 menus=[opts(X[i],Y[L[i]]) if i in L else G[i] for i in V]
 C=[[(d,int(OY[i]!=d)) for d in w] for i,w in enumerate(menus)]
 own={v:i for i,v in enumerate(OY) if v!=None}
 pick={i:y for y,i in own.items()}
 for x in sorted(set(V)-set(pick)):
  q=deque([x]);inq={x};pred={}
  dx=[99999]*len(X);dy=dx[:];dx[x]=0
  best=(99999,0)
  while q:
   i=q.popleft();inq.remove(i)
   for j,w in C[i]:
    v=dx[i]+w
    if v>=dy[j]:continue
    dy[j]=v;pred[j]=i
    if j not in own:
     best=min(best,(v,j));continue
    u=own[j]
    e=v-int(OY[u]!=j)
    if e<dx[u]:
     dx[u]=e
     if u not in inq:q.append(u);inq.add(u)
  if best[0]>=99999:return None,[i for i in V if dx[i]!=99999]
  y=best[1]
  while True:
   i=pred[y];old=pick.get(i);pick[i]=y;own[y]=i
   if i==x:break
   y=old
 # Difference constraints on the prices of right vertices.
 v=[0]*len(X);q=deque(V);seen=set(V)
 while q:
  j=q.popleft();seen.remove(j)
  i=own[j]
  base=v[j]-int(OY[i]!=j)
  for y,w in C[i]:
   if v[y]>base+w:
    v[y]=base+w
    if y not in seen:q.append(y);seen.add(y)
 u=[int(OY[i]!=pick[i])-v[pick[i]] for i in V]
 changes={i:(L.get(i,i),menus[i][pick[i]]) for i in V if pick[i]!=OY[i]}
 assert all(u[i]+v[y]<=w for i in V for y,w in C[i])
 assert sum(u)+sum(v)==len(changes)
 return changes,v
def enum6():
 candidates=[[e for e in L if e[0]==e[2]] for L in T]
 for w in product(*candidates):
  if not check(w):continue
  U=set().union(*w)
  for S in ([U] if len(U)==6 else [U|{j} for j in V if j not in U and not unit(X[j])]):
   a,b,c=map(set,zip(*w))
   for perm in permutations(sorted(S-b)):
    res=list(w)
    for i,j in zip(sorted(S-a),perm):
     if i==j or O.get(times(X[i],Y[j]))!=O[times(X[i],Y[i])]:break
     res.append((i,j,i))
    else:yield tuple(sorted(res))

def cert(trades,k,out):
 best=99999; certificates=[]; chosen=None
 for ts in sorted(set(trades)):
  changes,v=solve({i:j for i,j,z in ts})
  if changes is None:
   certificates.append(dict(trade=ts,hall=v))
  else:
   certificates.append(dict(trade=ts,cost=len(changes),change=changes,v=v))
   if len(changes)<best:
    best=len(changes)
    chosen=changes
 if not chosen:raise ValueError('no witness')
 F={Z:Z}
 for i in V:
  j,a=chosen.get(i,(i,A[i]))
  for h in H:F[sc(X[i],h)]=sc(Y[j],h*a)
 if len(F)!=14641 or len(set(F.values()))!=14641 or len({times(x,y) for x,y in F.items()})!=14641 or len({plus(x,y) for x,y in F.items()})!=14641:
  raise ValueError('full extension')
 values=[N[F[x]] for x in M]
 for name,val in [('prices' if k==5 else 'prices6',certificates),('changes'+str(k),chosen),('repair'+str(k),values)]:
  if out:
   (out/(name+'.json')).write_text(json.dumps(val,indent=1 if name.startswith('changes') else None),encoding='utf8')
  elif json.loads((root/(name+'.json')).read_bytes())!=json.loads(json.dumps(val)):
   raise ValueError(name)
 return dict(orbit_support=k,candidates=len(certificates),feasible=sum('cost' in m for m in certificates),cost=best,changed_rows=5*best)

if __name__=='__main__':
 parser=argparse.ArgumentParser(description=__doc__)
 parser.add_argument('--write',type=Path)
 out=parser.parse_args().write
 if out:out.mkdir(parents=True,exist_ok=False)
 W=list(search())
 if len(W)!=175 or any(len(set().union(*w))!=5 for w in W):raise ValueError('support')
 print(cert((tuple(sorted(t)) for w in W for t in fit(w)),5,out))
 print(cert(enum6(),6,out))
