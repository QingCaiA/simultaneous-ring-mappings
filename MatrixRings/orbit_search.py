"""Deterministic 7-orbit search on 3 by 3 binary matrices. Python 3.11, no solver."""

from collections import Counter
from pathlib import Path
import json
if not __debug__:raise RuntimeError('do not use -O')
R=range(512)
def act(x,v):return ((x&v).bit_count()&1)+2*(((x>>3)&v).bit_count()&1)+4*(((x>>6)&v).bit_count()&1)
ranks=[len({act(x,v)for v in range(8)}).bit_length()-1 for x in R]
def mul(x,y):
 z=0
 for i in range(3):
    for j in range(3):
       if x>>(3*i+j)&1:z^=((y>>(3*j))&7)<<(3*i)
 return z
I=273;g=4+8*5+64*2
assert all(act(I,v)==v for v in range(8))
p=[I]
for _ in range(7):p.append(mul(g,p[-1]))
assert p[-1]==I and len(set(p))==7
C=[[mul(mul(p[i],x),p[7-i])for x in R] for i in range(7)]
o=[min(r) for r in zip(*C)]
X=[x for x in R if x==o[x] and C[1][x]!=x]
print(Counter(ranks[x] for x in X),flush=True)
assert len(X)==72
rows=[]
for i,x in enumerate(X):
 for y in R:
    if C[1][y]==y or ranks[x]!=ranks[y]:continue
    z=mul(x,y);s=x^y
    if ranks[z]!=ranks[x] or C[1][z]==z or C[1][s]==s:continue
    rows.append((i,72+X.index(o[y]),144+X.index(o[z]),216+X.index(o[s]),y))
print(len(rows),flush=True)

def make(ids):
 f=[mul(g,x) if C[1][x]==x else None for x in R]
 for i in ids:
    u,b,c,d,y=rows[i]
    for m in C:f[m[X[u]]]=m[y]
 for v in (f,[x^y for x,y in enumerate(f)],[mul(x,y) for x,y in enumerate(f)]):assert sorted(v)==list(R)
 return f

# Swap-delete lists, with lazy undo of counts. A row touches four distinct columns.
def find():
 seed=998336
 def rng():
    nonlocal seed
    seed^=(seed<<13)&0xffffffff
    seed^=seed>>17
    seed^=(seed<<5)&0xffffffff
    return seed
 col=range(288)
 A=[[] for _ in col]
 pos=[[0]*4 for _ in rows]
 cr=[ranks[x] for x in X]
 for i,e in enumerate(rows):
    for j,c in enumerate(e[:4]):
       pos[i][j]=len(A[c])
       A[c].append((i,j))
 cnt=list(map(len,A))
 active=[True]*288
 def cover(a):
    active[a]=False
    for r,_ in A[a][:cnt[a]]:
       for j,c in enumerate(rows[r][:4]):
          if a==c:continue
          cnt[c]-=1
          k,t=cnt[c],pos[r][j]
          b,h=A[c][k]
          A[c][t],pos[b][h]=(b,h),t
          A[c][k],pos[r][j]=(r,j),k
 def undo(a):
    for r,_ in A[a][:cnt[a]]:
       for c in rows[r][:4]:
          if c!=a:cnt[c]+=1
    active[a]=True
 path=[]; visits=0
 def dfs(end,layer,limit):
    nonlocal visits
    if len(path)==end:return True
    visits+=1
    if visits>=limit:return False
    best=600;pick=[]
    for c in col:
       if not active[c] or (layer and (c>=216 or cr[c%72]!=layer)):continue
       if not cnt[c]:return False
       if cnt[c]<best:best=cnt[c];pick=[]
       if cnt[c]==best:pick.append(c)
    if not pick:return False
    a=pick[rng()%len(pick)]
    cand=[r for r,_ in A[a][:cnt[a]]]
    cover(a)
    while cand and visits<limit:
       j=rng()%len(cand);r=cand[j];cand[j]=cand[-1];cand.pop()
       path.append(r)
       cs=[c for c in rows[r][:4] if c!=a]
       for c in cs:cover(c)
       if dfs(end,layer,limit):return True
       for c in reversed(cs):undo(c)
       path.pop()
    undo(a)
    return False
 for layer,end,lim in [(1,7,8000),(3,30,50000),(0,72,40000)]:
    visits=0
    if not dfs(end,layer,lim):raise RuntimeError('search limit, inconclusive')
    print('layer',layer,'rows',len(path),'visits',visits,flush=True)
 assert sorted(c for i in path for c in rows[i][:4])==list(col)
 return path

if __name__=='__main__':
 path=find()
 f=make(path)
 print('selected',*path)
 assert f==json.loads((Path(__file__).parent/'data/binary.json').read_text(encoding='utf8'))
 print('PASS identical binary witness with three permutations')
