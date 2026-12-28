
"""Check all witnesses with plain arrays. Independent of the bit-orbit and Lean code.
Only --write rewrites our derived CSV files. Python 3.11+.
"""
from pathlib import Path
import csv, json, io, re, sys, ast
from collections import Counter
from itertools import product

if not __debug__:raise RuntimeError('Use normal Python, without -O')
root=Path(__file__).resolve().parent
data=root/'data'
def read(p):return p.read_text(encoding='utf-8-sig')
def csvfile(name):return [[int(x) for x in r] for r in list(csv.reader(read(data/name).splitlines()))[1:]]
def output(name,rows):
 out=io.StringIO()
 csv.writer(out,lineterminator='\n').writerows(rows)
 path=data/name
 if '--write' in sys.argv:path.write_bytes(out.getvalue().encode('utf8'))
 else:assert read(path)==out.getvalue(),name
def matrices(n,q):
 rng=range(n)
 M=[r for r in product(range(q),repeat=n*n)]
 if n==3:M=[tuple(reversed(r)) for r in M]
 pos={r:i for i,r in enumerate(M)}
 def add(x,y):return pos[tuple((u+v)%q for u,v in zip(M[x],M[y]))]
 def mul(x,y):
    return pos[tuple(sum(M[x][n*i+k]*M[y][n*k+j] for k in rng)%q for i in rng for j in rng)]
 def rank(x):
    return {q**r:r for r in range(n+1)}[len({
       tuple(sum(M[x][n*i+k]*v[k] for k in rng)%q for i in rng)
       for v in product(range(q),repeat=n)})]
 if n==2:
    J=[pos[(d,-b%q,-c%q,a)]for a,b,c,d in M]
 else:J=None
 return M,add,mul,rank,J

def cols(f,add,mul):
 a=list(range(len(f)))
 s=[add(i,v) for i,v in enumerate(f)]
 p=[mul(i,v) for i,v in enumerate(f)]
 for c in (f,s,p):assert sorted(c)==a
 inv=[[c.index(j) for j in a] for c in (f,s,p)]
 return s,p,inv

def check_math():
 paper=read(root/'研究结论.md')
 t=[list(map(int,v.split())) for v in re.findall('~~~text\n(.*?)\n~~~',paper,re.S)]
 return t
def cycles(perm):
 rest=set(range(len(perm)));result=[]
 while rest:
    e=min(rest);x=e;cycle=[]
    while x in rest:
       cycle.append(x);rest.remove(x);x=perm[x]
    assert x==e
    result.append(cycle)
 return result

def small():
 M,add,mul,r,J=matrices(2,3)
 tab=csvfile('rows.csv')
 f=[v[1]for v in tab]
 s,p,inv=cols(f,add,mul);z=[J[y]for y in f]
 src=read(root/'Lean/A1.lean')
 old=[ast.literal_eval(x) for x in re.findall(r': List ℕ :=\s*(\[[^]]+\])',src)]
 assert [f,*inv]==old
 assert f==check_math()[0]
 assert [[i,f[i],s[i],p[i],z[i],r(i),r(s[i]),*M[i],*M[f[i]]]for i in range(81)]==tab
 assert [[j,*w]for j,w in enumerate(zip(*inv))]==csvfile('inverses.csv')
 c=cycles(z)
 output('ternary_cycles.csv',[['cycle','length','rank','successive_vertices']]+
      [[i,len(t),r(t[0]),' '.join(map(str,t))]for i,t in enumerate(c)])
 bad=[i for i in range(81) if z[z[i]]!=i]
 assert bad==[7,12,15,19,28,29,45,57]
 assert Counter(r(i)for i in bad)=={1:4,2:4}
 g=[x for x in range(81) if r(x)==2]
 X=[i for i in bad if r(i)==2]; Y=[i for i in bad if r(i)==1]
 assert {J[s[i]] for i in X}=={s[i]for i in Y}
 print('M2 F3 |F,S,P|=81 each. Exceptions:',bad,'long cycles:',[v for v in c if len(v)>2])
 print('GL bad sums / rank one bad sums',sorted(s[i]for i in X),sorted(s[i]for i in Y))
 tables=read(root/'Lean/Tables.lean')
 def lit(tag):return ast.literal_eval(re.search('def '+tag+r' .*?:= (\[.*?\])',tables).group(1))
 assert lit('units')==g
 I=28
 def digest(tag):
    return int(re.search('def '+tag+r' .*?:= \(0x([0-9a-f]+)',tables).group(1),16)
 def unpack(n,i):return n>>(7*i)&127
 mt,at,dt,jt,rt=map(digest,('mn','an','dn','jn','rota'))
 for x,(a,b,c,d) in enumerate(M):
    assert unpack(jt,x)==J[x] and unpack(dt,x)==(a*d-b*c)%3
    for y in range(81):
       assert unpack(mt,x*81+y)==mul(x,y) and unpack(at,x*81+y)==add(x,y)
 iv={x:next(y for y in g if mul(x,y)==I)for x in g}
 cj={a:{x:mul(mul(a,x),iv[a])for x in g}for a in g}
 reps=set()
 for x,y in product(g,repeat=2):
    a=unpack(rt,81*x+y)
    cand=min((cj[b][x],cj[b][y])for b in g)
    assert (cj[a][x],cj[a][y])==cand
    reps.add(cand)
 assert sorted(reps)==lit('reps') and len(reps)==136
 print('M2 F3 verified 81^2 product and sum cells and all 2304 rotations onto 136 representatives')
 neg=[add(x,x)for x in range(81)]
 for x in g:
    for y in g:
       assert mul(mul(y,J[x]),x if unpack(dt,x)==1 else neg[x])==y

def binary():
 M,add,mul,r,_=matrices(3,2)
 f=json.loads(read(data/'binary.json'))
 s,p,inv=cols(f,add,mul)
 assert f==check_math()[1]
 src=read(root/'Lean/Binary.lean')
 for lab,col in zip(('values','backF','backS','backP'),[f,*inv]):
    v=int(re.search(r'def '+lab+r' : ℕ := (0x[0-9a-f]+)',src).group(1),16)
    assert v==sum(x<<(9*i)for i,x in enumerate(col))
 ranks=list(map(r,range(512)))
 assert all(ranks[x]==ranks[f[x]]==ranks[p[x]] for x in range(512))
 output('binary_rows.csv',[['x','f','sum','product','rank_x','rank_sum']]+[
     [x,f[x],s[x],p[x],ranks[x],ranks[s[x]]]for x in range(512)])
 output('binary_inverses.csv',[['output','input_for_f','input_for_sum','input_for_product']]+[
     [x,*u]for x,u in enumerate(zip(*inv))])
 g=172
 h=next(y for y in range(512) if mul(g,y)==273)
 C=[mul(mul(g,x),h)for x in range(512)]
 orbits=cycles(C)
 fixed={i for i,x in enumerate(C) if x==i}
 assert len(fixed)==8 and all(f[i]==mul(g,i) for i in fixed)
 assert all(C[f[x]]==f[C[x]] for x in range(512))
 rep={x:o[0] for o in orbits if len(o)==7 for x in o}
 assert len(rep)==504
 selected=[[t[0],f[t[0]],rep[f[t[0]]],rep[p[t[0]]],rep[s[t[0]]],ranks[t[0]]]for t in orbits if len(t)==7]
 assert len(selected)==72 and all(set(c)==set(rep.values())for c in (list(zip(*selected))[i]for i in (0,2,3,4)))
 output('binary_orbits.csv',[['x_min','y','orbit_f','orbit_product','orbit_sum','rank_x']]+selected)
 print('M3 F2 |F,S,P|=512 each. Fixed inputs:',sorted(fixed),'rank counts:',dict(Counter(ranks)))
 print('M3 F2 action, rank 1/2/3 free orbits:',[sum(t[-1]==i for t in selected)for i in (1,2,3)])
 print('M3 F2 reversed order F(X)*X has distinct count',len({mul(y,x)for x,y in enumerate(f)}))
def five():
 M,add,mul,rank,J=matrices(2,5)
 doc=json.loads(read(data/'gl2_f5_0exc_witness.json'))
 G={x for x in range(625)if rank(x)==2}
 z={x:x for x in doc['fixed_points']}
 for x,y in doc['two_cycles']:
    assert x!=y and x not in z and y not in z
    z[x]=y;z[y]=x
 assert z.keys()==G and all(z[z[x]]==x for x in G)
 f={x:J[z[x]]for x in G}
 assert set(f.values())==G and {mul(x,y)for x,y in f.items()}==G
 sums={add(x,y)for x,y in f.items()}
 assert add(30,f[30])==add(35,f[35])==0 and len(sums)==336
 print('GL2 F5 old certificate only: F,P each',len(G),'exceptions 0; distinct sums',len(sums),'S(30)=S(35)=0')
if __name__=='__main__':
 small();binary();five()
 print('PASS')
