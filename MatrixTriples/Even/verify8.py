"""Independent check of rows8.csv. All matrix operations here are ordinary 2-by-2
operations. The field multiplication below uses an explicit power cycle, separately
from construct.py. Run with Python 3 and assertions enabled."""
import csv,collections,itertools
from pathlib import Path
def read(name):
    with (Path(__file__).resolve().parent/name).open(encoding="utf8",newline="") as f:
        h=csv.reader(f);next(h)
        return [tuple(map(int,row)) for row in h]
K=range(8)
cycle=(1,2,4,3,6,7,5)
def m(a,b):
    return cycle[(cycle.index(a)+cycle.index(b))%7] if a and b else 0
M=[[m(x,y) for y in K] for x in K]
assert all(M[a][b^c]==M[a][b]^M[a][c] for a,b,c in itertools.product(K,repeat=3))
def scale(k,X):return tuple(M[k][x] for x in X)
def mul(X,Y):
    a,b,c,d=X;e,f,g,h=Y
    return M[a][e]^M[b][g],M[a][f]^M[b][h],M[c][e]^M[d][g],M[c][f]^M[d][h]
def add(X,Y):return tuple(a^b for a,b in zip(X,Y))
def det(X):
    a,b,c,d=X
    return M[a][d]^M[b][c]
def inv(X):
    a,b,c,d=X
    return scale(M[det(X)].index(1),(d,b,c,a))
I=(1,0,0,1);J=(0,1,1,1);H=(1,1,0,1);O=(0,0,0,0)
def linear(i):return add(scale(i%8,I),scale(i//8,J))
def main():
    rows=read('rows8.csv');seeds=read('cover8.csv')
    assert len(rows)==4096 and all(len(r)==17 for r in rows)
    assert len(seeds)==64 and all(len(r)==8 for r in seeds)
    ring=set(itertools.product(K,repeat=4))
    F={r[:4]:r[4:8] for r in rows}
    Z={r[:4]:r[16] for r in rows}
    assert set(F)==ring and set(F.values())==ring
    assert all(mul(r[:4],r[4:8])==r[8:12] and add(r[:4],r[4:8])==r[12:16] for r in rows)
    assert {mul(x,F[x]) for x in ring}=={add(x,F[x]) for x in ring}==ring
    assert F[O]==O
    print('q=8 actual matrices: X, F, XF, X+F cover the ring once each. 4096 products and sums checked.')
    for j in range(4):assert sorted(s[j] for s in seeds)==list(range(64))
    for z,y,p,s,a,v,c,d in seeds:
        X=add(linear(z),H);Y=add(linear(c),mul(linear(d),H))
        assert F[X]==Y and Z[X]==z and Z[Y]==y and Z[mul(X,Y)]==p and Z[add(X,Y)]==s
        assert scale(a,linear(y))==linear(c) and scale(a,linear(v))==linear(d)
    field={linear(i) for i in range(64)}
    assert mul(J,J)==add(J,I) and all(det(x) for x in field-{O})
    ops=[I]+[add(J,scale(a,I)) for a in K]
    assert {scale(a,x) for x in ops for a in K[1:]}==field-{O}
    assert {x for x in ring if mul(x,J)==mul(J,x)}==field=={x for x in ring if Z[x]==-1}
    assert all(F[x]==scale(2,x) for x in field)
    acts=[(g,inv(g)) for g in ops]
    for g,h in acts:
        assert mul(g,h)==mul(h,g)==I
        for x in ring:
            assert F[mul(mul(g,x),h)]==mul(mul(g,F[x]),h)
    for x in ring:
        for a in K:assert F[scale(a,x)]==scale(a,F[x])
    print('conjugation tests 36864, scalar tests 32768, fixed field 64 with multiplier 2')
    tally=collections.Counter();free=set(ring)-{O};labels=set()
    while free:
        x=min(free)
        B={scale(a,mul(mul(g,x),h)) for g,h in acts for a in K[1:]}
        assert B<=free and x in B
        free-=B
        if x not in field:
            assert Z[x] not in labels
            labels.add(Z[x])
            assert all(Z[w]==Z[x] for w in B)
        tally[len(B),1 if not det(x) else 2]+=1
    assert labels==set(range(64)) and tally=={(7,2):9,(63,1):9,(63,2):55}
    assert all(bool(det(x))==bool(det(F[x]))==bool(det(mul(x,F[x]))) for x in ring)
    print('nonzero orbit counts (length,rank)',dict(tally),'cover8 gives the actual four-column cover.')
    print('sum rank changes (all rows)',sum(bool(det(x))!=bool(det(add(x,F[x]))) for x in ring))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('run with assertions')
    main()
