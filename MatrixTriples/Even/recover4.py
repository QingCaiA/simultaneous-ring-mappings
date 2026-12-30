"""Parse the four-field table or verify its archived numeric copy. No imports from the q=8 construction."""
from pathlib import Path
import sys, re, hashlib, json, itertools, collections
out = Path(__file__).resolve().parent
def raw(src):
    piece=src[src.index("def permTable "):src.index("def backPerm ")]
    rows=re.findall(r'\(pick a +(\d+) +(\d+) +(\d+) +(\d+)\)',piece)
    assert len(rows)==64 and (piece.count('pick b'),piece.count('pick c'),piece.count('pick d'))==(16,4,1)
    return [int(n) for row in rows for n in row]
def m(x,y):
    a=(x&1)*y
    b=(x>>1)*(y<<1)
    return a^b^(7 if b&4 else 0)
def unpack(x):return tuple(x>>k&3 for k in (0,2,4,6))
def pack(v):return sum(x<<(2*i) for i,x in enumerate(v))
def mul(x,y):
    a=unpack(x);b=unpack(y)
    return pack(m(a[i],b[j])^m(a[i+1],b[j+2]) for i in (0,2) for j in (0,1))
def singular(x):
    a,b,c,d=unpack(x)
    return m(a,d)==m(b,c)
def check(F):
    X=range(256);I=pack([1,0,0,1]);g=pack([2,1,1,0])
    def powg(x,n):
        a=I
        for i in range(n):a=mul(a,x)
        return a
    assert powg(g,5)==I and g!=I
    def conj(x):return mul(mul(g,x),powg(g,4))
    def sc(a,x):return pack(m(a,i) for i in unpack(x))
    assert sorted(F)==sorted(x^F[x] for x in X)==sorted(mul(x,F[x]) for x in X)==list(X)
    assert all(F[sc(a,x)]==sc(a,F[x]) for x in X for a in range(4))
    assert all(F[conj(x)]==conj(F[x]) for x in X)
    fixed={x for x in X if x==conj(x)}
    assert fixed=={sc(a,I)^sc(b,g) for a in range(4) for b in range(4)}
    assert len(fixed)==16 and F[I] not in (0,I) and all(F[x]==mul(F[I],x) for x in fixed)
    acts=set()
    for u in X:
        if singular(u):continue
        v=next(i for i in X if mul(u,i)==I)
        acts.add(tuple(mul(mul(u,i),v) for i in X))
    C={a for a in acts if all(F[a[i]]==a[F[i]] for i in X)}
    def order5(a):return a!=tuple(X) and all(a[a[a[a[a[i]]]]]==i for i in X)
    A5=set(filter(order5,acts))
    assert (len(acts),len(A5),len(C&A5))==(60,24,4)
    todo=set(X)-{0};counts=collections.Counter()
    while todo:
        x=min(todo);orb=set()
        for j in range(5):
            orb.update(sc(a,x) for a in range(1,4));x=conj(x)
        assert orb<=todo
        counts[len(orb),1 if singular(x) else 2]+=1
        todo-=orb
    assert counts=={(3,2):5,(15,1):5,(15,2):11}
    print("q4 permutations 3 x 256, scalar tests 1024, g tests 256, fixed 16, F(I) =",unpack(F[I]))
    print("nonzero (length,rank):",dict(counts),"conjugation actions, order 5, order 5 commuting, all commuting",len(acts),len(A5),len(C&A5),len(C))
    print("rank one -> two, two -> one (sum)",*(sum(singular(x)==b and singular(x^F[x])!=b for x in range(1,256)) for b in (True,False)))
if __name__=='__main__':
    if not __debug__:raise RuntimeError("run with assertions")
    file=out/"table4.json"
    if len(sys.argv)>1:
        data=Path(sys.argv[1]).read_bytes()
        obj=dict(source_sha256=hashlib.sha256(data).hexdigest(),F=raw(data.decode("utf-8-sig")))
        if file.exists():assert json.loads(file.read_bytes())==obj
        else:file.write_text(json.dumps(obj)+"\n",encoding="utf8")
    check(json.loads(file.read_bytes())["F"])
