"""Reconstruct the witness with the successful small parameters.
No data files or packages are read. Python 3.11. Outputs JSON on stdout.
This is a search branch, never an infeasibility test.
"""
from collections import defaultdict
from itertools import product
from random import Random
import json
import sys

Q, H = range(7), (1,2,4)
M = range(7**4)
D = list(product(Q, repeat=4))


def enc(a,b,c,d):
    return 343*(a%7) + 49*(b%7) + 7*(c%7) + d%7


def scale(h,w):
    return enc(*(h*a for a in D[w]))


def conj(h,w):
    a,b,c,d = D[w]
    return enc(a,h*b,pow(h,-1,7)*c,d)


# Here z is the next input, so the function value is the adjugate of z.
def p(x,z):
    a,b,c,d = D[x]
    e,f,g,h = D[z]
    return enc(a*h-b*g, b*e-a*f, c*h-d*g, d*e-c*f)


def s(x,z):
    a,b,c,d = D[x]
    e,f,g,h = D[z]
    return enc(a+h,b-f,c-g,d+e)


def info(*a):
    print(*a,file=sys.stderr)


unit = [(a*d-b*c)%7 != 0 for a,b,c,d in D]
A = [enc(d,-b,-c,a) for a,b,c,d in D]
R = [min(scale(h,w) for h in H) for w in M]
J = [min(R[w],R[A[w]]) for w in M]
O = [min(R[conj(h,w)] for h in H) for w in M]
T = [min(O[w],O[A[w]]) for w in M]
L = [w for w in M if w and R[w]==w]
X = [enc(0,1,1,0), enc(0,1,-1,0), enc(1,0,0,1), enc(1,0,0,-1)]
Y = [enc(0,0,-1,1), enc(-1,0,1,0), enc(1,-1,0,0), enc(0,-1,0,1)]
arrows = [(x,z) for cycle in [X,Y] for x,z in zip(cycle,cycle[1:]+cycle[:1])]


def cover(a,b,c):
    """Exact cover of input H-orbits and paired output H-orbits.
    Returns ordered pairs of real representatives. Only identical resource
    records are merged. Singleton rows have x=z and consume just one input.
    """
    mask = defaultdict(int)
    rows, vals, seen = [], [], set()
    for x in sorted(a):
        for z in sorted(a):
            if z<x:
                continue
            for h in H if z!=x else (1,):
                y = scale(h,z)
                u,v = J[p(x,y)],J[s(x,y)]
                if u not in b or v not in c:
                    continue
                if (x==z)!=(A[u]==u) or (x==z)!=(A[v]==v):
                    continue
                row = frozenset([x,z,u+3000,v+6000])
                if row in seen:
                    continue
                seen.add(row)
                for i in row:
                    mask[i] |= 1<<len(vals)
                rows.append(row)
                vals.append((x,y))
    info('irregular component', len(a), len(b), len(c), 'choices',len(rows))
    blocked = []
    for row in rows:
        m = 0
        for x in row:
            m |= mask[x]
        blocked.append(m)

    def dfs(left, pool):
        if not left:
            yield []
            return
        v = min(left,key=lambda x:(mask[x]&pool).bit_count())
        opts = pool&mask[v]
        while opts:
            t = opts & -opts
            i = t.bit_length()-1
            opts ^= t
            for tail in dfs(left-rows[i],pool&~blocked[i]):
                yield [vals[i],*tail]

    need = a | {u+3000 for u in b} | {v+6000 for v in c}
    return sorted(sorted(row) for row in dfs(need,(1<<len(vals))-1))


def core():
    # Fixed classes of the extra conjugation, together with the forced squares.
    fixed = {w for w in L if R[conj(2,w)]==w}
    used_x = {R[x] for x,z in arrows}
    used_p = {J[p(x,z)] for x,z in arrows}
    used_s = {J[s(x,z)] for x,z in arrows}
    fixed_j = {J[w] for w in fixed}

    def close(start,key,paired):
        labels = {key[t] for t in start}
        return {w for w in L if key[w] in labels and (not paired or w==J[w])}

    left_x = close(fixed|used_x,O,False)-used_x
    left_p = close(fixed_j|used_p,T,True)-used_p
    sums_gl = {91,344,345,349,1032,1034,1105,1272}
    choices = cover({x for x in left_x if unit[x]},{u for u in left_p if unit[u]},sums_gl)
    info('unit covers in the selected support',len(choices))
    g = choices[0]
    # The six extra conjugation labels are from the image-line allocation.
    axis = {w for w in L if not unit[w] and
            (D[w][:2]==(0,0) or D[w][2:]==(0,0))}
    singular = ({x for x in left_x if not unit[x]} | axis |
                {x for x in L if O[x] in {400,50,1050,424,364,1112}})-used_x
    prod = {x for x in L if not unit[x] and 0 in D[x] and x==J[x]}-used_p
    sums = close(fixed_j|used_s|sums_gl|{10,22,50,426},T,True)-used_s-sums_gl
    sing = cover(singular,prod,sums)
    info('singular covers in the selected support',len(sing))
    return g,sing[0]


def tail(front):
    """On free conjugacy triples, a row uses two input groups, one
    paired product group and one paired sum group. MRV, singular layer first.
    """
    ban = [{O[x] for x,z in arrows},{T[p(x,z)] for x,z in arrows},
           {T[s(x,z)] for x,z in arrows}]
    for x,z in front:
        ban[0].update([O[x],O[z]])
        ban[1].add(T[p(x,z)])
        ban[2].add(T[s(x,z)])
    ids = [{x+3000*i for x in L if f[x]==x and x not in ban[i]}
           for i,f in enumerate([O,T,T])]
    cols = set.union(*ids)
    zs = [x for x in M if O[x] in ids[0]]
    rows,vals,by,seen = [],[],defaultdict(list),set()
    for x in sorted(ids[0]):
        for z in zs:
            if x>=O[z] or unit[x]!=unit[z]:
                continue
            u = T[p(x,z)]+3000
            if u not in cols:
                continue
            v = T[s(x,z)]+6000
            if v not in cols:
                continue
            row = (x,O[z],u,v)
            if row in seen:
                continue
            seen.add(row)
            for t in row:
                by[t].append(len(rows))
            vals.append((x,z))
            rows.append(row)
    del seen
    info('free groups',list(map(len,ids)),'choices',len(rows))
    sing = {v for v in cols if v<6000 and not unit[v%3000]}
    ms = {}
    for t in cols:
        a = bytearray((len(rows)+7)//8)
        for i in by[t]:
            a[i//8] |= 1<<(i%8)
        ms[t] = int.from_bytes(a,'little')
    rng = Random(7)
    calls = 0

    def dfs(rem,pool):
        nonlocal calls
        if not rem:
            return []
        calls += 1
        if calls>30000:
            raise RuntimeError('branch budget reached')
        times = {v:(ms[v]&pool).bit_count() for v in rem}
        if min(times.values())==0:
            return None
        a = min(sing&rem or rem,key=times.get)
        m = ms[a]&pool
        opts = []
        while m:
            t = m&-m
            opts.append(t.bit_length()-1)
            m ^= t
        opts.sort(key=lambda i:(1+rng.random()*.3)*sum(1/times[v] for v in rows[i] if v!=a),reverse=True)
        for i in opts:
            x,y,u,v = rows[i]
            z = dfs(rem.difference(rows[i]),pool&~(ms[x]|ms[y]|ms[u]|ms[v]))
            if z is not None:
                return [vals[i],*z]
        return None

    result = dfs(cols,(1<<len(rows))-1)
    info('nonempty tail states',calls)
    if result is None:
        raise RuntimeError('chosen branch failed')
    return result


def search():
    g,m = core()
    rest = tail(g+m)
    return dict(gl_cycle=X,rank_one_cycle=Y,fixed=[x for x,z in g if x==z],
                unit_pairs=[(x,z) for x,z in g if x!=z],rank_one_pairs=m,conjugate_pairs=rest)


if __name__=='__main__':
    print(json.dumps(search(),indent=1))
