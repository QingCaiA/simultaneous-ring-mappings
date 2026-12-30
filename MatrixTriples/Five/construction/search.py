"""Recreate the successful search branch from small parameters. Python 3.11+, no packages.
No certificate, old table, or Lean output is read. Stdout is the seed list.
The only non-exhaustive choices are for construction. No negative claim uses this program.
"""
from itertools import product, combinations_with_replacement
from collections import Counter, defaultdict
import json
import sys

Q = range(5)
M = range(625)
digits = list(product(Q, repeat=4))


def enc(a, b, c, d):
    return 125*(a % 5) + 25*(b % 5) + 5*(c % 5) + d % 5


def prod(x, y):
    a, b, c, d = digits[x]
    e, f, g, h = digits[y]
    return enc(a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)


def add(x, y):
    return enc(*(a+b for a, b in zip(digits[x], digits[y])))


def turn(x, j):
    a, b, c, d = digits[x]
    return enc(a+j*c, b+j*(d-a)-j*j*c, c, d-j*c)


adj = [enc(d, -b, -c, a) for a, b, c, d in digits]
unit = [(a*d-b*c) % 5 != 0 for a, b, c, d in digits]
pair = [min(x, adj[x]) for x in M]
orbit = [min(turn(x, j) for j in Q) for x in M]
both = [min(orbit[x], orbit[adj[x]]) for x in M]
moves = [x != turn(x, 1) for x in M]


def random32(seed):
    def next_int():
        nonlocal seed
        seed ^= (seed << 13) & 0xffffffff
        seed ^= seed >> 17
        seed ^= (seed << 5) & 0xffffffff
        return seed
    return next_int


def singular():
    # Use every nonzero top-row matrix and four five-element rank-one orbits.
    p = (1, 3, 4, 2)
    b = (2, 3, 4, 1)
    for t, j in product(range(4), Q):
        x = enc(t+1, b[t]-(t+1)*j, 0, 0) if j else enc(0, -p[t], 0, 0)
        y = enc(j, j*(t-j), 1, t-j)
        yield x, y
    yield enc(1, 2, 0, 0), enc(4, 1, 0, 0)
    yield enc(2, 3, 0, 0), enc(3, 4, 0, 0)


def diagonals():
    """Solve for multiplicities before choosing the upper-right entries.
    Diagonal (a,d) has number 5*a+d. The three banks are offset by 0, 25, 50.
    Choose the successful bank sizes and supports. Repeatedly exhaust a
    least-flexible bank entry in nondecreasing candidate order.
    """
    def key(a, d):
        return 5*min(a, d)+max(a, d)

    fixed = [6, 7, 8, 18]
    units = [5*a+d for a, d in product(range(1, 5), repeat=2)]
    left = [0]*75
    for x in set(units) - {17, 21, 22, 23}:
        left[x] = 5 - int(x in fixed)
    for i in range(1, 5):
        left[25+6*i] = left[50+6*i] = 2
    left[50] = 2
    for a, d in ((1, 2), (1, 3), (2, 4), (3, 4)):
        left[25+key(a, d)] = 5
    for a, d in ((0, 3), (0, 4), (1, 4), (2, 3)):
        left[50+key(a, d)] = 5 - int(a+d == 5)

    def trace_sum(offset):
        return sum(i//5+i%5 for i in range(25) if i % 6 and left[i+offset]) % 5
    if trace_sum(0) != trace_sum(50):
        raise ValueError("unbalanced orbit traces")

    rows, at = [], defaultdict(list)
    for x, y in combinations_with_replacement(units, 2):
        a, d = divmod(x, 5)
        e, h = divmod(y, 5)
        row = (x, y, 25+key(a*h % 5, d*e % 5), 50+key((a+h) % 5, (d+e) % 5))
        if all(left[v] for v in row):
            for v in set(row):
                at[v].append(len(rows))
            rows.append(row)
    low = [0]*75

    def ok(i):
        x, y, p, s = rows[i]
        return (left[x] > (x == y) and left[y] and left[p] and left[s]
                and all(i >= low[v] for v in rows[i]))

    def dfs(n, c=None):
        if not n:
            return []
        if c is None:
            c = min((v for v in range(75) if left[v]),
                    key=lambda v: sum(bool(ok(i)) for i in at[v]))
        prev = low[c]
        for i in reversed(at[c]):
            if ok(i):
                low[c] = i
                for v in rows[i]:
                    left[v] -= 1
                tail = dfs(n-1, c if left[c] else None)
                if tail is not None:
                    return tail + [rows[i][:2]]
                for v in rows[i]:
                    left[v] += 1
                low[c] = prev
        return None

    ans = dfs(28)
    if ans is None:
        raise ValueError("diagonals")
    return [(x, x, True) for x in fixed]+[(x, y, False) for x, y in ans]


def upper(pattern, blocked):
    """Lift the diagonal pattern. A record reserves X, its partner, P, S,
    and one occurrence of the pattern. Singleton rows have a single input.
    """
    rand = random32(6579)
    quota, low = Counter(pattern), Counter()
    rows, at, used = [], defaultdict(list), set()
    for typ in quota:
        a, b, fixed = typ
        for j, k in product(Q, repeat=2):
            if a == b and (j != k if fixed else j >= k):
                continue
            x, y = enc(a//5, j, 0, a % 5), enc(b//5, k, 0, b % 5)
            p, s = pair[prod(x, adj[y])], pair[add(x, adj[y])]
            if (not fixed and (p == adj[p] or s == adj[s])) or s in blocked:
                continue
            r = tuple(dict.fromkeys((x, y, 625+p, 1250+s)))
            for v in (*r, typ):
                at[v].append(len(rows))
            rows.append((r, typ, (x, y)))

    def ok(i):
        row, t, _ = rows[i]
        return quota[t] and low[t] <= i and used.isdisjoint(row)

    def dfs(rem):
        if not rem:
            return []
        pivot, options = None, None
        for v in at:
            if v in used or (isinstance(v, tuple) and not quota[v]):
                continue
            opts = [i for i in at[v] if ok(i)]
            if not opts:
                return None
            if options is None or len(opts) < len(options):
                pivot, options = v, opts
        while options:
            j = rand() % len(options)
            i = options[j]
            options[j] = options[-1]
            options.pop()
            row, typ, xy = rows[i]
            used.update(row)
            quota[typ] -= 1
            prev = low[typ]
            if typ == pivot:
                low[typ] = i+1
            tail = dfs(rem-1)
            if tail is not None:
                return tail+[xy]
            low[typ] = prev
            quota[typ] += 1
            used.difference_update(row)
        return None

    answer = dfs(len(pattern))
    if answer is None:
        raise ValueError("upper lift")
    return answer


def orbit_cover(core):
    """Exact cover on free orbits. Swap-delete active rows in each column,
    restoring them in reverse order. Every option retains its true pair (x,y).
    """
    locked = set()
    for x, y in core:
        locked.update((orbit[x], orbit[y], 625+both[prod(x, adj[y])],
                       1250+both[add(x, adj[y])]))
    cols = [offset+x for x in M if moves[x]
            for offset, reps in ((0, orbit), (625, both), (1250, both))
            if reps[x] == x and offset+x not in locked]
    pos = {v: i for i, v in enumerate(cols)}
    active = {v: [] for v in cols}
    rows, pair_of, at = [], [], []
    for x in M:
        if x not in pos:
            continue
        for y in M:
            if orbit[y] <= x or orbit[y] not in pos or unit[x] != unit[y]:
                continue
            p = 625+both[prod(x, adj[y])]
            s = 1250+both[add(x, adj[y])]
            if p not in pos or s not in pos:
                continue
            r = (x, orbit[y], p, s)
            at.append({v: len(active[v]) for v in r})
            for v in r:
                active[v].append(len(rows))
            rows.append(r)
            pair_of.append((x, y))

    def take(a):
        j = pos[a]
        cols[j] = cols[-1]
        pos[cols[j]] = j
        cols.pop()
        for i in active[a]:
            for v in rows[i]:
                if v != a:
                    idx, lst = at[i][v], active[v]
                    at[lst[-1]][v] = idx
                    lst[idx] = lst[-1]
                    lst.pop()

    def restore(a):
        for i in reversed(active[a]):
            for v in rows[i]:
                if v != a:
                    idx, lst = at[i][v], active[v]
                    if idx == len(lst):
                        lst.append(i)
                    else:
                        at[lst[idx]][v] = len(lst)
                        lst.append(lst[idx])
                        lst[idx] = i
        pos[a] = len(cols)
        cols.append(a)

    rand = random32(44885)
    visits = 0

    def dfs(m):
        nonlocal visits
        if not m:
            return []
        visits += 1
        if visits > 70000:
            raise RuntimeError("node limit reached")
        sing = [v for v in cols if v < 1250 and not unit[v % 625]]
        a = min(sing or cols, key=lambda v: len(active[v]))
        opts = active[a].copy()
        for j in range(len(opts)):
            w = j+rand() % (len(opts)-j)
            if len(opts) > 1 and (m > 10 or rand() % 3 == 0):
                best = -1
                for k in range(j, len(opts)):
                    score = sum(1.0/len(active[v]) for v in rows[opts[k]]) - 1.0/len(active[a])
                    score *= 1 + 0.0002*(rand() % 1000)
                    if score > best:
                        best, w = score, k
            opts[j], opts[w] = opts[w], opts[j]
            i = opts[j]
            for v in rows[i]:
                take(v)
            tail = dfs(m-1)
            if tail is not None:
                return tail+[pair_of[i]]
            for v in reversed(rows[i]):
                restore(v)
        return None

    print(f"{len(cols)} columns and {len(rows)} candidates", file=sys.stderr)
    answer = dfs(len(cols)//4)
    if answer is None:
        raise RuntimeError("no result on this branch")
    print(f"{visits} nonempty search states", file=sys.stderr)
    return answer


def search():
    sing = list(singular())
    blocked = {pair[add(x, adj[y])] for x, y in sing}
    top = upper(diagonals(), blocked)
    core = [(0, 0)] + sing + top
    tail = orbit_cover(core)
    return dict(fixed=sorted((x,y) for x,y in core if x==y),
                singular=sorted(sorted(t) for t in sing),
                upper=sorted(sorted((x,y)) for x,y in top if x!=y),
                orbits=sorted(tail))


if __name__ == '__main__':
    print(json.dumps(search()))
