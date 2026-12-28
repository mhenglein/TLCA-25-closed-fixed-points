"""Check a bounded search and an explicit pair of incompatible reducts.

The small search checks only its finite pool. The separate A027 instance
verifies two concrete branches and exhausts the short branch's closure.
"""
from dataclasses import dataclass
from collections import deque

@dataclass(frozen=True)
class V:
    i: int
@dataclass(frozen=True)
class L:
    b: object
@dataclass(frozen=True)
class A:
    f: object
    x: object

def size(t):
    if isinstance(t, V): return 1
    if isinstance(t, L): return 1 + size(t.b)
    return 1 + size(t.f) + size(t.x)

def shift(d, cutoff, t):
    if isinstance(t, V): return V(t.i + d if t.i >= cutoff else t.i)
    if isinstance(t, L): return L(shift(d, cutoff+1, t.b))
    return A(shift(d, cutoff, t.f), shift(d, cutoff, t.x))

def subst(j, s, t, cutoff=0):
    if isinstance(t, V):
        if t.i == j + cutoff:
            return shift(cutoff, 0, s)
        return t
    if isinstance(t, L): return L(subst(j, s, t.b, cutoff+1))
    return A(subst(j, s, t.f, cutoff), subst(j, s, t.x, cutoff))

def contract(t):
    # beta redexes at every position; de Bruijn capture is handled by subst.
    out = []
    if isinstance(t, A) and isinstance(t.f, L):
        out.append(shift(-1, 0, subst(0, shift(1, 0, t.x), t.f.b)))
    if isinstance(t, L):
        for b in contract(t.b): out.append(L(b))
    elif isinstance(t, A):
        for f in contract(t.f): out.append(A(f, t.x))
        for x in contract(t.x): out.append(A(t.f, x))
    # keep deterministic duplicates out
    return list(dict.fromkeys(out))

def closed(t, depth=0):
    if isinstance(t, V): return t.i < depth
    if isinstance(t, L): return closed(t.b, depth+1)
    return closed(t.f, depth) and closed(t.x, depth)

def terms(n, depth=0):
    if n == 1:
        return [V(i) for i in range(depth)]
    out=[]
    for k in range(1,n-1):
        for f in terms(k, depth):
            for x in terms(n-1-k, depth): out.append(A(f,x))
    for b in terms(n-1, depth+1): out.append(L(b))
    return out

def reach(t, cap=9):
    seen={t}; q=deque([(t,0)])
    while q:
        u,d=q.popleft()
        if d == cap: continue
        for v in contract(u):
            if v not in seen:
                seen.add(v); q.append((v,d+1))
    return seen

def show(t, ctx=0):
    if isinstance(t,V): return f"x{ctx-t.i-1}" if t.i < ctx else f"?{t.i}"
    if isinstance(t,L): return f"(λ.{show(t.b,ctx+1)})"
    return f"({show(t.f,ctx)} {show(t.x,ctx)})"


def bounded(limit=9, depth=8):
    pool = [t for n in range(1, limit + 1) for t in terms(n) if closed(t)]
    tab = {t: reach(t, depth) for t in pool}
    def visited(x):
        if x not in tab:
            tab[x] = reach(x, depth)
        return tab[x]
    count = 0
    hits = 0
    for v in pool:
        for aa in visited(v):
            if aa == v:
                continue
            for ss in visited(v):
                if ss in visited(aa):
                    continue
                count += 1
                common = visited(aa) & visited(ss)
                if common and min(map(size, common)) > size(ss):
                    hits += 1
    print("bounded names", len(pool), "size <=", limit, "rounds of one step <=", depth,
          "pairs", count, "hits", hits, "no unbounded conclusion")


def iterate(fun, k, arg):
    for _ in range(k):
        arg = fun(arg)
    return arg


def instance(k=3, width=4):
    x = V(0)
    delta = L(A(x, x))
    loop = A(delta, delta)
    ident = L(x)
    h = L(A(A(loop, x), x))
    copies = lambda t: iterate(lambda w: A(w, t), width, loop)
    t = iterate(lambda w: A(h, w), k, ident)
    root = lambda w: A(L(copies(x)), w)
    u = ident
    # Outermost contraction of the next H is postponed until its input
    # has been expanded. Check the exact single redex at every position.
    previous = t
    for j in range(k):
        u = A(A(loop, u), u)
        nxt = iterate(lambda w: A(h, w), k - j - 1, u)
        assert nxt in contract(previous)
        assert root(nxt) in contract(root(previous))
        previous = nxt
    assert u == previous
    v, first, second, final = root(t), copies(t), root(u), copies(u)
    assert all(map(closed, (v, first, second, final)))
    assert first in contract(v)
    # Expand one inside each of the width positions at a time.
    for j in range(width):
        build = lambda w: iterate(lambda r: A(r, t), width - j - 1, A(iterate(lambda r: A(r, u), j, loop), w))
        part = ident
        for n in range(k):
            before = iterate(lambda w: A(h, w), k - n, part)
            part = A(A(loop, part), part)
            after = iterate(lambda w: A(h, w), k - n - 1, part)
            assert build(after) in contract(build(before))
    # No other reduct of the short branch exists. A join at second would
    # require the operator of first to become a lambda, excluded in the note.
    assert set(contract(second)) == {second, final}
    assert set(contract(final)) == {final}
    assert size(first) + size(second) < size(final)
    print("A027 instance", k, width, "sizes source, first, second, only join",
          *(size(q) for q in (v, first, second, final)))


if __name__ == "__main__":
    bounded()
    instance()
