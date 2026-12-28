"""Bounded beta-cost search for a spelling conversion obstruction.

Find v -> A and v -> S with A not -> S, while A and S have a common
reduct only above the size of S. This is diagnostic evidence for why
Beta(v,A) cannot replace a directed payload reduction at the same price.
It is not a theorem about the C021 construction.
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

pool=[]
for n in range(1,10): pool += [t for t in terms(n) if closed(t)]
all_reach = {t: reach(t, 8) for t in pool}
for v in pool:
    rv = all_reach[v]
    for ss in rv:
        for aa in pool:
            if aa == v or ss in all_reach[aa]: continue
            common = all_reach[aa] & all_reach[ss]
            if not common: continue
            m = min(map(size, common))
            if m > size(ss):
                print("FOUND", "size(v,A,S,T)=", size(v), size(aa), size(ss), m)
                print("v =", show(v)); print("A =", show(aa)); print("S =", show(ss))
                print("common minimum size", m)
                raise SystemExit(0)
print("NO BOUNDED EXAMPLE")
