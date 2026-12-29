"""Cross-check arbitrary tag motion on two literal halves.

The comparison theorems use Lean. These finite checks cover the literal
selector, retraced argument, and two tempting but invalid shortcuts.
"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from discount import A, L, V, apps, I, PI, AR, BR, F_LINEAR, box, tr, pack, wrap
from tag_replay import apply, verified_children

S = wrap(6, V(3))
DUP = L(A(V(0), V(0)))
OMEGA = A(DUP, DUP)


def data(f):
    return box(tr(L(L(pack(f)))))


def half(f, t):
    x = V(0)
    return L(apps(x, S, box(t), data(f), box(AR), box(BR), A(x, x)))


def signal(f, t, u):
    return apps(half(f, u), S, box(t), data(f), box(AR), box(BR))


def motion(t):
    reached = {t}
    for _ in range(3):
        reached |= {v for x in reached for v in verified_children(x)}
    return reached


def step(t):
    # First of the redexes with an operand beginning in two lambdas.
    # This is a sufficient local condition, never a full eligibility test.
    if isinstance(t, A):
        if isinstance(t.f, L) and isinstance(t.x, L) and isinstance(t.x.b, L):
            return apply(t.f.b, t.x)
        left = step(t.f)
        if left is not None:
            return A(left, t.x)
        right = step(t.x)
        if right is not None:
            return A(t.f, right)
    if isinstance(t, L):
        inside = step(t.b)
        if inside is not None:
            return L(inside)
    return None


def check(f, t, u):
    w, v = half(f, t), half(f, u)
    l, r = verified_children(w), verified_children(v)
    assert l == {half(f, a) for a in verified_children(t)}
    assert r == {half(f, a) for a in verified_children(u)}
    start = A(w, v)
    g = signal(f, t, u)
    out = A(g, A(v, v))
    assert apply(w.b, v) == out
    assert verified_children(start) == (
        {A(x, v) for x in l} | {A(w, x) for x in r} | {out})
    for n in range(161):
        if g == f:
            return n
        nxt = step(g)
        assert nxt is not None and nxt in verified_children(g)
        g = nxt
    raise AssertionError("decoder did not finish in 160 steps")


def eta(x):
    return L(A(x, V(0)))  # closed x


def controls():
    w = half(I, PI)
    p = A(w, w)
    k = L(p)
    assert p in verified_children(A(k, k))
    assert A(k, k) != p
    # Eta at a closed W here denotes written lambdas, never an eta rule.
    # The two nested ordinary redexes have one parallel development to W.
    t = eta(eta(w))
    mid = eta(w)
    assert verified_children(t) == {mid}
    assert verified_children(mid) == {w}
    inner = apply(w.b, V(0))
    assert inner == w.b
    combined = L(apply(inner, V(0)))
    assert combined == w
    print("PASS administrative prefix lands back at the original call")
    print("PASS two nested expansions have one full parallel development")


def main():
    controls()
    tags = [I, PI, OMEGA, A(I, I), A(I, OMEGA), A(I, A(I, PI)),
            A(DUP, A(I, I)), L(A(I, V(0))), A(A(PI, OMEGA), A(I, I))]
    cases = {(x, y) for t in tags for x in motion(t) for y in motion(t)}
    lengths = [check(f, x, y) for f in (I, PI, F_LINEAR) for x, y in cases]
    print(f"PASS {len(tags)} tags, {len(cases)} descendant pairs, "
          f"{sum(x != y for x,y in cases)} unequal pairs")
    print(f"PASS {len(lengths)} first-step sets and decoder paths, "
          f"{min(lengths)} to {max(lengths)} double-binder contractions")


if __name__ == "__main__":
    main()
