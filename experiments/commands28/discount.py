"""Check the exact length and discounted redex of the normal prefix.

This script stops at a displayed G_i X_i. Its small test operators are not
the self-referential receipt classifier. No test establishes inequivalence.
"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from raw_tag_control import A, L, V, apps, I, F_LINEAR
from tag_replay import apply, verified_children

PI = L(L(V(1)))


def box(x):
    # All arguments of this helper are closed except inside tr and the
    # handler br. Use the actual shift there as well.
    from raw_tag_control import shift
    return L(L(shift(x, by=2)))


def un(x):
    return apps(x, PI, PI)


AR = L(L(A(un(V(1)), un(V(0)))))
BR = L(L(A(un(V(1)), box(V(0)))))


def pack(t, depth=0):
    if isinstance(t, V):
        assert t.i < depth
        return t
    if isinstance(t, A):
        return apps(V(depth + 1), pack(t.f, depth), pack(t.x, depth))
    return A(V(depth), L(pack(t.b, depth + 1)))


def tr(t):
    if isinstance(t, V):
        return un(t)
    if isinstance(t, L):
        return L(tr(t.b))
    return A(tr(t.f), box(tr(t.x)))


def unused(t, level=0):
    if isinstance(t, V):
        return t.i not in (level, level + 1)
    if isinstance(t, L):
        return unused(t.b, level + 1)
    return unused(t.f, level) and unused(t.x, level)


def allowed(t, seed):
    return t == PI or t == seed or (
        isinstance(t, L) and isinstance(t.b, L) and unused(t.b.b))


def wrap(count, t):
    for _ in range(count):
        t = L(t)
    return t


def build(h, i, f):
    assert h >= 2
    k = h // 2
    s = wrap(k + 6, V(3))
    d = box(tr(L(L(pack(f)))))
    fixed = [I] * k + [s, wrap(i, I), d, box(AR), box(BR)]
    x = V(0)
    w = L(apps(x, *fixed, apps(x, *([I] * k), x)))
    n = L(w) if (h - 1) % 2 else w
    for _ in range((h - 1) // 2):
        n = L(A(V(0), n))
    return n, apps(n, *([I] * k), n), apps(n, *fixed)


def first(t):
    if isinstance(t, A):
        if isinstance(t.f, L):
            return apply(t.f.b, t.x)
        left = first(t.f)
        if left is not None:
            return A(left, t.x)
        right = first(t.x)
        if right is not None:
            return A(t.f, right)
    if isinstance(t, L):
        b = first(t.b)
        if b is not None:
            return L(b)
    return None


def operands(t):
    if isinstance(t, L):
        yield from operands(t.b)
    if isinstance(t, A):
        if isinstance(t.f, L):
            yield t.x
        yield from operands(t.f)
        yield from operands(t.x)


def test(h, f, count):
    terms = [build(h, i, f) for i in range(count)]
    checked = 0
    for i, (n, x, g) in enumerate(terms):
        assert not verified_children(n)
        y = x
        for r in range(h):
            [operand] = list(operands(y))
            [after] = verified_children(y)
            assert after != y
            for j, (other, _, _) in enumerate(terms):
                assert allowed(operand, other) == (r + 1 == h and i == j)
                checked += 1
            y = after
        assert y == A(g, x)
        # Selected readback under a fixed cap. Failure to reach f is a test
        # failure only. The proof uses a specific forward decoder path.
        for _ in range(160):
            if g == f:
                break
            g = first(g)
            assert g is not None
        assert g == f
    return checked


def pending_control():
    # The first two-binder idea leaves a live redex in the recursive
    # argument before the last supply. Demonstrate the overlapping steps
    # on the old form at one suspension, using a normal dummy code.
    q, v = V(0), V(1)
    w = L(L(apps(q, PI, box(AR), box(BR), apps(v, I, v, q))))
    n = L(w)
    arg = L(apps(V(0), I, I))
    early = A(apply(w.b, n), arg)
    assert len(list(operands(early))) == 2
    immediate = apply(early.f.b, arg)
    [inside] = verified_children(early.f)
    simultaneous = apply(inside.b, arg)
    assert immediate != simultaneous
    assert simultaneous in verified_children(immediate)
    print("old pending q control: inner work overlaps the final supply")


def main():
    pending_control()
    trials = sum(test(h, f, 4) for f in [I, PI, F_LINEAR] for h in range(2, 13))
    print("132 normal seeds for h=2..12, tags 0..3, three control operators")
    print("PASS", trials, "gate tests, exactly the selected last operand is free")
    print("PASS complete single-step child sets and displayed signal reductions")


if __name__ == "__main__":
    main()
