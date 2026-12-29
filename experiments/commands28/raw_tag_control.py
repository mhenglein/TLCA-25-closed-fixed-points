"""Bounded control for the shared tagged delay with F = I.

This is a finite negative check, not the general proof.  It uses de Bruijn
terms and enumerates every one-step beta contraction (including under
binders) up to a small depth.  The shared W has one final tag occurrence and
passes it through its recursive call.
"""

from dataclasses import dataclass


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


def apps(f, *xs):
    for x in xs:
        f = A(f, x)
    return f


def shift(t, by=1, cutoff=0):
    if isinstance(t, V):
        return V(t.i + by if t.i >= cutoff else t.i)
    if isinstance(t, L):
        return L(shift(t.b, by, cutoff + 1))
    return A(shift(t.f, by, cutoff), shift(t.x, by, cutoff))


def subst(t, j, s, depth=0):
    if isinstance(t, V):
        if t.i == j + depth:
            return shift(s, depth)
        return t
    if isinstance(t, L):
        return L(subst(t.b, j, s, depth + 1))
    return A(subst(t.f, j, s, depth), subst(t.x, j, s, depth))


def beta(body, arg):
    # beta substitution followed by removal of the consumed binder
    out = subst(body, 0, arg)
    return out


def children(t):
    if isinstance(t, V):
        return []
    if isinstance(t, L):
        return [("b", t.b)]
    return [("f", t.f), ("x", t.x)]


def replace(t, path, value):
    if not path:
        return value
    head, *rest = path
    if isinstance(t, L):
        assert head == "b"
        return L(replace(t.b, rest, value))
    assert isinstance(t, A)
    if head == "f":
        return A(replace(t.f, rest, value), t.x)
    return A(t.f, replace(t.x, rest, value))


def redexes(t, path=()):
    if isinstance(t, A) and isinstance(t.f, L):
        yield path, beta(t.f.b, t.x)
    for k, c in children(t):
        yield from ((p, v) for p, v in redexes(c, path + (k,)))


def one_steps(t):
    return {replace(t, p, v) for p, v in redexes(t)}


def reachable(t, depth):
    seen = {t}
    layer = {t}
    for _ in range(depth):
        nxt = set().union(*(one_steps(u) for u in layer)) if layer else set()
        nxt -= seen
        seen |= nxt
        layer = nxt
    return seen


I = L(V(0))


def suspend(t, h):
    for _ in range(h):
        t = L(shift(t))
    return t


F_LINEAR = L(L(A(V(0), V(1))))  # lambda x. lambda a. a x


def delay(h, tag, F=I):
    # W = λv q t. I (v I^h v q t); indices under 3 binders are t=0,q=1,v=2.
    v, q, t = V(2), V(1), V(0)
    body = A(F, apps(v, *([I] * h), v, q, t))
    W = L(L(L(body)))
    N = suspend(W, h)
    return apps(N, *([I] * h), N, I, tag)


def tag(k):
    # Closed normal abstractions with no proper closed subterms.
    body = V(0)
    for _ in range(k + 2):
        body = A(V(0), body)
    return L(body)


def main():
    for h in (0, 1, 2):
        x, y = delay(h, tag(0)), delay(h, tag(1))
        rx, ry = reachable(x, 5), reachable(y, 5)
        common = rx & ry
        assert not common, (h, len(rx), len(ry), len(common))
        print(f"PASS h={h}: no common reduct within 5 arbitrary beta steps "
              f"({len(rx)} / {len(ry)} states)")
    for h in (0, 1, 2):
        x, y = delay(h, tag(0), F_LINEAR), delay(h, tag(1), F_LINEAR)
        rx, ry = reachable(x, 5), reachable(y, 5)
        common = rx & ry
        assert not common, ("linear", h, len(rx), len(ry), len(common))
        print(f"PASS linear F h={h}: no common reduct within 5 arbitrary beta steps "
              f"({len(rx)} / {len(ry)} states)")


if __name__ == "__main__":
    main()
