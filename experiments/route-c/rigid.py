"""Literal beta tests with small printers and independent stack controls."""
from itertools import product

from beta import app, lam, parse, steps, subst
from spine import front, sum_binders
from normalization import erase

I = "(λx.x)"
T = f"(λh.h {I})"
D = f"(λr q.q r q (r r q) {I})"
PARS = "p g r d q"


def stage(a, t, w, v, guard=""):
    return f"({guard}p {PARS} {a} {t} {w} {v})"


def tail(a, t, guard=""):
    return f"({guard}g {PARS} {a} {t})"


def field(z, u, a, guard=""):
    v = tail(a, T, guard)
    h = stage(a, T, f"({a} {u})", v, guard)
    return (f"(λ{a}.{a} ({guard}d) q {z} "
            f"({guard}r r p g d q {z}) {h})")


succ = f"(λh.t h {I})"
# One literal layer with a variable-headed decoder stub, instead of ten.
raw = field("(d d q)", f"(t {I})", "b")
child = stage("a", succ, "w", tail("a", succ))
back = stage("a", succ, f"(a {raw})", tail("a", succ))
F = f"(λ{PARS} a t w v.{stage('a', 't', f'(a {raw})', f'({child} v)')})"
G = f"(λ{PARS} a t.{back} {tail('a', 't')})"
R = f"(λr p g d q z k.k z (r r p g d q {field('z', 'z', 'b')}))"


def close(source, env):
    # Substitute only free names in the hand-written template.
    return " ".join(env.get(w, w) for w in
                    source.replace("(", " ( ").replace(")", " ) ").split())


env = dict(p=F, g=G, r=R)
Q = f"(λd q z i.{close(field('z', 'z', 'a', 'i '), env)})"
env.update(d=D, q=Q)
z0 = parse(f"{D} {D} {Q}")
emit = parse(close(f"λz.{field('z', 'z', 'a')}", env))[0]
stream = parse(close("λz. r r p g d q z", env))[0]


def E(z):
    return subst(emit, z)


def cells(z):
    return subst(stream, z)


def enter(t, n):
    for _ in range(n):
        t = front(t)
    return t


def pair(t):
    assert lam(t) and t[0][0][0] == 0
    return t[0][0][1], t[0][1]


def test():
    for src in (F, G, D, R, Q):
        assert next(steps(parse(src)), None) is None
    assert [p for p, _ in steps(z0)] == [(0,)]
    # Opening the recursive call does not require touching the new copies.
    w = enter(z0, 6)
    assert lam(w)
    def unguard(t):
        if app(t) and t[0] == parse(I):
            return t[1]
        if isinstance(t, int):
            return t
        return tuple(map(unguard, t))
    assert unguard(w) == E(z0)
    # Actual stage and tail arities and the exposed back guard.
    v = E(z0)[0][1]
    aft = enter(v, 9)
    extra = enter(v[1], 7)
    assert aft[0][1][1] == extra[0][0][1][1]
    assert extra[1] == v[1]
    assert extra[0][0][1][1][0][0][1] == cells(z0)
    for depth in range(4):
        y = z0
        u = cells(z0)
        for _ in range(depth+1):
            first, u = pair(enter(u, 6))
            assert first == y
            y = E(y)
            assert u == cells(y)
        assert y[0][0][0][1] == first
    print("Normal templates, literal P, front/back and 10 stream cells passed")


def guards():
    # Erase a free box variable at the relevant depth. Distinguish actual
    # activations from administrative contractions in the boxes.
    def half(bits):
        a, b = ("(b r)" if bit else "r" for bit in bits)
        return f"(λr q.q r q ({a} {b} q) {I})"
    dd = parse(f"{D} {D}")
    counts = [0]*5
    for p in product(range(2), repeat=6):
        t = parse(f"λb.{half(p[:2])} {half(p[2:4])}")[0]
        if p[4]:
            t = (0, t[0]), t[1]
        if p[5]:
            t = t[0], (0, t[1])
        assert erase(t) == dd
        i = 0
        while i < 4:
            e = next(steps(t), None)
            if e is None:
                counts[i] += 1
                break
            path, u = e
            c = t
            for j in path:
                c = c[j]
            i += erase(c, sum_binders(t, path)) == dd
            t = u
        else:
            assert not any(p)
            counts[4] += 1
    assert counts == [32, 24, 6, 1, 1]
    print("Operator/argument box stops", counts)


def squares():
    # Record powers of E at every cell and at the seed of the last tail.
    def advance(seq, n):
        return [j+n for j in seq]
    def expose(seq, n):
        return seq[:-1] + list(range(seq[-1], seq[-1]+n+1))
    for s in range(1, 9):
        for t in range(32):
            n = s*t
            z = expose([0], n)
            left = list(range(s)) + advance(z, s)
            right = expose(expose([0], s), n)
            assert left == right == expose([0], n+s)
            if n:
                assert z[n-1] == n-1
    print("256 seed squares passed")


if __name__ == "__main__":
    test()
    guards()
    squares()
