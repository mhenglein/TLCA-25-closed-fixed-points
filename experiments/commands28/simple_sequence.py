"""Tiny exact-syntax check for the simplified C025 index stream.

This is a private diagnostic, not a proof of the whole delivery compiler.  It
checks the intended free paths d(tr n) -> tr(succ n),
s(tr n) -> tr(succ(succ n)), and the two raw e-address root contractions.
"""

from dataclasses import dataclass


@dataclass(frozen=True)
class V:
    name: str


@dataclass(frozen=True)
class L:
    name: str
    body: object


@dataclass(frozen=True)
class A:
    fn: object
    arg: object


def app(*xs):
    out = xs[0]
    for x in xs[1:]:
        out = A(out, x)
    return out


def subst(term, name, value):
    if isinstance(term, V):
        return value if term.name == name else term
    if isinstance(term, A):
        return A(subst(term.fn, name, value), subst(term.arg, name, value))
    assert isinstance(term, L)
    if term.name == name:
        return term
    return L(term.name, subst(term.body, name, value))


def lam2(x, y, body):
    return L(x, L(y, body))


pi = lam2("x", "y", V("x"))


def box(u):
    return lam2("a", "b", u)


def tr(t):
    if isinstance(t, V):
        return app(V(t.name), pi, pi)
    if isinstance(t, L):
        return L(t.name, tr(t.body))
    return app(tr(t.fn), box(tr(t.arg)))


def numeral(n):
    out = pi
    for _ in range(n):
        out = L("e", L("c", app(V("c"), out)))
    return out


def succ(n):
    return L("e", L("c", app(V("c"), n)))


d = L("u", L("e", L("c", app(V("c"), pi, pi, box(V("u"))))))
s = L("u", app(d, app(d, V("u"))))
e = L("t", V("t"))


def two_lambdas(t):
    return isinstance(t, L) and isinstance(t.body, L)


def d_step(n):
    assert two_lambdas(n), "d's selected operand must start with two lambdas"
    return subst(d.body, "u", n)


def s_steps(n):
    assert two_lambdas(n)
    after_s = subst(s.body, "u", n)
    inner = d_step(n)
    # The outer d is selected only after the inner redex has exposed a
    # two-binder translated numeral.
    assert after_s == A(d, A(d, n))
    return d_step(inner), A(d, inner)


def e_root(t):
    assert two_lambdas(t)
    return subst(e.body, "t", t)  # only the cost-shape is tested


def show(_):
    return "term"


def main():
    ts = []
    cur = tr(numeral(0))
    for i in range(7):
        expected = tr(numeral(2 * i))
        assert cur == expected
        odd = d_step(cur)
        assert odd == tr(numeral(2 * i + 1))
        assert two_lambdas(cur) and two_lambdas(odd)
        assert cur not in ts and odd not in ts
        ts.extend([cur, odd])
        nxt, _ = s_steps(cur)
        assert nxt == tr(numeral(2 * i + 2))
        # Both e(index i) and e(d(index i)) have a two-binder operand.
        e_root(cur)
        e_root(odd)
        cur = nxt
    assert len(ts) == len({repr(x) for x in ts})
    print("PASS: 14 even/odd translated numerals are pairwise distinct")
    print("PASS: every d(index i), s(index i), e(index i), e(d(index i)) root path has a two-lambda operand")
    print("PASS: d(tr n) = tr(succ n) and s(tr n) = tr(succ(succ n)) for i=0..6")


if __name__ == "__main__":
    main()
