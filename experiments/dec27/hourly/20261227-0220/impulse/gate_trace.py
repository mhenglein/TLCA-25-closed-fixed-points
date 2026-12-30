"""Private bounded residual trace for the v2 B/M/D/I spine.

This does not materialize candidate-v2's huge K/list/controller. It checks
only the exact B, M, D, I syntax and the beta-expansion G_n used in report.md.
Parallel delta recursively develops existing redexes, then contracts an
original root redex; newly created redexes wait for the next round.
"""
from dataclasses import dataclass

@dataclass(frozen=True)
class V:
    n: str

@dataclass(frozen=True)
class L:
    v: str
    b: object

@dataclass(frozen=True)
class A:
    f: object
    x: object

def ap(*xs):
    t = xs[0]
    for x in xs[1:]:
        t = A(t, x)
    return t

def sub(t, var, val):
    if isinstance(t, V):
        return val if t.n == var else t
    if isinstance(t, L):
        return t if t.v == var else L(t.v, sub(t.b, var, val))
    return A(sub(t.f, var, val), sub(t.x, var, val))

def delta(t):
    if isinstance(t, V):
        return t
    if isinstance(t, L):
        return L(t.v, delta(t.b))
    if isinstance(t.f, L):
        return sub(delta(t.f.b), t.f.v, delta(t.x))
    return A(delta(t.f), delta(t.x))

def count(t, pred):
    here = int(pred(t))
    if isinstance(t, A):
        return here + count(t.f, pred) + count(t.x, pred)
    if isinstance(t, L):
        return here + count(t.b, pred)
    return here

I = L("q", V("q"))
delta0 = L("q", A(V("q"), V("q")))
M = L("i", L("l", L("d", V("d"))))
D = L("j", L("r", L("s", L("t", L("u", ap(
    V("j"), delta0, delta0, V("K"), V("V"), A(V("s"), V("s"))
))))))
B = L("x", ap(V("x"), M, V("x"), D, I, A(V("x"), V("x"))))
BM = A(B, M)
BB = A(B, B)

def gate(n, target):
    arg = I if n == 0 else gate(n - 1, I)
    return A(L("k", A(V("k"), target)), arg)

for name, term in (("P", A(B, B)), ("Y8", A(B, gate(8, B)))):
    print(name)
    t = term
    for i in range(13):
        print(i, count(t, lambda z: isinstance(z, A) and z == BM),
              count(t, lambda z: isinstance(z, A) and z == BB))
        t = delta(t)
