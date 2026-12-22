"""Small independent checks. Python 3.12.5, standard library only.
Represent bound variables by integer indices, free letters by strings.
A unary tuple is a binder and a binary tuple is an application.
The finite E examples test decoding. They do not run a fixed-index compiler.
"""

from functools import reduce
from itertools import product
import resource
import signal

resource.setrlimit(resource.RLIMIT_CPU, (18, 19))
signal.alarm(25)


def app(h, *args):
    return reduce(lambda f, x: (f, x), args, h)


def walk(t, leaf, d=0):
    if type(t) is not tuple:
        return leaf(t, d)
    return tuple(walk(a, leaf, d + (len(t) == 1)) for a in t)


def lam(names, t):
    for x in reversed(names.split()):
        t = (walk(t, lambda y, d: d if x == y else y),)
    return t


def shift(t, k):
    return walk(t, lambda x, d: x + k if type(x) is int and x >= d else x)


def beta(b, v):
    def act(y, d):
        if type(y) is not int or y < d:
            return y
        return shift(v, d) if y == d else y - 1

    return walk(b, act)


def subst(t, env):
    return walk(t, lambda y, d: shift(env[y], d) if y in env else y)


def ab(t):
    return type(t) is tuple and len(t) == 1


def ap(t):
    return type(t) is tuple and len(t) == 2


def normal(t):
    if ap(t):
        return not ab(t[0]) and normal(t[0]) and normal(t[1])
    return not ab(t) or normal(t[0])


def free(t):
    if type(t) is str:
        return {t}
    if type(t) is tuple:
        return set().union(*(free(a) for a in t))
    return set()


def wh(t):
    global ticks
    args = []
    while True:
        if ap(t):
            args.append(t[1])
            t = t[0]
        elif args and ab(t):
            ticks += 1
            assert ticks < 50000
            t = beta(t[0], args.pop())
        else:
            return app(t, *reversed(args))


def nf(t):
    t = wh(t)
    return tuple(nf(v) for v in t) if type(t) is tuple else t


I = lam("x", "x")
K = lam("x y", "x")
J = lam("x y", app("x", "y"))
C = lam("u v w", app("u", "w", app("v", "w")))


def numeral(j):
    return lam("f z", reduce(lambda m, _: ("f", m), range(j), "z"))


succ = lam("n f z", app("f", app("n", "f", "z")))
r0 = lam("r n v", app("v", K, K, I, app("r", "r", app(succ, "n")), "n"))
start = lam("u", app(r0, r0, numeral(0)))


def idx(cuts):
    parts = [1]
    for fresh in cuts:
        if fresh:
            parts.append(1)
        else:
            parts[-1] += 1
    t = None
    for d in parts:
        t = lam("h", app("h" if t is None else (t, "h"), *([I] * d)))
    return t


spines = 0
for j in range(8):
    terms = {idx(cs) for cs in product((False, True), repeat=j)}
    assert len(terms) == 2**j
    for t in terms:
        ticks = 0
        assert wh((t, I)) == I and wh(app(t, I, "theta")) == "theta"
        assert nf(t) == idx([False] * j)
        assert nf(app(t, start, K)) == numeral(j)
        spines += 1
print(
    f"PASS index j=0..7, {spines} distinct block spellings incl. partial normalization"
)


def guard(t, h):
    if ab(t):
        return (guard(t[0], h),)
    if ap(t):
        return app(h, guard(t[0], h), guard(t[1], h))
    return t


def code(t):
    if ab(t):
        return ("L", (code(t[0]),))
    if ap(t):
        return app("A", code(t[0]), code(t[1]))
    return t


def erase(t):
    if ab(t):
        return (erase(t[0]),)
    if ap(t):
        assert ap(t[0]) and t[0][0] == I
        return app(erase(t[0][1]), erase(t[1]))
    return t


def prog(y):
    e = lam("z A L p q", code(y))
    es = lam("h", guard(e, "h"))
    ai = lam("f g k", app("i", ("f", "k"), ("g", "k")))
    li = lam("g k x", app("g", lam("d", "x"), "k"))
    T = lam(
        "p q t i", app("t", I, es, I, "t", ai, li, lam("d", "p"), lam("d", "q"), "i")
    )
    assert normal(e) and normal(T) and not free(T)
    return T


def answer(y):
    return lam("i", guard(y, "i"))


def M(t, T, p, q):
    return app(t, I, T, p, q, t)


W = lam("u", app("u", "u"))
omega = (W, W)
xs = [
    I,
    omega,
    lam("x y", app("y", "x", "y")),
    lam("x", app(lam("z", "x"), omega)),
    lam("i p q A L", app("p", "q", "A", "i", "L", lam("i", "i"))),
]
tests = 0
for y in xs:
    T = prog(y)
    for t in [idx([]), idx([True, False, True]), idx([False, False, False])]:
        for p, q in [("p", "q"), (W, J), (omega, omega)]:
            ticks = 0
            out = nf(M(t, T, p, q))
            assert out == answer(y) and normal(out)
            assert erase(beta(out[0], I)) == y
            tests += 1
print(
    f"PASS closed-Y code, {tests} exact outputs, incl. divergence in ignored args and literal x"
)

ticks = 0
t0 = idx([])
open_out = nf(M(t0, prog("p"), W, J))
closed_out = nf(M(t0, prog(W), W, J))
assert open_out == lam("i", W) and closed_out == answer(W)
assert normal(open_out) and normal(closed_out) and open_out != closed_out
print("PASS negative control Y=p and p:=λx.x x, normal outputs differ as expected")
k1 = app(lam("u", "z1"), "z2")
a = app("A", k1, "z2")
assert (
    nf(a) == code(app("z1", "z2"))
    and free(k1) == {"z1", "z2"}
    and free(nf(k1)) == {"z1"}
)
print("PASS erased-letter counterexample in first child")

# Shape-only test using closed normal T values. No claim these are the
# effective index fixed point of the complete schedule.
D = lam("r q", app("q", J, I, I, I, app("q", J, C, K, I, "r", app("r", "r", "q"))))


def G(t):
    return app("q", "p", "q", "a", t)


def H(t, x, v):
    return app("p", "p", "q", "a", t, ("a", x), v)


def B(x):
    return lam("a", app("a", D, H(t0, x, G(t0))))


def pad(n, x):
    return reduce(lambda y, _: B(y), range(n), x)


def raw(T):
    return pad(10, app(M("t", T, "p", "q"), I))


s = lam("h", app("t", "h", I))
f = lam("p q a t w v", H("t", raw(prog(I)), app("p", "p", "q", "a", s, "w", G(s), "v")))
g = lam("p q a t", app(H(s, raw(prog(J)), G(s)), G("t")))
assert normal(f) and normal(g) and not (free(f) | free(g))
fg = {"p": f, "q": g}
A = lam("l v", subst(B(app("l", "l", "v")), fg))
S = app(A, A, I)
Y = pad(10, S)
left = subst(answer(Y), fg)
right = answer(subst(Y, fg))
assert normal(left) and normal(right) and left != right
assert not (free(left) | free(right)) and erase(beta(right[0], I)) == subst(Y, fg)
print(
    "PASS guard mismatch for literal ten-layer generator templates with sample normal T bodies"
)
