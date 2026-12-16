"""§94. Check an opening that reads a whole SK program as data.

Python 3.10+. Real beta, small programs in place of the universal
printers. Check program construction, exact argument, traces, coverage,
and the difference between the real and the checking computation.
"""
from collections import Counter
from itertools import count

from binder_history import fire, stats as steps
from box_words import number, plain, words
from check import ap, counts, i, lam, normal, parse, sub
from clean_call import initial, check, view
from late_width import probe
from origin_cycles import at

sigma = parse("λx y z.x z (y z)")
kappa = parse("λx y.x")
u = parse("λc.c (λt.t) (λt.t) (λt.t)")
q = parse("λe.e (λt.t) e")
stats = Counter()


def abstract(t):
    if isinstance(t, tuple):
        f, v = t
        return ap("s", abstract(f), abstract(v))
    if t == 0:
        return ap("s", "k", "k")
    return ap("k", t-1 if isinstance(t, int) else t)


def compile_sk(t):
    if isinstance(t, int):
        return t
    if lam(t):
        return abstract(compile_sk(t[0]))
    return tuple(map(compile_sk, t))


def enc(t, p=1):
    if t in ("s", "k"):
        return ap(p, sigma if t == "s" else kappa)
    return ap(*(enc(v, p) for v in t))


def build(tree, change=None):
    # Put the checking application in the argument of the real one.
    code = enc(tree)
    a = ap(0, u, i)
    child = ap(a if change == "skip" else ap(1, a), q, 0)
    e = ((ap(code, child),),)
    assert normal(e)
    return ap(q, e)


def enter(t):
    for p in ((), (0,), ()):
        t = fire(t, p, [])
    return t


def advance(t, expected):
    # Normalize the checking function to the point where it
    # supplies q to the original last operand. Do not touch q e.
    fuel = 2000
    while plain(t) != expected:
        if not fuel or isinstance(t[1], int) or lam(t[1]):
            return None
        p, f = (), t[1][0]
        while not lam(f[1]):
            if isinstance(f[1], int):
                return None
            p += (0,)
            f = f[1][0]
        t = fire(t, p, [])
        fuel -= 1
    return t


def names(w, memo):
    # The histories are trees with extensive sharing. Memoization
    # retains the keys to keep all object identities live.
    if id(w) not in memo:
        out = set()
        for t in w:
            if isinstance(t, int):
                out.add(t)
            else:
                out.update(names(t[1], memo))
        memo[id(w)] = w, out
    return memo[id(w)][1]


def unflag(tree, path=()):
    if isinstance(tree, str):
        yield path
    else:
        for j, a in enumerate(tree):
            yield from unflag(a, path+(j,))


def release(t, p):
    # [x]t ->* lambda x.t. In an application release each child
    # abstraction at its operand and consume the new variable.
    if t == 0 or isinstance(t, tuple):
        yield p+(0,)
        yield p
        if t == 0:
            yield p+(0, 0)
            yield p+(0,)
        else:
            for j, child in enumerate(t):
                yield from release(child, p+(0, j, 0))
                yield p+(0, j)
    else:
        yield p


def assemble(term, path=()):
    if isinstance(term, int):
        return
    if lam(term):
        yield from release(compile_sk(term[0]), path)
    for j, child in enumerate(term):
        yield from assemble(child, path+(j,))


def decode(v, term, tree):
    for p in unflag(tree):
        v = fire(v, p, [])
    for p in assemble(term):
        v = fire(v, p, [])
    assert plain(v) == term
    return v


def exercise(tree, program=None):
    expected = build(tree)
    v = number(expected, count())
    after = enter(v)
    a = advance(at(after, (1,)), expected)
    assert a and plain(a) == expected
    sites = view(v)[0]
    seen = names(at(a, (0,))[0], {}) | {sites[(0,)][0]}
    missed = {p for p, w in sites.items() if w[0] not in seen}
    assert missed == {(), (0, 0)}
    assert at(a, (0,))[0][-1] == at(v, (1, 0, 0, 1, 0, 1))[0][-1]
    stats["full program tests"] += 1
    stats["observed sites"] += len(seen)
    check(v, initial(v), set(sites)-missed)

    if program is not None:
        fn = decode(at(after, (0,)), program, tree)
        assert plain(fn) == program
        stats["exact decodings"] += 1
        # If the program returns a pair with two copies of x, open
        # the two copies. The new prefixes affect only the roots.
        if program == parse("λx s.s x x"):
            before = fire((after[0], (fn, at(after, (1,)))), (), [])
            for p in ((0, 0, 1), (0, 1)):
                child = advance(at(before, p), expected)
                assert child and at(child, (0,))[0] == at(a, (0,))[0]
                stats["same binder after copying"] += 1
        if program == parse("λx.x x"):
            assert plain(a) == expected
            assert sub(program[0], expected) == ap(expected, expected)

    # Removing the p transmission leaves recursion working, but loses
    # the first identity in q from the next reading.
    altered = build(tree, "skip")
    w = number(altered, count())
    b = advance(at(enter(w), (1,)), altered)
    assert b and plain(b) == altered
    lost = names(at(b, (0,))[0], {})
    assert not (lost & {n[0] for n in words(at(w, (0, 0, 0, 1)))})
    stats["missing identity"] += 1


if __name__ == "__main__":
    for level in (1, 2):
        probe(level)
    for term in ("λx.x", "λx.x x", "λx y.x", "λx y.y",
                 "λx s.s x x", "λx s.s (λa.a x) (λa.a x)",
                 "λx.(λz.z x) ((λt.t t) (λt.t t))"):
        prog = parse(term)
        exercise(compile_sk(prog), prog)
    for code in ("s", "k", ("s", "k"), ("k", ("s", "k"))):
        exercise(code)
    assert counts["standard and diagonal probes"] == 12
    print("PASS", stats, steps, "and 12 probes")
