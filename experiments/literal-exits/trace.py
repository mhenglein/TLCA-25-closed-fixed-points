"""Literal exits, including assembly of Ω and control of right depth."""
from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path
import json
import runpy

lib = runpy.run_path(str(Path(__file__).resolve().parents[1] /
                         "regular-separation/probe.py"))
app, lam, one, need, redex, walk, I, K, omega = (
    lib[k] for k in ("app", "lam", "one", "need", "redex", "walk", "I", "K",
                     "omega"))
counts = Counter()
delta = lam(1, app(0, 0))
need(app(delta, delta) == omega, "literal omega")
h, b, base = (app(omega, x) for x in (I, K, lam(2, 0)))
stutter = app(delta, app(lam(1, delta), I))


def chain(n, t=b, op=h):
    for _ in range(n):
        t = app(op, t)
    return t


def fire(t, p=()):
    counts["beta"] += 1
    return one(t, p)


def positive(t, path):
    counts["positive"] += 1

    def change(u, p):
        if not p:
            need(u == app(h, b), "not positive")
            return b
        i, *q = p
        return u[:i] + (change(u[i], q),) + u[i+1:]
    return change(t, path)


def erase(t, n):
    for _ in range(n):
        (p,) = [p for p, u in walk(t) if u == app(h, b)]
        t = positive(t, p)
    return t


def develop(t):
    if isinstance(t, int) or t == omega:
        return t
    u = tuple(develop(v) for v in t)
    return fire(u) if redex(t) else u


@cache
def classify(t):
    # Bounded positive tests on the operators encountered in these samples.
    for _ in range(16):
        if t == omega or t == h:
            return t
        if len(t) == 1:
            return None
        t = develop(t)
    raise AssertionError("uncertified application")


@cache
def inline(t, env, depth=0):
    if isinstance(t, int):
        return t if t < depth else env[t-depth]
    return tuple(inline(u, env, depth+(len(t) == 1)) for u in t)


@cache
def closed(saved):
    t, env, *_ = saved
    return inline(t, tuple(closed(x) for x in env))


@cache
def ray(t):
    env, stack, p, spans, n = (), (), (), (), 0
    for _ in range(2000):
        if isinstance(t, int):
            saved = env[t]
            counts["lookup"] += 1
            t, env, p, spans, start = saved
            spans += ((start, n),)
        elif len(t) == 1:
            need(stack, "binder")
            env, stack = (stack[0],)+env, stack[1:]
            t, p = t[0], p+(0,)
        else:
            mark = None
            if not stack:
                vals = tuple(closed(x) for x in env)
                mark = classify(inline(t[0], vals))
            if mark == omega:
                need(sum(b-a for a, b in spans) == n, "sum")
                need(len(spans) == sum(p), "lexical path")
                return n, p, spans
            if mark == h:
                t, p = t[1], p+(1,)
                spans += ((n, n+1),)
                n += 1
            else:
                stack = ((t[1], env, p+(1,), spans, n),) + stack
                t, p = t[0], p+(0,)
    raise AssertionError("ray fuel")


def checkgraph(t, k):
    todo, done, family = {t}, set(), set()
    for _ in range(4):
        nxt = set()
        for v in todo:
            n, pos, spans = ray(v)
            need(n == k, "length")
            family.update(spans)
            # Independently reach the literal target by full developments.
            z = v
            for _ in range(18):
                if z == chain(k):
                    break
                z = develop(z)
            need(z == chain(k), "literal target")
            if dict(walk(v))[pos] != b:
                counts["assembled"] += 1
            for p, u in walk(v):
                if redex(u) and u != omega:
                    nxt.add(fire(v, p))
        done.update(todo)
        todo = nxt-done
    for (a, c), (d, e) in combinations(family, 2):
        need(not (a < d < c < e or d < a < e < c), "crossing")
        counts["interval pairs"] += 1
    counts["graphs"] += 1
    counts["vertices"] += len(done)


def sharp():
    for d, r, a in product(range(1, 6), range(10), range(4)):
        k = r+(d-1)*max(0, r-d)+a
        step = lam(1, chain(d, 0))
        t = chain(k) if r <= d else chain(r-d+1, chain(a), step)
        u, w = erase(t, a), erase(chain(d, t), a)
        if r > d:
            u = fire(u)
            w = fire(w, (1,)*r)
        w = erase(w, d)
        need(u == w, "join")
        n, p, spans = ray(u)
        need(len(spans) == r and dict(walk(u))[p] == b, "terminal")
        need(max(sum(q) for q, v in walk(u) if v == b) == r, "right depth")
        need(n+a == k == ray(t)[0], "sharpness")
        counts["sharp joins"] += 1


def copies():
    for d, a in product(range(1, 5), range(1, 4)):
        step = lam(1, chain(d, app(K, 0, 0)))
        t = chain(2, chain(a), step)

        def drop(u, n):
            return fire(fire(u, (1,)*n+(0,)), (1,)*n)

        # One arm removes a and the other a+d before the duplication.
        u = drop(fire(erase(t, a)), d)
        u = fire(u, (1,)*d)
        w = fire(chain(d, t), (1,)*(d+1))
        w = drop(w, 2*d+1)
        w = fire(erase(w, a+d), (1,)*d)
        need(u == w == chain(2*d, app(K, b, b)), "copied annotations")
        n, p, spans = ray(u)
        need(n == 2*d and dict(walk(u))[p] == b, "copied exit")
        need(ray(t)[0] == n+a, "restoration")
        counts["copied joins"] += 1


def samples():
    need(fire(fire(stutter), (0,)) == stutter, "head stutter")
    need(fire(stutter, (1,)) == omega, "alternate contraction")
    # Make both h and b from the same parameter before following copies.
    twice = lam(2, app(1, app(1, 0)))
    for n, z in product(range(1, 5), (omega, stutter)):
        op = app(0, I)
        checkgraph(app(lam(1, chain(n, app(0, K), op)), z), n)
        e = lam(1, chain(n, 0, app(z, I)))
        checkgraph(app(twice, app(twice, e), app(z, K)), 4*n)
        checkgraph(app(lam(1, app(K, chain(n, 0), app(0, I))), app(z, K)), n)


if __name__ == "__main__":
    sharp()
    copies()
    samples()
    print(json.dumps(counts, sort_keys=True, indent=2))
