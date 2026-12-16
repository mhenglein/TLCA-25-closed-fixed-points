"""Two gate readings and literal row returns. Python 3.12."""
from itertools import count
import json
from pathlib import Path
import runpy

source = Path(__file__).resolve().parents[1]
labels = runpy.run_path(str(source / "labelled-cut/trace.py"))
label, at, step, depth, plain, sources, probe = (
    labels[k] for k in ("label", "at", "step", "depth", "plain", "sources", "probe"))
app, lam, K, I, O, need, walk, redex = (
    probe[k] for k in ("app", "lam", "K", "I", "omega", "need", "walk", "redex"))
S = lam(3, app(2, 0, app(1, 0)))
U = lam(1, app(0, I, I, I))
Q = lam(1, app(0, I, 0))
J = lam(2, app(O, app(0, 1)))


# Bracket decoding paths adapted from program_gate.py at 17d16f1.
def closed(t):
    if isinstance(t, tuple):
        return all(map(closed, t))
    return isinstance(t, str)


def abstract(t):
    if closed(t):
        return app("k", t)
    if isinstance(t, tuple):
        return app("s", abstract(t[0]), abstract(t[1]))
    if t == 0:
        return app("s", "k", "k")
    return app("k", t-1 if isinstance(t, int) else t)


def compile_sk(t):
    if isinstance(t, int):
        return t
    if len(t) == 1:
        return abstract(compile_sk(t[0]))
    return tuple(map(compile_sk, t))


def encode(t, p):
    if t in ("s", "k"):
        return app(p, K if t == "k" else S)
    return tuple(encode(c, p) for c in t)


def leaves(t, path=()):
    if isinstance(t, str):
        yield path
    else:
        for i, c in enumerate(t):
            yield from leaves(c, path+(i,))


def release(t, p):
    if t == 0 or (isinstance(t, tuple) and not closed(t)):
        yield p+(0,)
        yield p
        if t == 0:
            yield p+(0, 0)
            yield p+(0,)
        else:
            for i, c in enumerate(t):
                yield from release(c, p+(0, i, 0))
                yield p+(0, i)
    else:
        yield p


def assemble(t, p=()):
    if isinstance(t, int):
        return
    if len(t) == 1:
        yield from release(compile_sk(t[0]), p)
    for i, c in enumerate(t):
        yield from assemble(c, p+(i,))


def weight(w, memo):
    if id(w) not in memo:
        memo[id(w)] = sum(1 if isinstance(a, int) else 1+weight(a[1], memo)
                          for a in w)
    return memo[id(w)]


def local(t, p):
    if not p:
        return step(t, ())
    i = p[0]
    w, v = t
    return w, v[:i]+(local(v[i], p[1:]),)+v[i+1:]


def weak(t):
    p, v = (), t[1]
    while isinstance(v[0][1], int) or len(v[0][1]) != 1:
        p, v = p+(0,), v[0][1]
    return local(t, p)


def check(key, masked, pad):
    # J is a small divergent-body control, not a universal printer.
    field = app(J, 1)
    row = lam(2, app(0, key, app(O, field) if masked else field))
    program = app(I, row) if pad else row
    tree = compile_sk(program)
    e = lam(2, app(encode(tree, 1), app(1, app(0, U, I), Q, 0)))
    gate = app(Q, e)
    need([p for p, v in walk(gate) if redex(v)] == [()], "old redex")
    t = label(gate, count())
    missing = {t[0][0], at(t, (0, 0))[0][0]}
    initial = sources(t)
    current = at(t, (0,))[0]
    for p in ((), (0,), ()):
        t = step(t, p)
    operator, child = t[1]
    need(plain(operator) == encode(tree, I), "program half")
    for j in range(5000):
        if plain(child) == gate:
            break
        child = weak(child)
    else:
        raise AssertionError("checking fuel")
    nxt = at(child, (0,))[0]
    need(set(depth(current)) | set(depth(nxt)) == initial-missing, "coverage")
    need(not (sources(child) & missing), "exterior leak")
    budget = max(weight(current, {}), weight(nxt, {}))
    need(len(initial) <= 2*budget+2, "size bound")

    for p in leaves(tree):
        operator = local(operator, p)
    for p in assemble(program):
        operator = local(operator, p)
    need(plain(operator) == program, "exact decoding")
    if pad:
        operator = step(operator, ())
    result = step((t[0], (operator, child)), ())
    want = app(J, gate)
    need(plain(result) == lam(1, app(0, key, app(O, want) if masked else want)),
         "row return")
    pos = (0, 1) + ((1,) if masked else ())
    result = step(result, pos)
    result = step(result, pos+(0, 0))
    value = at(result, pos+(0, 1, 1))
    need(plain(value) == gate, "payload")
    need(at(value, (0,))[0] == nxt, "changed binder")
    return dict(nodes=len(initial), reading=budget, check_steps=j)


if __name__ == "__main__":
    cases = {name: check(key, mask, pad)
             for name, key, mask, pad in (("plain", O, False, False),
                                          ("padded", O, False, True),
                                          ("masked", I, True, False))}
    print(json.dumps(dict(cases=cases, steps=step.__globals__["steps"]), sort_keys=True))
