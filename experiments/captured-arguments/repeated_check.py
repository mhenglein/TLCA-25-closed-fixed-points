"""De Bruijn controls for simultaneous edits, old payloads and price. Python 3.12."""
from collections import Counter
from itertools import product
import json

from background_check import (I, OMEGA, ap, complete, head, islam, lam,
                              paths, reach, steps)
from common_check import acc, first_binder, num, pair
from late_check import encoded, guard
from sites_check import free, insert

K = lam("x y", "x")
REV = lam("x y", "y")
STOP = lam("x y", ap("x", REV))


def atom(i):
    body = "x"
    for _ in range(i):
        body = ap("r", body)
    return ap(OMEGA, lam("r x", body))


def items(data):
    if len(data) == 1:
        return data[0]
    return pair(data[0], items(data[1:]))


def action(m):
    return pair(num(2), I) if m == -1 else pair(num(1), num(m))


def leaf(m, data):
    return pair(num(3), pair(num(m), items(data)))


def kindex(k):
    return lam("h", ap("h", *([I]*(k+1))))


def succ(t):
    return lam("h", ap(t, "h", I))


def printer(payloads, t):
    # Closed finite normal substitutes for the two infinite printers.
    # Each I selects the next cell, STOP takes its local second field.
    # Nothing here reads a code from a supplied term.
    a = I
    for val in reversed(payloads):
        a = lam("u", ap("u", pair(a, encoded(val)), K))
    return ap(t, lam("x", a), STOP, I)


def decode(t, target, c):
    # Head steps expose a binder. Develop all the decoder guards internally.
    x, k = first_binder(t)
    assert complete(x) == target
    c["printer_steps"] += k
    c["decoded"] += 1
    return target


def gens(left, right):
    s, u = succ("t"), ap("g", "f", "g", succ("t"))
    l = ap("a", printer(left, "t"))
    r = ap("a", printer(right, "t"))
    f = lam("f g t y v", ap("f", "f", "g", "t", l,
                              ap("f", "f", "g", s, "y", u, "v")))
    g = lam("f g t", ap("f", "f", "g", s, r, u, ap("g", "f", "g", "t")))
    assert not steps(f) and not steps(g)
    return f, g


def route(c, f, g, left, right, payload, j, k=0):
    # Return the actual terminal term, starting with one stage and a terminal.
    def end(u):
        return ap(g, f, g, u)

    def node(u, data, tail):
        return ap(f, f, g, u, ap("a", data), tail)

    t = kindex(k)
    init = node(t, payload, end(t))
    if k == len(left):
        return init
    s = succ(t)
    assert complete(s) == kindex(k+1)
    if k == j:
        assert payload == left[k]
        out = printer(right, t)
        assert reach(end(t), ap(node(s, out, end(s)), end(t)), 3) == 3
        c["back"] += 1
        child = decode(out, right[k], c)
    else:
        out = printer(left, t)
        path = node(t, out, ap(node(s, payload, end(s)), end(t)))
        assert reach(init, path, 5) == 5
        c["front"] += 1
        decode(out, left[k], c)
        child = payload
    # In both cases only the two new s occurrences must be normalized.
    part = route(c, f, g, left, right, child, j, k+1)
    return node(t, left[k], ap(part, end(t)))


def tables():
    c = Counter()
    for n in (1, 2, 3):
        values = list(product(range(2), repeat=n))
        if n == 1:
            tests = product((-1, 0, 1), repeat=2)
        elif n == 2:
            tests = product((-1, 0), repeat=4)
        else:
            tests = [(-1, 1, 0, 1, 2, 1, -1, 2)]
        for m, assignment in enumerate(tests):
            left = [action(i) for i in assignment]
            bits = [[atom(2*k+b) for k, b in enumerate(v)] for v in values]
            right = [leaf(m, bit) for bit in bits]
            f, g = gens(left, right)
            vars_ = ["u"+str(i) for i in range(n)]
            pattern = lam("a", route(c, f, g, left, right, leaf(m, vars_), -1))
            assert all(len(paths(pattern, u)) == 1 for u in vars_)
            for j, x in enumerate(left):
                exact = lam("a", route(c, f, g, left, right, x, j))
                row = insert(pattern, dict(zip(vars_, bits[j])))
                assert row == exact and not free(exact)
                c["assignments"] += 1
            c["tables"] += 1
    return c


def repeats():
    c = Counter()
    # In the direct product lift, visible fields coincide, hidden ones do not.
    diag = lam("s v", ap("s", "v", "v"))
    operands = [K, REV]
    hits = []
    for a in operands:
        assert complete(ap(diag, a)) != a
        assert complete(complete(complete(ap(diag, a)))) == I
        hits.append(lam("k", ap(OMEGA, ap("k", a))))
    assert hits[0] != hits[1]
    for b in hits:
        assert steps(b) == (b,)
    c["distinct_hidden"] = len(set(hits))
    # A first binder with literal i, despite successively larger input codes.
    body = pair(num(0), ap(I, pair(num(1), "i")))
    for i in (0, 1, 2, 3, 7, 19, 34):
        arg = acc(i, lam("i w", body))
        slot, k = first_binder(ap(arg, OMEGA))
        assert slot == pair(num(0), ap(I, action(i)))
        assert complete(slot) == pair(num(0), action(i))
        c["first_binders"] += 1
        c["longest_decoder"] = max(c["longest_decoder"], k)
    return c


def split(t):
    arity = 0
    while islam(t):
        arity += 1
        t = t[0]
    args = []
    while isinstance(t, tuple) and not islam(t):
        t, a = t
        args.append(a)
    assert isinstance(t, int)
    return arity, list(reversed(args))


def width(t):
    _, args = split(t)
    return max([len(args)] + [width(v) for v in args])


def whole(t):
    # Generate the literal test suite from the normal program, including
    # paths through arguments that the program itself might discard.
    m = width(t)
    xs = ["a"+str(i) for i in range(m)]
    names = " ".join(xs)
    B = lam(names+" b", ap("b", *xs))

    def tests(q, prefix):
        r, args = split(q)
        stack = prefix + [B]*r + [I]*(m-len(args))
        yield ap("p", *stack, lam(names, I))
        for j, a in enumerate(args):
            yield from tests(a, stack+[lam(names, xs[j])])
    z = "p"
    for test in reversed(list(tests(t, []))):
        z = ap(test, z)
    v = lam("p", z)
    assert not free(v) and not steps(v)
    return v


def nodes(t):
    yield ()
    if isinstance(t, tuple):
        for j, u in enumerate(t):
            for q in nodes(u):
                yield (j,)+q


def head_sites(t, materialize=False):
    # Krivine machine. Closures carry paths into the original program.
    # Cutting one visited prefix with a zero blocks that run. A cut off
    # this path can still survive in the final data. Check that separately.
    env, path, stk, seen = (), (), [], set()
    for _ in range(100000):
        seen.add(path)
        assert t != "C"
        if isinstance(t, int):
            t, env, path = env[t]
        elif islam(t):
            if not stk:
                if materialize:
                    return reify(t, env)
                return seen
            env = (stk.pop(),)+env
            t, path = t[0], path+(0,)
        else:
            stk.append((t[1], env, path+(1,)))
            t, path = t[0], path+(0,)
    raise AssertionError("head bound exhausted")


def reify(t, env, depth=0):
    if isinstance(t, int):
        if t < depth:
            return t
        v, e, _ = env[t-depth]
        return reify(v, e)
    if isinstance(t, str):
        return t
    return tuple(reify(v, env, depth+islam(t)) for v in t)


def cuts(t, unseen, path=()):
    # Replace all sites not demanded at once. Filling C with a closed
    # zero cannot enable an extra head contraction.
    if path in unseen:
        return "C"
    if not isinstance(t, tuple):
        return t
    return tuple(cuts(u, unseen, path+(i,)) for i, u in enumerate(t))


def inspection():
    c = Counter()
    for label in (I, atom(2), pair(atom(0), atom(1))):
        # P passes its first argument (I) to the guarded body.
        d = lam("g b tag", guard(pair(num(0), label), "g"))
        p = lam("n", ap("n", I, d, I, "n"))
        u = whole(p)
        call = lam("n", ap("n", I, u, p, "n"))
        assert not steps(call)
        for k in (0, 1, 4):
            t = kindex(k)
            raw = ap(t, I, call, t, pair(t, K))
            # Check all permitted pending stops, not later machine states.
            for _ in range(k+4):
                seen = head_sites(raw)
                unused = set(nodes(raw)) - seen
                cut = cuts(raw, unused)
                r = head_sites(cut, materialize=True)
                assert complete(r) == pair(num(0), label)
                c["guards"] += 1
                c["demanded"] += len(seen)
                c["unchecked_syntax"] += len(unused)
                if raw == ap(call, t, pair(t, K)):
                    base = (0, 0, 0, 0, 1)
                    # In ((C N) tag), C=λn.((((n I) U) P) n).
                    assert all(base+path in seen for path in nodes(p))
                    c["full_visits"] += 1
                raw = head(raw)
            # Without U, a change in the passive payload can survive.
            alt = lam("n", ap("n", I, p, "n"))
            r, _ = first_binder(ap(alt, t, pair(t, K)))
            assert complete(r) == pair(num(0), label)
            vs = head_sites(ap(alt, t, pair(t, K)))
            removed = cuts(ap(alt, t, pair(t, K)), set(nodes(ap(alt, t, pair(t, K))))-vs)
            v, _ = first_binder(removed)
            assert complete(v) != pair(num(0), label)
            c["unguarded_failures"] += 1
    return c


if __name__ == "__main__":
    print(json.dumps(dict(edits=tables(), operands=repeats(), masks=inspection()),
                     sort_keys=True, indent=2))
