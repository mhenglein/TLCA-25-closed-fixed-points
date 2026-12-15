"""Inverse visits for one common reduct and a tree of identical copies."""
from pathlib import Path
from itertools import product
from collections import Counter
import json
import runpy

root = Path(__file__).resolve().parents[2]
mw = runpy.run_path(str(root / "experiments/diagonal-choices/trace.py"))
mg = runpy.run_path(str(root / "experiments/pointed-decision/trace.py"))
app, lam, I, O, K, path, nodes, at, expand, need, redex = (mw[k] for k in
    ("app", "lam", "I", "O", "K", "path", "nodes", "at", "expand", "need", "redex"))
D, E, graph = (mg[k] for k in ("D", "E", "graph"))
zero = app((app((app(1, 1),), app(0, I)),), E)
normal = app((app(0, app(0, I)),), D)
left = [(), (), (0,), (1,)]
good = [(), ()]
dead = [(), (1,), (1, 0), (1,), ()]

def trees(k):
    if k == 1:
        yield None
    for n in range(1, k):
        yield from product(trees(n), trees(k - n))


def tree(t, leaves):
    if t is None:
        return next(leaves)
    return app(tree(t[0], leaves), tree(t[1], leaves))


def paths(t, top=()):
    yield top, t is None
    if t is not None:
        for i in range(2):
            yield from paths(t[i], top + (i,))


def reduce_head(t):
    for _ in range(300):
        p = ()
        while not redex(at(t, p)):
            need(len(at(t, p)) == 2, "premature binder")
            p += (0,)
        t = mw["one"](t, p)
        yield p
        if t == I:
            return
    raise AssertionError("head bound")


def bill(word, price):
    return sum(price.get(z, 0) for z in word)


def wins(b, ls, root_word, price):
    return bill(root_word, price) > 0 and all(
        bill(b[z], price) <= sum(bill(mapping[z], price) for mapping in ls) for z in b)


def field_test(t, k, keep):
    leaves = [app(k, k, *(k - j - 1 if i == j and keep else I for j in range(k)))
              for i in range(k)]
    m = lam(k + 1, tree(t, iter(leaves)))
    field = app(0, lam(1, app(2, app(0, *([I] * (k + 1))))))
    x = app(lam(2, app(0, 1, *([field] * k))), D, lam(1, app(0, m)))
    h = [(0,), (), (0,) * k, (0,) * k]
    intermediate = path(x, h)[0]
    fillers = [(0,) * (k - j - 1) + (1,) for j in range(k)]
    fsteps = list(reduce_head(intermediate[1]))
    b = h + [site + p for site in fillers for p in fsteps]
    u, inverse = path(x, b)
    need(u == app(m, m, *([I] * k)), "first endpoint")
    a = h + [(0,) * i for i in range(k, -1, -1)]
    sites = [site for site, is_leaf in paths(t) if is_leaf]
    if keep:
        a += [site + f + p for site, f in zip(sites, fillers) for p in fsteps]
    y, multi = path(x, a)
    need(y == tree(t, iter([u] * k)), "second endpoint")
    ls = [{z: multi[site + z] for z in inverse} for site in sites]
    ext = [r for site, leaf in paths(t) if not leaf for r in multi[site]]
    charge = {(1, 0, 1): 1}
    if keep:
        need(wins(inverse, ls, ext, charge), "outer binder charge")
    else:
        # Penalize the erased root of the filler in X.
        for f in fillers:
            charge[(0, 0, 0, 0) + f] = -2
        need(wins(inverse, ls, ext, charge), "signed charge")
    for j, f in enumerate(fillers):
        remaining = ls[:j] + ls[j+1:] if keep else ls
        spine = [(0,) * i for i in range(k + 2)]

        def uncovered(n):
            v = spine + [f] * n
            demand = ext + [q for mapping in remaining for q in expand(mapping, v)]
            return Counter(demand) - Counter(expand(inverse, v))

        need(not uncovered(len(remaining)), "failed domination")
        need(uncovered(len(remaining) - 1)[(0, 1, 0, 1)] == 1, "right lookup")
    if k == 2:
        need(graph(x, a, b) == (1, True, True), "graph is conclusive")
    return [k, len(a), len(b), len(fsteps)]


def segments(t):
    """At an entered binder the environment keeps a fresh level as an int."""
    out = {}

    def go(addr, level, closure):
        v, env, pos = closure
        pending, seen = [], []
        for _ in range(200):
            seen.append(pos)
            if isinstance(v, int):
                value = env[v]
                if isinstance(value, int):
                    out[addr] = ((value, len(pending)), seen)
                    for j, operand in enumerate(reversed(pending)):
                        go(addr + (j,), level, operand)
                    return
                v, env, pos = value
            elif len(v) == 2:
                pending.append((v[1], env, pos + (1,)))
                v, pos = v[0], pos + (0,)
            elif pending:
                v, env, pos = v[0], (pending.pop(),) + env, pos + (0,)
            else:
                out[addr] = ("lambda", seen)
                go(addr + (0,), level + 1, (v[0], (level,) + env, pos + (0,)))
                return
        raise AssertionError("segment bound")

    go((), 0, (t, (), ()))
    return out


def check_blocks(x, a, b, normal_form, holes):
    u, inverse = path(x, b)
    y, multi = path(x, a)

    def fill(v, p=()):
        if p in holes:
            need(v == u, "copy")
            return normal_form
        return v if isinstance(v, int) else tuple(fill(c, p + (i,)) for i, c in enumerate(v))

    pure = segments(normal_form)
    blocks = {q[0]: (addr, q) for addr, (_, q) in pure.items()}
    actual, direct, words = map(segments, (x, u, fill(y)))
    need(pure.keys() == actual.keys() == direct.keys() == words.keys(), "shape")
    calls = 0
    for addr, (display, sites) in words.items():
        need(display == direct[addr][0] == actual[addr][0] == pure[addr][0], "node")
        predicted = []
        i = 0
        while i < len(sites):
            site = sites[i]
            h = next((h for h in holes if site[:len(h)] == h), None)
            if h is None:
                predicted.append(site)
                i += 1
            else:
                entry, block = blocks[site[len(h):]]
                need(sites[i:i+len(block)] == [h + q for q in block], "partial block")
                predicted.extend(h + q for q in direct[entry][1])
                i += len(block)
                calls += 1
        need(expand(multi, predicted) == expand(inverse, direct[addr][1]) ==
             actual[addr][1], "three trace readings")
    return [len(pure), calls]


def tests():
    # Same stop and loop graph, opposite results.
    yes = left + [(0,), (1,)]
    no = good + [()]
    need(graph(normal, left, yes) == graph(zero, no, dead) == (1, True, True), "graph")
    _, back = path(zero, dead)
    _, ahead = path(zero, no)
    need(wins(back, [{p: ahead[(i,) + p] for p in back} for i in range(2)],
              ahead[()], {(1, 0): 1}), "unused copy")
    pairs = [check_blocks(normal, left, yes, I, [(0,), (1,)])]
    u = app(I, K)
    pairs.append(check_blocks(app(u, u, O), [], [(0, 0), (0,), ()],
                              K, [(0, 0), (0, 1)]))
    # A free head with one child, reached under a binder.
    u = lam(1, app(I, app(0, 0)))
    pairs.append(check_blocks(lam(1, app(u, 0)), [], [(0,)], D, [(0, 0)]))
    return {"segments_and_entries": pairs,
            "retained": [field_test(t, k, True) for k in range(2, 5) for t in trees(k)],
            "discarded": field_test(next(trees(2)), 2, False)}


if __name__ == "__main__":
    result = tests()
    need(result == json.loads((root / "results/double-trace/trace.json").read_text()),
         "recorded output changed")
    print("PASS", result)
