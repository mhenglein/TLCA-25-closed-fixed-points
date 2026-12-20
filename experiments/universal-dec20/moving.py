"""Independent finite checks of the moving-pair tests in §§27–28.

All shifts use zero-based indices. Free names in the direct replay and
head machine are negative. An exhausted search is UNKNOWN.
"""
from collections import Counter
from itertools import combinations_with_replacement, product

from charges import project, replay, wrap
from cuts import I, O, app, lam, named_step
from replay import at, controls, nodes, step

stats = Counter()


def along_head(t, limit=80):
    """Materialize head steps below all exposed binders. Detect literal loops."""
    seen = set()
    for _ in range(limit):
        if t in seen:
            return None
        seen.add(t)
        p = ()
        node = t
        while isinstance(node, tuple) and len(node) == 1:
            p += (0,)
            node = node[0]
        while isinstance(node, tuple) and len(node) == 2:
            p += (0,)
            node = node[0]
        if isinstance(node, int):
            return node
        t = step(t, p[:-1])
    raise AssertionError("head search UNKNOWN")


def visited(t, path, stack, limit=110):
    """Unshared visits to original sites with bound heads treated as rigid."""
    env, out = (), set()
    for _ in range(limit):
        out.add(path)
        if isinstance(t, int):
            if t < 0 or env[t] is None:
                return out
            t, path, env = env[t]
        elif len(t) == 2:
            stack.append((t[1], path+(1,), env))
            path += (0,)
            t = t[0]
        else:
            env = ((stack.pop() if stack else None),) + env
            path += (0,)
            t = t[0]
    stats["truncated_traces_UNKNOWN"] += 1
    return out


def examples():
    yield from controls()
    yield "strict", ((0, I),), I, [], [(), ()]
    yield "eta", lam(2, (1, 0)), I, [], [(), (0,)]
    yield "square", lam(2, (1, (1, 0))), I, [], [(), (0,), (0,)]
    half = ((O, (0, 0)),)
    yield "loop", ((O, 0),), (half, half), [()], [()]


def joint():
    for name, f, x, left, right in examples():
        # Use the entire right-hand term as input to the transport. Ignore
        # the root application, and share the two copies of x.
        sx, a = project(x, None, left, False)
        sf, b = project((f, x), None, right, False)
        assert a.keys() == b.keys()

        def from_x(v):
            return Counter({(1,)+p: n for p, n in v.items()})

        rows = list(map(from_x, sx)) + sf
        for p in a:
            r = from_x(a[p])
            r.subtract(b[p])
            rows.append(r)
        sites = list(nodes((f, x)))[1:]
        fv = visited(f, (0,), [(-2, None, ())])
        xv = visited(x, (1,), [])
        valid = hit = mixed = 0
        for k in range(1, 4):
            for vec in combinations_with_replacement(sites, k):
                predicted = all(sum(r[p] for p in vec) == 0 for r in rows)
                g, y = wrap((f, x), Counter(vec))
                a1, b1 = replay(y, left), replay((g, y), right)
                assert predicted == (a1 is not None and a1 == b1), (name, vec)
                stats["placements"] += 1
                if predicted:
                    valid += 1
                    # These comparisons are just on the tested finite runs.
                    assert (along_head((g, -2)) == -1) == bool(fv.intersection(vec))
                    assert (along_head(y) == -1) == bool(xv.intersection(vec))
                    if (fv | xv).intersection(vec):
                        hit += 1
                    if len({p[0] for p in vec}) == 2:
                        mixed += 1
        if name == "strict":
            assert not hit
        if name == "eta":
            assert hit
        if name == "loop":
            vec = ((0, 0), (1,), (1, 0, 0, 1), (1, 1, 0, 1))
            g, y = wrap((f, x), Counter(vec))
            a1 = replay(y, left)
            assert a1 is not None and a1 == replay((g, y), right)
            assert all(sum(r[p] for p in vec) == 0 for r in rows)
            assert along_head(y) == along_head((g, -2)) == -1
            stats["four_sites"] += 1
        stats.update(valid=valid, hits=hit, mixed=mixed)
        print(f"{name:15s} valid {valid:4d}  head {hit:4d}  mixed {mixed:4d}")


def probes():
    """Test the two probes against finite head forms, including local heads."""
    for h, j, m, who, arg in product(range(7), range(8), range(8),
                                      ("z", "y", "other", "local"), (I, O)):
        if who == "local" and not j:
            continue
        outcomes = []
        for z in (O, I):
            value = {"z": z, "y": lam(h, z), "other": O, "local": 0}[who]
            source = lam(j, app(value, *((arg,)*m)))
            if who == "y":
                for i in range(min(m, h)):
                    path = (0,)*(j+m-i-1)
                    target = step(source, path)
                    assert target == named_step(source, path)
                    stats["named_steps"] += 1
                    source = target
            # With Ω every remaining application is stuck on the rigid loop.
            # For the positive I test only inspect candidates passing at Ω.
            outcomes.append(source == lam(h, z))
        predicted = ((who == "z" and j == h and not m)
                     or (who == "y" and j == m and j <= h))
        assert all(outcomes) == predicted
        stats["forms"] += 1
        stats["accepted"] += predicted
        stats["omega_only"] += outcomes[0] and not outcomes[1]
    assert stats["omega_only"]


def missing():
    """Enumerate functions on three states with two labelled solutions."""
    words = [list(product(range(2), repeat=d)) for d in range(8)]
    for a, b, c, d in product(range(3), repeat=4):
        g = ((0, a, b), (c, 1, d))

        def run(w, v):
            for t in reversed(w):
                v = g[t][v]
            return v

        stats["systems"] += 1
        for n in range(5):
            for j in range(n+1):
                if j == n:
                    ok = all(run(w, 0) == run(w, 1) for w in words[n])
                else:
                    ok = all(run(w[:j]+(0,)+w[j:], v) == run(w[:j]+(1,)+w[j:], v)
                             for w in words[n-1] for v in range(2))
                stats["slot_tests"] += 1
                if not ok:
                    continue
                stats["terminal" if j == n else "operator"] += 1
                for length in range(j, 8):
                    for w in words[length]:
                        for v in range(2):
                            assert run(w, v) == run(w[:j], v)
                            stats["prefixes"] += 1
    # Without the fixedness law every operator slot can be irrelevant
    # while even a single step changes the state.
    flip = ((1, 0), (1, 0))
    assert flip[0] == flip[1] and flip[0][0] != 0


if __name__ == "__main__":
    joint()
    probes()
    missing()
    print(dict(stats))
