"""Bounded controls for §§180–185. Failure to find a path is UNKNOWN.

The tag, Church cells, projections and state calls are lambda terms. A simple
tester reads its input. It does not implement the enumerator in (520).
The links and partition chains below are separate finite graph checks.
"""
from collections import Counter
from itertools import combinations, product

from cuts import D, I, app, lam
from omega_row import K, LIT, R, tag
from one_state import early, orbit, cells
from recurrent import pack, pi
from self_row import GET, send, ski
from state_calls import Calls, leaf
from switches import labels

tests = Counter()


def shared(t):
    # A closure holds its weak head value. Evaluate only to a binder or
    # a free spine. Pending applications and cache updates share one stack.
    fuel = 2_000_000

    def force(c):
        nonlocal fuel
        todo = []
        while True:
            fuel -= 1
            if fuel < 0:
                raise RuntimeError("UNKNOWN: shared head limit")
            raw, env, value = c
            if value is None:
                if isinstance(raw, int):
                    if raw >= 0:
                        todo.append((c, None))
                        c = env[raw]
                        continue
                    value = raw, ()
                elif len(raw) == 1:
                    value = raw[0], env, None
                else:
                    todo.append((c, [raw[1], env, None]))
                    c = [raw[0], env, None]
                    continue
                c[2] = value
            while todo:
                c, arg = todo.pop()
                if arg is not None:
                    if len(value) == 3:
                        body, old, _ = value
                        todo.append((c, None))
                        c = [body, (arg,)+old, None]
                        break
                    h, args = value
                    value = h, args+(arg,)
                c[2] = value
            else:
                return value

    def norm(c, level):
        v = force(c)
        if len(v) == 3:
            body, env, _ = v
            var = [-level-1, (), None]
            return (norm([body, (var,)+env, None], level+1),)
        h, args = v
        assert h < 0 and level+h >= 0  # these tests are closed
        return app(level+h, *(norm(a, level) for a in args))

    return norm([t, (), None], 0)


def words():
    # kappa = I. v = (address,x). The tester on v,w returns x.
    q = lam(2, (1, R))
    y = (0, R)
    t = lam(1, pack((0, K), cells([I, app(q, (0, K), y)], y)))
    p = tag(ski(t))
    w = orbit([LIT])
    star = orbit([I])
    assert early(star, 1, 0) == 0
    # Four literal calls. Cross-check two with the unshared interpreter
    # and compare all four with direct application of the pair program.
    for v in (I, K, R, D):
        for i in (0, 1):
            a = pack(pi(2, i), v)
            for width in (1, 2):
                start = star if width == 1 else orbit([I, v])
                if width == 2:
                    assert early(start, 2, 0) == 0 and early(start, 1, 3) is None
                s = send(p, pack(w, pack(a, start)))
                trace = []
                direct = pack(a, start)
                for n in range(5):
                    b = app(s, GET, R)

                    def read(term, other):
                        result = shared(term)
                        assert Calls().reify(leaf(other)) == result
                        if n <= 2:
                            assert Calls().reify(leaf(term)) == result
                            tests["unshared"] += 1
                        return result

                    assert read((b, K), (direct, K)) == a
                    tests["readout"] += 1
                    # Compare letter projections without forcing the outer Ω I.
                    z, alt = (b, R), (direct, R)
                    letters = []
                    for j in range(10):
                        letter = read((z, K), (alt, K))
                        predicted = v if j % 2 and (j < 2*n or width == 2) else I
                        assert letter == predicted
                        letters.append(letter)
                        z, alt = (z, R), (alt, R)
                        tests["letters"] += 1
                    trace.append(letters)
                    if n < 4:
                        s = app(s, s, LIT)
                        direct = (t, direct)
                        tests["literal_calls"] += 1
                for r, u in combinations(trace, 2):
                    assert (r == u) == (width == 2 or v == I)
                    tests["observations"] += 1
                if width == 2:
                    tests["other_width"] += 1


def same(a, b, pairs):
    return all(a[x] == a[y] for x, y in pairs if b[x] == b[y])


def rank():
    # For every proper refinement among the partitions on these sets,
    # check the maximum possible length retaining a difference.
    for k in range(2, 7):
        ps = sorted(labels(k), key=max)
        pairs = list(combinations(range(k), 2))
        length = {}
        for later in ps:
            if max(later) == k-1:
                continue
            depth = 0
            for earlier in length:
                if not same(earlier, later, pairs):
                    continue
                assert max(earlier) < max(later)
                assert any(earlier[x] == earlier[y] and later[x] != later[y]
                           for x, y in pairs)
                depth = max(depth, length[earlier]+1)
                tests["refinements"] += 1
            length[later] = depth
            assert k >= depth+2
            tests["partitions"] += 1
        assert max(length.values()) == k-2
        # Dropping strictness lets a nontrivial final block persist.
        assert any(p in length and same(p, p, pairs) for p in ps)
        tests["extremal"] += 1


def connected(edges, x, y):
    todo, seen = [x], {x}
    while todo:
        t = todo.pop()
        for a, b in edges:
            if t == b:
                a, b = b, a
            if t == a and b not in seen:
                todo.append(b)
                seen.add(b)
    return y in seen


def links():
    # Ground records for single-edge hypotheses and all β partitions.
    # Record tags in the actual list have their own distinct numerals.
    for k in range(2, 5):
        pairs = list(combinations(range(k), 2))
        for beta in labels(k):
            edges = []
            merges = {}
            n = 0
            for x, y in pairs:
                passed = beta[x] == beta[y]
                for i, j in product(range(k), repeat=2):
                    if beta[i] != beta[j] and {beta[i], beta[j]} != {beta[x], beta[y]}:
                        continue
                    a = n, 0
                    b = n, 0 if passed else 1
                    edges.extend([(beta[i], a), (beta[j], b)])
                    merges.setdefault((x, y), []).append((a, b))
                    n += 1
                    tests["records"] += 1
            for x, y in pairs:
                assert connected(edges, beta[x], beta[y]) == (beta[x] == beta[y])
                assert connected(edges+merges[x, y], beta[x], beta[y])
                tests["bridges"] += 1
    # Without distinct record tags even two trivial excursions can collide.
    repeated = [(0, (0, 0)), (1, (0, 0))]
    assert connected(repeated, 0, 1)
    # Intersecting just the pin equations before taking their consequences
    # misses the equality seen after either of the two substitutions.
    table = [(0, 2), (1, 3)]
    assert not connected(table, 0, 1)
    assert all(connected(table+[e], 0, 1) for e in ((0, 1), (2, 3)))
    tests["negative"] += 2


if __name__ == "__main__":
    words()
    rank()
    links()
    print(dict(sorted(tests.items())))
