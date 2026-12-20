"""Checks of the projected classifier, sections 94-95.

One round may develop a subset of the original redexes, including a
nested subset. Compare full inverse words at the meeting term. Then test
the two-clock bound with literal pair selectors. Python 3.12, no search
for a finite example. A cap gives UNKNOWN, not a negative result.
"""
from collections import Counter
from itertools import combinations_with_replacement, product

from cuts import (D, I, O, app, expand, lam, path, redexes, stats,
                  terms, visits)
from field_cycle import bind, pack, pi
from replay import at, nodes, step
from zero_power import K, normal, power, stats as controls

counts = Counter()


def develop(t, group):
    # An inside-out ordering realizes exactly one parallel round.
    seq = sorted(group, key=lambda p: (len(p), p), reverse=True)
    result, words = path(t, seq)
    return result, words, seq


def residual(w, s):
    return {p for p, cells in w.items() if cells[-1] in s}


def comp(w, v):
    return {p: expand(w, cells) for p, cells in v.items()}


def square(t, p, q):
    u, f, _ = develop(t, p)
    v, g, _ = develop(t, q)
    r, s = residual(f, q), residual(g, p)
    left, h, _ = develop(u, r)
    right, k, _ = develop(v, s)
    assert left == right
    assert comp(f, h) == comp(g, k)
    counts["squares"] += 1
    counts["overlap"] += bool(p & q)
    counts["copied"] += len(s) > len(p) or len(r) > len(q)
    counts["erased"] += len(s) < len(p-q) or len(r) < len(q-p)
    if any(a[:len(b)] == b and len(b) < len(a)
           for family in (r, s) for a in family for b in family):
        counts["nested"] += 1
    return u, v, r, s


def all_squares():
    def one(t):
        rs = list(redexes(t))
        groups = [{r for bit, r in zip(bits, rs) if bit}
                  for bits in product((False, True), repeat=len(rs))]
        for p, q in combinations_with_replacement(groups, 2):
            square(t, p, q)
        counts["sources"] += 1

    for size in range(2, 10):
        for t in terms(size, 0):
            one(t)
    # Duplication, deletion and nested residuals.
    for t in (app(D, app(I, O)), app(K, I, app(I, O)),
              app(lam(1, app(I, app(I, 0))), app(I, I)),
              app(lam(1, app(0, 0)), lam(1, app(I, 0)))):
        one(t)
    for name in ("overlap", "copied", "erased", "nested"):
        assert counts[name] > 0


def grid(t, along, down):
    # Project the n proof steps across the hypothetical opening.
    left = []
    top = [{p} for p in down]
    src = t
    for p in along:
        q = {p}
        old, new = src, []
        for group in top:
            old, _, q, moved = square(old, group, q)
            new.append(moved)
        left.extend(develop(old, q)[2])
        src = step(src, p)
        top = new
    right = []
    for group in top:
        src, _, seq = develop(src, group)
        right.extend(seq)
    assert path(t, down + left) == path(t, along + right)
    counts["rectangles"] += 1
    return left, right


def spine(t, m):
    return app(t, *([K]*m))


def delays(t, n):
    return power(I, n, t)


def test(m, d, k, repeats, inner, more=0):
    # G returns m nested pairs. Projecting it reaches the original
    # projected argument with k extra copies of I. The argument list
    # in G includes d delays on each of the m selectors.
    arg = -1

    def h(q):
        return app(q, *([delays(K, d)]*m + [I]*k))

    sol = I
    # Use a branch with closed syntax underneath every binder.
    for _ in range(m):
        sol = pack(sol, I)
    # Build G with a real abstraction over the rigid name in h.
    body = h(arg)
    for _ in range(m):
        body = pack(body, I)
    G = bind(arg, body)
    X = power(G, repeats, sol)
    Z = spine(X, m)
    original = spine(app(G, X), m)
    pos = (0,)*m + (1,)*repeats
    base = app(G, sol)
    steps = []
    if inner:
        rs = list(redexes(base))
        if len(rs) > 1:
            steps.append(pos + rs[-1])
            base = step(base, rs[-1])
    for _ in range(150):
        if base == sol:
            break
        nxt = next(redexes(base), None)
        assert nxt is not None
        steps.append(pos + nxt)
        base = step(base, nxt)
    else:
        raise ValueError("UNKNOWN: join budget")
    A0 = []
    if more:
        # After reaching Z on the right, keep reducing the unprojected
        # answer on both sides. This contracts a proper prefix of the
        # final K applications on the projected route.
        assert repeats == 1 and d == 0 and more <= m
        A0.append((0,)*m)
        for i in range(more):
            q = (0,)*m + (0, 0, 1)*m + (0,)*(k+m-i-1)
            A0.extend((q, q+(0,), q))
        steps.extend(A0)
    end, C = path(original, steps)
    assert end == path(Z, A0)[0]

    # Expose all m selectors, then the marked first call. Do not
    # contract a single redex in X in this direction.
    opening = [(0,)*m]
    for i in reversed(range(m)):
        opening += [(0,)*i, (0,)*(i+1), (0,)*i]
    for i in reversed(range(m)):
        opening += [(0,)*(k+i) + (1,)]*d
    opened, P = path(original, opening)
    assert opened == app(Z, *([I]*k))
    bottom, project = grid(original, opening, steps)
    if any(len(p) < k or p[:k] != (0,)*k for p in project):
        # A supplied redex consumed Z. Check the promised binder.
        assert list(visits(Z, 1000))[-1].kind == "display"
        counts["consumed"] += 1
        return
    done, A = path(Z, A0 + bottom)
    _, opposite = path(end, bottom)
    inside = [p[k:] for p in project]
    U, B = path(Z, inside)
    assert done == app(U, *([I]*k))
    # Count the untouched tail from the paths, not the final term shape.
    r = min([m]+[next((j for j, bit in enumerate(p) if bit), len(p))
                 for p in inside])
    if more:
        assert r == m-more
        counts["partial_tail"] += 0 < r < m
        counts["spent_tail"] += r == 0
    stem = (0,)*r
    assert at(U, stem) == path(spine(X, m-r), [p[r:] for p in inside])[0]
    M = max(map(len, B.values()))
    D0 = max(len(p)-r for p in B if p[:r] == stem)
    bound = M
    for _ in range(D0+1):
        bound = M*(bound+1)
    prefix = [(0,)*j for j in range(k)]
    ae, be = expand(A, prefix), []
    trace = list(visits(U, 1000))
    runZ = list(visits(Z, 1000))
    runG = list(visits(original, 1000))
    for run in (trace, runZ, runG):
        if run[-1].kind != "display":
            raise ValueError("UNKNOWN: trace budget")
    zlookup = next(j for j, ev in enumerate(runZ, 1) if ev.pos == (1, 0, 0))
    assert zlookup <= len(ae)
    for j, ev in enumerate(trace):
        q = (0,)*k + ev.pos
        ae += A[q]
        be += B[ev.pos]
        if len(be) > len(ae):
            break
    else:
        raise AssertionError("no change")
    assert zlookup <= len(ae) < len(be) <= bound
    assert r <= j <= bound
    assert ev.pos[:r] == stem
    stack = []
    for v in trace[:j]:
        if v.kind == "push":
            stack.append(v.pos)
        elif v.kind == "pop":
            stack.pop()
    assert all(p[:r] == stem for p in stack)
    assert len(stack) <= k*D0
    if r:
        assert all(B[(0,)*j] == [(0,)*j] for j in range(r))
        assert zlookup <= len(be)-len(B[ev.pos])
        counts["unspent_tail"] += 1
        counts["tail_pushes"] += r
    assert ae == be[:len(ae)] and be == [v.pos for v in runZ[:len(be)]]
    entered = [(0,)*k+v.pos for v in trace[:j+1]]
    cut = expand(opposite, prefix+entered)
    assert len(cut) <= len(ae)
    counts["shorter"] += len(cut) < len(ae)
    first = expand(C, cut)
    other = expand(P, prefix + [(0,)*k + q for q in be])
    assert first == other == [v.pos for v in runG[:len(first)]]
    through = expand(P, prefix + [(0,)*k + q for q in be[:zlookup]])
    assert len(through) <= len(first) <= max(map(len, C.values()))*bound
    root = (0,)*(m+2) + (0, 0, 1)*m
    events = [root + (0,)*(k+i) + (1,)*(d+1) + (0, 0)
              for i in reversed(range(m))]
    times = [next(n for n, v in enumerate(runG, 1) if v.pos == p)
             for p in events]
    assert times == sorted(times) and times[-1] == len(through)
    assert all(runG[i-1].kind == "lookup" for i in times)
    counts["dynamic_uses"] += len(events)
    counts["changes"] += 1
    counts["last_lookup"] += len(through)
    counts["strict_gain"] += len(through) > len(ae)
    counts["visits"] += len(runG)


def opposite_cases():
    name = -1
    x = pack(I, I)
    # Fixedness with the correct free head and wrong selector.
    wrong = bind(name, pack(app(name, pi(2, 1), I), I))
    assert normal(app(wrong, x)) == x
    assert normal(app(wrong, name, K)) == app(name, pi(2, 1), I)
    assert pi(2, 1) != K
    # Right action at x only, no net pending argument openly.
    neutral = bind(name, pack(app(name, K), I))
    assert normal(app(neutral, x)) == x
    assert normal(app(neutral, name, K)) == app(name, K)
    # Normal witnesses to the shift through nested lifts.
    for m in range(7):
        g, y = D, I
        for _ in range(m):
            g, y = bind(name, pack(app(g, app(name, K)), I)), pack(y, I)
        assert normal(app(g, y)) == y
        assert normal(spine(app(g, name), m)) == app(spine(name, m), spine(name, m))
        assert normal(spine(y, m)) == I
        for j in range(m):
            a = normal(spine(app(g, name), j))
            assert a[0][0][0] == 0 and len(a) == 1
    # A genuine unfolding pair with arbitrarily many marked re-entries.
    # This finite trace only counts the entries. The open return equation
    # and the directed unfolding give divergence mathematically.
    g = bind(name, pack(app(name, K, I), I))
    d = bind(name, app(g, app(name, name)))
    x = app(d, d)
    assert step(x, ()) == app(g, x)
    t = app(x, K)
    for i in range(10):
        for _ in range(6):
            p = next(redexes(t))
            t = path(t, [p])[0]
            if t == app(x, K, *([I]*(i+1))):
                break
        else:
            raise ValueError("UNKNOWN: unfolding budget")
        counts["reentries"] += 1


if __name__ == "__main__":
    all_squares()
    opposite_cases()
    for m, d, k, repeat in product(range(1, 4), (0, 2), (1, 2), (0, 1, 3)):
        test(m, d, k, repeat, False)
        if d:
            test(m, d, k, repeat, True)
    for m in range(1, 5):
        for r in range(1, m+1):
            test(m, 0, 2, 1, False, r)
    for name in ("partial_tail", "spent_tail", "shorter", "consumed"):
        assert counts[name] > 0
    print(dict(sorted(counts.items())), dict(stats), dict(controls))
