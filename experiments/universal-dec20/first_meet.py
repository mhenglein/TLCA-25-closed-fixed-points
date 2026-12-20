"""First meeting at a common cut, §§113–115. One CPU, no packages.

Check both readings against the actual source visits. The inverse maps from
cuts.py are also checked there under single-step deletion. A test cap alone
is UNKNOWN. A proved negative below uses the path bound, or a direct test.
"""
from collections import Counter

from cuts import (D, I, O, app, at, data, expand, lam, marked, nodes, path,
                  redexes, skeleton, terms, visits)

counts = Counter()


def limits(x, aa, u, bb, head, a, cap=320):
    """A trace starts in X, reaching a copy of U after exterior word a."""
    m = max(map(len, bb.values()))
    d = max(map(len, bb))
    b, l = [0], [len(a)]
    seen = []
    full = [e.pos for e in visits(x, cap)]
    assert full[:len(a)] == a[:cap]
    reached = None
    bound = m
    for _ in range(d):
        bound = m*(bound+1)
    if not a:
        return "immediate"
    for ev in visits(u, cap):
        i = len(seen)
        step = bb[ev.pos]
        other = aa[head+ev.pos]
        seen.append(ev.pos)
        for times, inverse in ((b, step), (l, other)):
            t = times[-1]
            if t < cap:
                assert full[t:t+len(inverse)] == inverse[:cap-t]
            times.append(t+len(inverse))
        if b[-1] >= l[-1]:
            assert l[i] < bound
            assert i < l[i] and b[i] < l[i] < b[-1]
            assert expand(bb, seen)[:l[-1]] == a + expand(
                aa, [head+p for p in seen])
            # The terminal visit is numbered i+1. Use prefix lengths
            # just BEFORE every parent and its actual child.
            right = list(ev.intervals)
            q = i
            height = len(ev.pos)
            for j, edge in enumerate(reversed(ev.pos)):
                if edge:
                    push, lookup = right.pop()
                    assert lookup == q
                    p = push-1
                    assert b[lookup] <= l[push]
                    counts["right_edges"] += 1
                    if b[lookup] == l[push]:
                        counts["touching"] += 1
                else:
                    p = q-1
                assert 0 <= p < q
                assert seen[p] == ev.pos[:height-j-1]
                assert q-p <= l[q]-b[q]+1
                assert l[p]-b[p]+1 <= m*(l[q]-b[q]+1)
                q = p
            assert not right and q == 0
            assert l[i] < sum(m**j for j in range(1, height+2))
            reached = "tie" if b[-1] == l[-1] else "overtake"
            if ev.kind == "display":
                counts["at_display"] += 1
            break
        assert ev.kind != "display"
        if l[-1] >= bound or m == 1:
            return "never"
    return reached or "UNKNOWN"


def join(g, x, left, right, cap=320, test_e=False):
    """Test the first meeting on given reduction paths, not a beta oracle."""
    r, aa = path(x, left)
    y, holes = marked(g, x, right)
    assert y == r
    if holes is None:
        if test_e:
            for visit in visits(app(g, -1), cap):
                if visit.kind in ("head", "display"):
                    return visit.kind == "head" and visit.height == 0
            return "UNKNOWN"
        return "supplied"
    if not holes:
        return False if test_e else "erased"
    exterior = []
    stop = max(data(x, arm)[2] for arm in holes.values()) + 1
    for e in visits(skeleton(r, holes), min(stop, cap)):
        if e.kind == "display":
            return False if test_e else "constant head"
        if e.kind == "head":
            u, bb, bound, _ = data(x, holes[e.pos])
            assert at(r, e.pos) == u
            a = expand(aa, exterior)
            answer = limits(x, aa, u, bb, e.pos, a, cap)
            if answer in ("tie", "overtake"):
                assert len(a) < bound
            if e.height:
                assert answer not in ("immediate", "tie")
            if test_e:
                if e.height:
                    return False
                if answer == "UNKNOWN":
                    return answer
                return answer != "never"
            return answer
        exterior.append(e.pos)
    if len(exterior) >= stop:
        return False if test_e else "overrun"
    return "UNKNOWN"


def scripts(x, remaining):
    yield x, []
    if remaining and sum(1 for _ in nodes(x)) < 70:
        for p in redexes(x):
            y, _ = path(x, [p])
            for z, rest in scripts(y, remaining-1):
                yield z, [p]+rest


def sample(x):
    # Keep the exterior by projecting the exact subterm to a free name.
    # All supplied joins have the form X -> R <- (λy.T) X.
    pairs = list(scripts(x, 2))
    direct = list(visits(x, 320))
    for r, left in pairs:
        for event in visits(r, 120):
            if not event.pos or event.height != 0:
                continue
            for u, inside in pairs:
                if at(r, event.pos) != u:
                    continue
                # Relative closure follows because U is a whole reduct of X.
                trial = skeleton(r, {event.pos})
                ext = list(visits(trial, 120))
                if ext[-1].kind != "head" or ext[-1].height:
                    continue
                assert ext[-1].pos == event.pos
                _, aa = path(x, left)
                _, bb = path(x, inside)
                a = expand(aa, [e.pos for e in ext[:-1]])
                outcome = limits(x, aa, u, bb, event.pos, a)
                counts["sample_"+outcome] += 1
                if direct[-1].kind == "display":
                    assert outcome == "tie"
                    counts["terminating"] += 1
                else:
                    counts["source_cutoff_UNKNOWN"] += 1
            if event.kind == "display":
                break


def tests():
    for length in range(1, 17):
        for base in [I, O, app(D, I)]:
            x = base
            for _ in range(length):
                x = app(I, x)
            for j in range(length):
                hit = join(I, x, [], [(1,)+(1,)*j])
                assert hit == "tie"
                counts["identity_chains"] += 1
        for k in (1, 2, 4):
            g = lam(1, app(0, *([I]*k)))
            x = I
            for _ in range(length):
                x = app(g, x)
            r = [(1,)*length] + [(1,)*length+(0,)*i for i in reversed(range(k))]
            assert join(g, x, [], r) == "overtake"
            counts["surplus"] += 1
    a = lam(2, app(0, app(1, 1, 0)))
    fpc = app(a, a)
    # Exactly the same pair can meet immediately or never, on two proofs.
    assert join(I, app(fpc, I), [], [()]) == "immediate"
    assert join(I, app(fpc, I), [(0,), ()], []) == "never"
    assert join(I, app(I, O), [], [(1,)]) == "tie"
    assert join(lam(1, I), I, [], [()]) == "erased"
    assert join(D, I, [], [(), ()]) == "supplied"
    assert join(O, app(fpc, O), [(0,), ()], []) == "overrun"
    assert join(O, app(fpc, O), [(0,), ()], [], cap=1) == "UNKNOWN"
    # An argument can supply a binder even though the open head is bare.
    k = lam(2, 1)
    g = lam(1, app(k, 0, app(0, I)))
    assert join(g, I, [], [(), (1,), (0,), ()]) == "supplied"
    for operator, x, left, right, want in [
        (I, app(fpc, I), [], [()], True),
        (I, app(fpc, I), [(0,), ()], [], False),
        (I, app(I, O), [], [(1,)], True),
        (g, I, [], [(), (1,), (0,), ()], True),
        (D, I, [], [(), ()], False),
        (O, app(fpc, O), [(0,), ()], [], False),
        (lam(1, I), I, [], [()], False),
    ]:
        assert join(operator, x, left, right, test_e=True) is want
        counts["decisions"] += 1
    for n in range(2, 11):
        for x in terms(n, 0):
            if len(x) == 2:
                counts["sources"] += 1
                sample(x)
    for x in [app(I, O), app(D, app(I, I)), app(fpc, I), app(I, app(fpc, I))]:
        counts["sources"] += 1
        sample(x)
    assert counts["at_display"] > 0 and counts["right_edges"] > 0
    assert counts["sample_never"] and counts["sample_tie"]


if __name__ == "__main__":
    tests()
    print(dict(sorted(counts.items())))
