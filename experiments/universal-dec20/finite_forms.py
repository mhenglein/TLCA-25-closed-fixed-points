"""§§247–253. Check gates, colour replay and two evaluations of a forest.

The finite branch for a W uses a short padded program instead of (678).
The two projections use table models of the block relation, not a beta
oracle. Larger programmes and arbitrary histories remain untested.
"""
from collections import Counter
from itertools import combinations_with_replacement, product
from replay import at, nodes
from single_hit import lam, ap, I
from two_hit import beta, tests as replayed, index, head, O

stats = Counter()
i0 = lam("d x", "x")
zero = lam("d c b n", "n")
delta = lam("x", ap("x", "x"))
omega = ap(delta, delta)
half = lam("v p f", ap("f", ap("v", "v", I, I, I)))
seed = ap(half, half)


def succ(p):
    return lam("d c b n", ap("c", I, p))


def select(p, last):
    return ap(p, I, lam("d n", last), I, last)


def guarded(m, p):
    if isinstance(m, str):
        return m
    if len(m) == 3:
        return lam(m[1], guarded(m[2], p))
    return ap(select(p, I), guarded(m[0], p), guarded(m[1], p))


def padded(m, p, field):
    if isinstance(m, str):
        return field if m == "field" else m
    if len(m) == 3:
        return lam("dummy "+m[1], padded(m[2], p, field))
    return ap(select(p, i0), I, padded(m[0], p, field),
              I, padded(m[1], p, field))


def red(t):
    for pos in nodes(t):
        a = at(t, pos)
        if isinstance(a, tuple) and len(a) == 2:
            if isinstance(a[0], tuple) and len(a[0]) == 1:
                yield pos


def shell(raw, gate=True, inside=True):
    p, h = "p", "h"
    c = lam("j", ap("j", guarded(raw, p)))
    field = ap(omega, ap(select(p, I), h, h, I, c) if inside else ap(h, h, I, c))
    b = lam("j", ap("j", guarded(ap(I, I), p),
                    padded(ap(I, "field"), p, field)))
    sp = succ(p)
    f = lam("f g p v w", ap("f", "f", "g", p, ap("a", c),
                            ap("f", "f", "g", sp, "v", ap("g", "f", "g", sp), "w")))
    g = lam("f g p", ap("f", "f", "g", sp, ap("a", b),
                        ap("g", "f", "g", sp), ap("g", "f", "g", p)))
    def ready(t):
        return ap("l", t) if gate else t
    dst = ap(ready(f), f, g, zero, ap("a", "m"), ap(ready(g), f, g, zero))
    return lam("h l m a", dst)


def guards():
    p = zero
    for _ in range(10):
        for v in (I, i0):
            q = index(select(p, v))
            assert head(q, 4 if p == zero else 6) == index(v)
            stats["selectors"] += 1
        p = succ(p)
    for u in (I, omega, seed, ap(I, seed)):
        h = index(shell(u))
        # Supply h but leave l free. In particular there is no active
        # recursive call at the open address inside the second generator.
        for mode, value in (("normal", h), ("after_h", beta((h, h), ()))):
            ps = list(red(value))
            assert ps and all(at(value, p) == O for p in ps)
            stats[mode] += len(ps)
        for args in ((False, True), (True, False)):
            h1 = index(shell(u, *args))
            unfolded = beta((h1, h1), ())
            assert any(at(unfolded, p) != O for p in red(unfolded))
            stats["unguarded"] += 1
    # Guarding every application keeps the raw seed dormant on the
    # free index. On a numeral it can again be released verbatim.
    for p in (zero, succ(zero)):
        t = index(guarded(seed, p))
        # Peel the guards from the leaves upwards. Keep the payload
        # redex itself even under the two halves.
        def remove(t, orig, pos=()):
            if isinstance(orig, str):
                return t
            if len(orig) == 3:
                return remove(t, orig[2], pos+(0,))
            t = remove(t, orig[0], pos+(0, 1))
            t = remove(t, orig[1], pos+(1,))
            return head(t, 5 if p == zero else 7, pos)
        assert remove(t, seed) == index(seed)
        stats["raw"] += 1


def mode_table():
    # The unlabelled exterior for one finite event pattern is compared
    # using both a literal run and a normal form for eventful starts.
    for positive in product((False, True), repeat=3):
        ev = {6+i: i for i in range(3) if positive[i]}
        def run(start):
            k, mode = max(0, start), start
            seen = []
            for _ in range(40):
                seen.append((mode, k))
                if mode == -1 and k in ev:
                    mode = k = ev[k]
                else:
                    if mode == ev.get(k):
                        mode = -1
                    k += 1
            return seen
        def name(i):
            return -1 if i == -1 or positive[i] else i
        for a, b in product(range(-1, 3), repeat=2):
            assert (run(a)[-1][0] == run(b)[-1][0]) == (name(a) == name(b))
            stats["same_mode" if name(a) == name(b) else "different"] += 1
    # The suffix comparison is only at this horizon.
    stats["unknown_beyond_40"] = 8


def move_wrapper():
    # Keep one old wrapper coloured (#1). The two print programs here
    # are inert letters, with no colours. Compare both orders of finishing
    # the pending last binder and developing the previous tail.
    a, col = "#0", "#1"
    p, e, b = "p", ap("#3", "p"), ap("#4", "p")
    sn = succ(p)
    f = lam("f g p v w", ap("f", "f", "g", p, ap(a, e),
                            ap("f", "f", "g", sn, "v", ap("g", "f", "g", sn), "w")))
    g = lam("f g p", ap("f", "f", "g", sn, ap(a, b),
                        ap("g", "f", "g", sn), ap("g", "f", "g", p)))
    base, tail = ap(f, f, g), ap(g, f, g)
    data = lam("l", ap("l", "#2"))
    old = ap(col, data)

    def start(k, m):
        return ap(base, k, m, ap(tail, k))

    k = zero
    for _ in range(5):
        original = index(start(k, old))
        final_tail = ap(start(succ(k), ap(a, ap("#4", k))), ap(tail, k))
        expected = index(ap(base, k, ap(a, ap("#3", k)),
                            ap(start(succ(k), old), final_tail)))
        # Every internal expansion in this check is a literal beta step.
        for n in range(6):
            t = head(original, n)
            t = head(t, 3, (1,) if n < 5 else (1, 1))
            t = head(t, 5-n)
            assert t == expected
            assert at(t, (1, 0, 0, 1)) == index(old)
            stats["wrapper"] += 1
        pending = head(original, 4)
        # Descend below the pending binder, expand its first item,
        # then consume the tail. Compare with consuming the tail first.
        for r in range(1, 6):
            under = head(pending, r, (0, 0, 1, 0))
            before = beta(under, ())
            after = head(beta(pending, ()), r, (1, 0))
            assert before == after
            stats["nested"] += 1
        k = succ(k)


def recolour():
    # Give both names the SAME zero with a reducible inner argument.
    # After copying, different reducts of that zero can occur together.
    from replay import graft
    payload = (O, (index(I), index(I)))
    last = (O, index(I))

    def leaves(t, p=(), depth=0):
        if isinstance(t, int):
            if t >= depth:
                assert t-depth in (0, 1)
                yield p, t-depth
        else:
            for i, child in enumerate(t):
                yield from leaves(child, p+(i,), depth+(len(t) == 1))

    def fill(t, label):
        for p, _ in list(leaves(t)):
            t = graft(t, p, label)
        return t

    def track(opened, closed):
        slots = dict(leaves(opened))
        if {at(closed, p) for p in slots} == {last, payload}:
            stats["mixed"] += 1
        for p in slots:
            assert at(closed, p) in (payload, last)
        for q in red(closed):
            if at(closed, q) == O:
                continue
            inside = any(q[:len(p)] == p for p in slots)
            if inside:
                stats["internal"] += 1
            else:
                assert q in set(red(opened))
                stats["exterior"] += 1
            yield opened if inside else beta(opened, q), beta(closed, q)

    def holder(t):
        return ap(omega, lam("a", ap("a", t)))

    x, y = "#0", "#1"
    for l, r in product((x, y, ap(x, y)), repeat=2):
        pair = lam("j", ap("j", "t", "t", "u"))
        for body in (pair, "u", "t"):
            source = index(ap(lam("t u", body), holder(l), holder(r)))
            fringe = {(source, fill(source, payload))}
            visited = set()
            ends = set()
            while fringe:
                opening, filling = fringe.pop()
                if (opening, filling) in visited:
                    continue
                visited.add((opening, filling))
                paths = list(track(opening, filling))
                if not paths:
                    assert fill(opening, last) == filling
                    ends.add((opening, filling))
                fringe.update(paths)
            assert len(ends) == 1
            stats["coloured"] += len(visited)
            stats["terminal"] += 1
    assert stats["mixed"]
    # A test equating filled answers can forget which name is used.
    assert fill(0, last) == fill(1, last) and 0 != 1
    stats["uncoloured_alias"] += 1


def counts():
    # At any smaller driver child with two known hits the output labels
    # already agree in the theory. Incomplete hits are allowed at entry.
    # Value 2 means unlisted.
    pairs = [p for p in product(range(3), repeat=2) if 2 in p or p[0] == p[1]]
    for n in range(1, 7):
        for rows in combinations_with_replacement(pairs, n):
            a, b = map(Counter, zip(*rows))
            for n0 in range(n):
                base = Counter({0: n0, 1: n-1-n0})
                for l, r in product(range(2), repeat=2):
                    stats["scores"] += 1
                    target_l, target_r = base+Counter([l]), base+Counter([r])
                    if a == target_l and b == target_r:
                        assert l == r and 2 not in a and 2 not in b
                        stats["accepted"] += 1
                    if a[0] == target_l[0] and b[0] == target_r[0] and l != r:
                        stats["one_weight_error"] += 1
                    if a == target_l and b[r] and b == a and r != l:
                        altered = b.copy()
                        altered[r] -= 1
                        assert +altered != base
                        stats["offset_error"] += 1
    assert stats["one_weight_error"] and stats["offset_error"] and stats["accepted"]


if __name__ == "__main__":
    guards()
    mode_table()
    move_wrapper()
    recolour()
    counts()
    print(dict(sorted(stats.items())), dict(replayed))
