"""§85. Compare early arguments under erasing and persistent updates.

All arms and their copies are checked by beta steps at two small list
sizes. Only literal comparisons are made, without a conversion oracle.
"""
from itertools import count

from box_words import number, plain, stats
from check import ap, counts, i, ident, pair, parse, spine, step
from direct_words import sides
from late_width import lab, probe, top, whsteps
from origin_cycles import at
from swap_streams import tagged

block = "(λb s.s (λj.j) (b b))"
stream = f"({block} {block})"
t = parse(stream)
assert step(t) == pair(i, t)


def host(copies, mix):
    x, y = "(λs.s (λj.j) x)", "(λs.s (λj.j) y)"
    if mix:
        updates = (f"{x} {stream}", f"{stream} {y}")
    else:
        updates = (f"{x} y", f"x {y}")
    return parse("λr x y s.s " + " ".join(
        lab(ident, f"(r r {u})", side, copies)
        for u, side in zip(updates, sides, strict=True)))


def go(node, bit, travel=False):
    pair0 = whsteps(node, 3)
    loc = (0, 1, 0) if bit else (0, 0, 1, 0)
    a = at(pair0, loc)
    # Remove the two I gates in the selected field only.
    stage = whsteps(whsteps(a, 1), 1, (1,))
    op, args = spine(plain(stage))
    assert len(args) == 5 and op == args[0] and args[3][0] == 0
    old = at(stage, (0, 1, 1))
    assert plain(old) == args[3][1]
    if travel:
        # The root block moves the old item into a new stage, then
        # another block pushes it one place out in the old suffix.
        one = whsteps(stage, 5)
        two = whsteps(one, 5)
        for moved in (at(one, (1, 0)), at(two, (1, 1, 0))):
            assert at(moved, (0, 1, 1)) == old
            stats["unchanged wrappers"] += 1
    return old


def paint(copies, mix):
    h = host(copies, mix)
    v = number(ap(h, h, t, t), count())
    paths = ((0, 1), (1,))
    marks = [at(v, loc)[0][-1] for loc in paths]
    changed = [tagged(v, loc) for loc in paths]
    for bit, z in enumerate(changed):
        assert plain(go(v, bit, travel=True)) == plain(z)

    def turn(node, others, w):
        text = plain(node)
        for j, z in enumerate(others):
            kept = not mix or all(k == j for k in w)
            pos = paths[j]+(0, 1)*w.count(j) if kept else paths[j]
            if kept:
                residual = at(node, pos)
                assert plain(residual) == t and marks[j] in top(residual[0])
                assert plain(tagged(node, pos)) == plain(z) != text
                stats["strictly changed inputs"] += 1
            else:
                assert marks[j] not in top(at(node, pos)[0])
                assert plain(z) == text
                stats["erased changes"] += 1
        if len(w) < 3:
            for bit in (0, 1):
                turn(go(node, bit), [go(c, bit) for c in others], w+(bit,))

    turn(v, changed, ())
    if mix:
        z, y = (go(v, j) for j in (0, 1))
        assert plain(z) == plain(go(y, 0)) and plain(y) == plain(go(z, 1))
        assert plain(z) != plain(go(z, 0)) and plain(y) != plain(go(y, 1))
        stats["alternating returns"] += 2


if __name__ == "__main__":
    for m in (1, 2):
        probe(m)
        for reset in (False, True):
            paint(m, reset)
    assert counts["standard and diagonal probes"] == 12
    print("PASS", stats, "and 12 probes")
