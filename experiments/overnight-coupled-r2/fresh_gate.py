"""Small probes for the fresh argument in §51, on a one-print fixture.

Use python3 -B. The general proof enumerator is outside this fixture.
"""
from check import (ap, counts, fst, head_path, i, ident, k, lam, normal,
                   parse, probes, shift, snd, spine, step, wh)
from shared_gate import enter, generators
from single_gate import guard, successor, zero


def coordinate(q, e, arg, side):
    # Store e at the ignored fourth position of the normal successor.
    # In both generators the print code reduces to the literal K e.
    first, tail = generators(side)
    old = successor("t", side)
    new = f"(λx p y q.y t {ident} {side} {e})"
    g = guard("t")
    output = f"({g} {ident} {fst})"

    def update(code):
        assert code.count(old) == 2 and code.count(output) == 1
        return code.replace(old, new).replace(output, f"({g} {output} {e})")

    run = f"(λu w.u u w {zero} (a {arg}) (w u w {zero}))"
    return f"(λa.{q} {run} {update(first)} {update(tail)})"


def reply(q, arg):
    a, b = (coordinate(q, "(c b)", arg, side) for side in (fst, snd))
    return f"(λb h.h c {a} {b})"


f = parse(f"λx c.{reply(ident, '(x (c b))')}")
half = parse(f"λr c q.{reply('q', '(q r r (c b) q)')}")
p = (ap(i, half, half, 0, i),)
simple = parse(f"λr c.{reply(ident, '(r r (c b))')}")
s = ap(simple, simple)


def initial_probes():
    # Compare at the whole lambda. A conversion under the fresh name
    # is checked by literal body equality on each first unfolding.
    for name, point in probes(None, f):
        out = wh(point)
        h, args = spine(out[0][0][0])
        assert h == 0 and len(args) == 3 and args[0] == 2, name
        assert any(wh(ap(f, term)) == out
                   for term in head_path(point, 24)), name
        counts["standard and diagonal probes"] += 1


def free(t, depth=0):
    if isinstance(t, int):
        return {t-depth} if t >= depth else set()
    return set().union(*(free(x, depth + lam(t)) for x in t))


def word(t):
    # Word on pairwise different free variables, including first c.
    return ap(*reversed(range(t+1)))


def check_reply(out, c, point):
    h, args = spine(out[0][0])
    assert h == 0 and len(args) == 3 and args[0] == shift(c, 2)
    for field in args[1:]:
        body = enter(field[0], 3)
        code, slots = spine(body)
        assert normal(code) and code == slots[0] and len(slots) == 5
        param = ap(shift(c, 3), 2)
        assert slots[3] == ap(0, point(param))
        assert free(code) == free(param) | {0}
        # A root expansion stores the same fresh parameter in the
        # normal successor. Read a genuine operand of the new item.
        advanced = enter(body, 5)
        root, ss = spine(advanced)
        assert code == root == ss[0]
        stage = ss[-1][0]
        sop, new = spine(stage)
        assert sop == code and new[3] == slots[3]
        assert new[2] == new[-1][-1]
        _, index = spine(new[2][0][0][0][0])
        assert index[-1] == shift(param, 4)
        assert enter(ss[3][1], 11) == ap(k, param)
        counts["fresh fields"] += 1


def advance(c):
    gate = enter(ap(p, c), 4)
    assert normal(gate[0]) and gate[1] == i
    assert free(gate) == free(c)
    return gate


def controls():
    from box_words import fire, number, plain, prefix, stats
    from itertools import count

    assert normal(half)
    for n in range(8):
        c = word(n)
        assert free(c) == set(range(n+1))
        gate = advance(c)
        out = step(gate)
        check_reply(out, c, lambda e: ap(i, half, half, e, i))
        check_reply(wh(ap(s, c)), c, lambda e: ap(s, e))
        for point in (s, p):
            check_reply(wh(ap(f, point, c)), c, lambda e: ap(point, e))
        # Compare both fields of P with F P before opening a label.
        # Contract P (c b) in each front input, leaving the other
        # occurrences in the list code alone.
        right = wh(ap(f, p, c))
        labelled = number(right, count())
        for field in ((0, 0, 0, 1), (0, 0, 1)):
            # (lambda a. I (lambda u w. u u w o (a (P e)) ...) f g)
            path = field + (0, 0, 0, 1, 0, 0, 0, 1, 1)
            labelled = fire(labelled, path)
        assert plain(labelled) == out
        # Marking just this activation marks the exposed binder.
        paid = fire(prefix((-1,), number(gate, count())), ())
        assert plain(paid) == out and paid[0][0] == -1
        assert len(free(gate)) == n+1
        # The same reduction under a movable binder can use arbitrarily
        # many names. Counting the names there would be unsound.
        stored = (advance(0),)
        assert not free(stored)
        assert step(ap(stored, c)) == gate
        assert step(ap((step(stored[0]),), c)) == out
        counts["support and moving-binder controls"] += 1

    print(stats)


if __name__ == "__main__":
    initial_probes()
    controls()
    print(counts)
