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


def selector_checks():
    """Paths at free e, including all binders in a growing argument."""
    field_code = [parse(f"λe r.{coordinate(ident, 'e', 'r', side)}")
                  for side in (fst, snd)]
    make = parse("λu v c b h.h c (u (c b)) (v (c b))")

    def field(j, e, payload):
        return enter(ap(field_code[j], e, payload), 2)

    def read(t, side, c):
        # Read a field by its three-step reduction, then independently
        # reconstruct that complete field from the reported input.
        code, args = spine(enter(t[0], 3))
        assert code == args[0] and len(args) == 5 and args[3][0] == 0
        value = shift(args[3][1], -1)
        assert field(side, c, value) == t
        return value

    def join(c, u, v):
        return ((ap(0, shift(c, 2), u, v),),)

    def child(c):
        return ap(shift(c, 2), 1)

    for j in (0, 1):
        other = 1-j
        x = (field(j, 0, ap(s, 0)),)
        for m, n in ((1, 1), (1, 3), (2, 2), (3, 1)):
            def interleave(c, j_field, i_field):
                return (join(c, i_field, j_field) if j
                        else join(c, j_field, i_field))

            def terminal(w, c, replace=False):
                nc = child(c)
                actual = ap(w, nc)
                if replace:
                    actual = field(j, nc, ap(s, nc))
                return interleave(c, actual, field(other, nc, ap(s, nc)))

            def path(w, c, levels):
                if levels == 1:
                    return field(other, c, terminal(w, c))
                nc = child(c)
                return field(other, c, interleave(
                    c, field(j, nc, ap(s, nc)), path(w, nc, levels-1)))

            chain = [x]
            for index in range(n):
                resolver = (path(chain[-1], 0, m),)
                a, b = (resolver, x) if j else (x, resolver)
                z = enter(ap(make, a, b), 2)
                chain.append((field(j, 0, ap(z, 0)),))
            c = word(0)
            for index in range(n, 0, -1):
                head = step(ap(chain[index], c))
                next_x = read(head, j, c)
                pair = step(next_x)
                for depth in range(m):
                    u, args = spine(pair[0][0])
                    assert u == 0 and args[0] == shift(c, 2)
                    c = child(c)
                    left, right = args[j+1], args[other+1]
                    if depth == 0:
                        left, right = step(left), step(right)
                    assert read(left, j, c) == ap(s, c)
                    pair = read(right, other, c)
                    counts["path edges"] += 1
                assert pair == terminal(chain[index-1], c)
                assert pair != terminal(chain[index], c)
                assert terminal(i, c, True) == wh(ap(s, c))
                h, args = spine(pair[0][0])
                c = child(c)
                assert h == 0 and args[j+1] == ap(chain[index-1], c)
                counts["changed sites"] += 1
            assert len(free(c)) == n*(m+1)+1
            counts["growing paths"] += 1

        # Same code with distinct carried words. Check the forwarded
        # operator at an open index. Restore the first word by beta.
        c = word(3)
        wrong = word(2)
        expected = step(ap(x, c))
        fake = step(ap(x, wrong))
        assert expected != fake
        assert spine(enter(expected[0], 3))[0] != spine(enter(fake[0], 3))[0]
        assert step(ap(x, step(ap(i, c)))) == expected
        counts["parameter tests"] += 1


if __name__ == "__main__":
    initial_probes()
    controls()
    selector_checks()
    print(counts)
