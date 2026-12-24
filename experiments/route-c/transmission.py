"""Falsify the marked replacement and the two forest moves independently."""
from collections import Counter

from beta import app, lam, lift, parse, steps
from collision import TAGS, advance, decode, half, prefix, program
from inert import apply, contract
from menu import cell
from probe import I, OMEGA
import reference


def replace(t, marks, history, path=()):
    if path in marks:
        return history[marks[path]]
    if isinstance(t, int):
        return t
    return tuple(replace(s, marks, history, path + (j,)) for j, s in enumerate(t))


def track():
    # The two seeds of λx.λk.k x x are fixed. No inequivalence is assumed.
    h = parse("λx k.k x x")
    b, a = [(half(tag, program(h)),) * 2 for tag in TAGS]
    unfold = prefix() + list(decode(h, (0,)))
    assert [p for p, _ in steps(b)] == [()]
    assert [p for p, _ in steps(a)] == [()]
    u = a
    for path in unfold:
        u = contract(u, path)
    assert u == (h, a)

    # An unmarked copy identical to the tracked term must stay unedited.
    # The outer variable closes a second input, which remains independent.
    t = (apply(0, b, b),)
    pos = (0, 0, 1)
    marks = {pos: 0}
    paths = [pos + q for q in unfold + [()]]
    paths += [pos + (0, 1) + q for q in unfold + [()]]
    const, finite = [a] * 3, [(h, (h, I)), (h, I), I]
    for path in paths:
        u, new = advance(t, marks, path)
        for hist in [const, finite]:
            before, after = replace(t, marks, hist), replace(u, new, hist)
            if path in marks:
                for q in unfold[1:]:
                    after = contract(after, path + q)
                if hist is const:
                    assert contract(before, path) != after
                    for q in unfold:
                        before = contract(before, path + q)
                assert before == after
            else:
                assert contract(before, path) == after
        t, marks = u, new
    assert sorted(marks.values()) == [1, 2, 2]
    assert replace(t, marks, const) == (apply(0, cell(a, cell(a, a)), b),)
    assert replace(t, marks, finite) == (apply(0, cell((h, I), cell(I, I)), b),)
    # Erasing a marked operand and duplicating an identical unmarked operand.
    t = apply(parse("λu v.v v"), b, b)
    for keep, count in [((0, 1), 0), ((1,), 2)]:
        u, loc = t, {keep: 0}
        for path in [(0,), ()]:
            v, new = advance(u, loc, path)
            assert contract(replace(u, loc, const), path) == replace(v, new, const)
            u, loc = v, new
        assert len(loc) == count
    print(len(paths), "steps on two histories, plus independent erasure and duplication")


# Literal five- and three-argument generators with test prints t δ δ.
# Index 0 is I, successor s(t) = λh.t h I. Both prints reduce to Ω at 0.
S = "(λh.t h (λx.x))"
PRINT = "(t (λx.x x) (λx.x x))"
F = parse(f"λr f g t y u.f f g t (r {PRINT}) ((f f g {S} y (g f g {S})) u)")[0]
G = parse(f"λr f g t.(f f g {S} (r {PRINT}) (g f g {S})) (g f g t)")[0]
NEXT = parse("λh.(λx.x) h (λx.x)")


def tail(n):
    return apply(G, F, G, n)


def stage(n, v, rest):
    return apply(F, F, G, n, (0, v), rest)


def expanded(x, y):
    return stage(I, x, (stage(NEXT, y, tail(NEXT)), tail(I)))


def closed(t, d=0):
    if isinstance(t, int):
        return t < d
    return all(closed(u, d + lam(t)) for u in t)


def outside(t, permitted):
    if t in permitted:
        return 0
    if app(t) and closed(t):
        assert not any(True for _ in steps(t)), "closed, reducible exterior"
    if isinstance(t, int):
        return 1
    return 1 + sum(outside(u, permitted) for u in t)


def forest():
    # Test the actual moves under both the receiver and a free input
    # (bound externally for the named reducer). Recheck the two axes.
    for front in (True, False):
        t = ((stage(I, 1, tail(I)),),)
        p = (0, 0) if front else (0, 0, 1)
        for k in reversed(range(5 if front else 3)):
            t = contract(t, p + (0,) * k)
        print_path = (0, 0, 0, 1, 1) if front else (0, 0, 1, 0, 0, 1, 1)
        t = contract(t, print_path + (0,))
        x, y = (OMEGA, 1) if front else (1, OMEGA)
        assert t == ((expanded(x, y),),)
    # Inspect every exterior, including copies of the generators. Normalize
    # the successor numeral first, as required of a finished forest.
    n1 = parse("λh.h (λx.x)")
    tree = 0
    count = 0
    for _ in range(4):
        # Move z past the forest receiver. cell then inserts the pair binder.
        field = (stage(I, OMEGA, (stage(n1, lift(tree, 1), tail(n1)), tail(I))),)
        tree = cell(OMEGA, field)
        assert not closed(tree) and closed((tree,))
        count += outside(tree, {OMEGA})
    # Losing a receiver in a generator can expose a closed application.
    try:
        outside((0, (I, I)), set())
    except AssertionError:
        pass
    else:
        raise AssertionError("failed to detect a closed exterior redex")
    print("both block joins and", count, "exterior nodes checked through depth 4")


def boundary():
    # Without the replay hypothesis, a selector can discard the whole input.
    choose = parse("λt z.t z (λx y.y)")
    for t, expected in zip(TAGS, [I, TAGS[1]]):
        u = apply(choose, t, I)
        for path in [(0,), (), (0,), ()]:
            u = contract(u, path)
        assert u == expected
    assert list(steps(OMEGA)) == list(reference.steps(OMEGA)) == [((), OMEGA)]
    print("boundary control discards the free input after changing a selector")


def partitions(prefix, length):
    """Use order of first occurrence to name the classes."""
    if len(prefix) == length:
        yield prefix
    else:
        for j in range(max(prefix) + 2):
            yield from partitions(prefix + (j,), length)


def assignment():
    # In the quotient a != b. r,s are the two shared sibling classes,
    # c,d the two print classes. Permit every additional identification.
    tested = hits = 0
    for a, b, w, y, r, s, c, d in partitions((0, 1), 8):
        tested += 1
        if Counter([a, c, d]) != Counter([b, r, s]):
            continue
        if Counter([w, c, d]) == Counter([y, r, s]):
            hits += 1
            assert y == b and w == a
    assert (tested, hits) == (3263, 8)
    # Without a common assignment, changing one sibling permits y = a.
    # This is a count example only, with no lambda realizability claim.
    a, b, w, y, r, s, t, c, d = 0, 1, 0, 0, 0, 0, 1, 0, 1
    assert Counter([a, c, d]) == Counter([b, r, s])
    assert Counter([w, c, d]) == Counter([y, r, t]) and y != b
    print(tested, "partitions,", hits, "consistent, plus a changed-sibling control")


if __name__ == "__main__":
    track()
    forest()
    boundary()
    assignment()
