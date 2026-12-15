"""Finite marked reduction checks for §46. Use python3 -B.

Use the small constant printer for the list syntax. In the second test
supply the auxiliary front after decoding at level zero. Compare the
exact change at that position with the small printer separately.
"""
from itertools import count

from box_words import develop, fire, number, plain, prefix, stats, words
from check import ap, counts, fields, fst, i, ident, k, normal, pair, parse, snd, spine, step
from power_paths import fixture
from shared_gate import enter, generators, shared, variant
from single_gate import root, label, successor, zero

sides = (fst, snd)
d = step(ap(variant(), i))
p = ap(i, d, d, i)
gate = ap(step(ap(d, d)), i)
stream = parse("λu x h.h x (u u (λh.h " +
               " ".join(shared(ident, "x", s) for s in sides) + "))")
tag = parse("λr t q h.h " +
            " ".join(shared("q", "(q r r t q)", s) for s in sides))
start = ap(stream, stream, p)
after = enter(start, 2)
assert normal(tag) and after == pair(p, ap(stream, stream, step(gate)))


def mark(t, path):
    if not path:
        return prefix((-1,), t)
    w, u = t
    return w, tuple(mark(c, path[1:]) if j == path[0] else c for j, c in enumerate(u))


def find(tree, value, path=()):
    if tree == value:
        yield path
    elif not isinstance(tree, int):
        for j, child in enumerate(tree):
            yield from find(child, value, path+(j,))


def rule(left, right):
    """Right is a tuple of the two literal reductions X -> U_i."""
    first, outside = set(left[0]), set()
    links = []
    assert right[0] == right[1]  # equal children only in these fixtures
    us = list(find(plain(left), plain(right[0])))
    assert len(us) == 2

    def at(s, path):
        for j in path:
            s = s[1][j]
        return s

    # Count outside positions by address, even for two equal payloads.
    def exterior(s, locs):
        if () not in locs:
            outside.update(s[0])
            if not isinstance(s[1], int):
                for j, child in enumerate(s[1]):
                    exterior(child, [p[1:] for p in locs if p[0] == j])

    exterior(left, us)
    for path, r in zip(us, right, strict=True):
        for a, b in zip(words(r), words(at(left, path)), strict=True):
            links.append((a, b))

    def valid(allowed):
        while True:
            size = len(allowed)
            for a, b in links:
                if allowed.issuperset(a):
                    allowed.update(b)
            if len(allowed) == size:
                return -1 not in allowed

    return valid(outside), valid(first)


def frame(side, extra):
    f, g = generators(side)
    one = successor(zero, side)
    data = "(λj.j p t)"
    rec = f"(r r {data})"

    def body(n, w, tail):
        return f"({f} {f} {g} {n} (a {w}) {tail})"

    def end(n):
        return f"({g} {f} {g} {n})"

    if not extra:
        return f"(λa.{body(zero, rec, end(zero))})"
    new = body(one, rec, end(one))
    aux = f"({ident} b b {data} {ident})"
    return f"(λa.{body(zero, aux, f'({new} {end(zero)})')})"


def test(extra):
    r = enter(ap(parse("λp b r t h.h " +
              " ".join(frame(side, extra) for side in sides)), p, tag), 2)
    x = ap(r, r, start)
    orig = number(x, count())
    left = develop(orig, [(0,), ()])
    checkpoints = sorted(find(plain(left), start))
    assert len(checkpoints) == (4 if extra else 2)
    # Reach the literal protected call inside the stream entries.
    for path in checkpoints:
        left = develop(left, [path+(1,0,0), path+(1,0)])
    assert sorted(find(plain(left), gate)) == [j+(1,) for j in checkpoints]
    # Mark one round of disjoint calls. The outermost applications
    # at these addresses are the only steps we charge.
    for path in checkpoints:
        left = mark(left, path+(1,))
    left = develop(left, [j+(1,) for j in checkpoints])
    right = develop(orig, [(1,0), (1,)])
    assert plain(right) == ap(r, r, after)
    results = rule(left, (right, right))
    assert results == (not extra, True)
    assert len(list(find(plain(left), ap(r, r, pair(p, start))))) == 0
    for fld, side in zip(fields(plain(left)), sides, strict=True):
        supplied = step(ap(parse(f"λx.{label(ident, 'x', side)}"), plain(right)))
        if not extra:
            h, args = spine(step(supplied[0]))
            args[-1] = step(args[-1])
            assert fld == (ap(h, *args),)
        else:
            h, args = spine(root(supplied)[0])
            assert args[3] == (0,k)
            args[3] = (0, ap(i, tag, tag, after, i))
            child, tail = args[-1]
            args[-1] = child, step(tail)
            assert fld == (ap(h, *args),)
        stats["fields matched"] += 1
    print("extra slot", extra, "charged sites", len(checkpoints), "tests", results)


def open_tag():
    # Free input for the extra field, with no assumptions on its tail.
    q = pair(p, 0)
    term = ap(i, tag, tag, q, i)
    maker = parse("λx h.h " + " ".join(shared(ident, "x", s) for s in sides))
    assert enter(term, 4) == step(ap(maker, term))
    assert len(list(find(term, q))) == 1
    stats["tagged open calls"] += 1


def negative():
    orig = number(p, count())
    left = develop(orig, [(0,0), (0,)])
    assert plain(left) == gate
    left = fire(mark(left, ()), ())
    for fld in [(0,0,1,0), (0,1,0)]:
        left = develop(left, [fld+(0,0), fld+(0,), fld])
    assert rule(left, (orig, orig)) == (False, False)
    stats["protected rejections"] += 1


if __name__ == "__main__":
    fixture()
    assert counts["standard and diagonal probes"] == 6
    negative()
    open_tag()
    test(False)
    test(True)
    print("PASS", stats)
