"""§83. Test a discrepancy in both directions on a proper right path.

The right leg duplicates an argument. In one example both occurrences
enter the next pair word. In the other only one can contribute. This
is not an enumeration over possible programs or possible joins.
"""
from itertools import count

from box_words import ambiguous, insert, number, plain, reduce_pair, stats, words
from check import ap, counts, fst, i, lam, pair, parse, snd, step
from late_width import at, find, literal, probe, tagged, top
from zero_register import filtered


def fire(w, loc):
    if not loc:
        # Mark every contraction. The extra letter is separate from
        # the number of the application. It stays inside a bracket
        # exactly when the rest of the application word does.
        w = ((-1,)+w[0], w[1])
        return tagged(w, ())
    a, v = w
    return a, tuple(fire(t, loc[1:]) if j == loc[0] else t
                    for j, t in enumerate(v))


def action(t, loc):
    p = loc
    while not lam(at(t, p+(0,))[1]):
        p += (0,)
    return fire(t, p)


def head(t, loc=()):
    for _ in range(20):
        if lam(at(t, loc)[1]):
            return t
        t = action(t, loc)
    raise AssertionError("head budget exceeded")


def intersection(b, c):
    # Column reduction on [b c] with [b 0] as the values gives
    # exactly the possible b parts of relations in the first row.
    basis, answer = {}, {}
    for source in b, c:
        for x, _ in source.values():
            v, w = reduce_pair(x, x if source is b else {}, basis)
            if v:
                insert(v, w, basis)
            else:
                insert(*reduce_pair(w, {}, answer), answer)
    assert len(basis)+len(answer) == len(b)+len(c)
    return answer


def trial(f, copies, unused):
    drop = "(λu j.j)"
    right = f"(λz.t {fst if unused else snd} z)"
    if unused:
        right = f"({drop} {right})"
    update = f"(λs.s (t {fst}) {right})"
    output = f"(f (r r {update}))"
    if not unused:
        output = f"((t {snd}) {output})"
    h = step(ap(parse(f"λf r t.(t {fst}) {output}"), f))
    data = f"({drop} v)" if unused else "v"
    t = parse(f"(λv s.s v {data})(λx.x)")
    v = number(ap(h, h, t), count())
    hosts = set(x for w in words(at(v, (0,))) for x in w)
    bound = top(at(v, (1, 1, 0))[0])
    assert len(bound) == 1
    r = tagged(v, (1,))
    short = h
    if unused:
        cut = (0, 0, 1, 1, 1, 0, 1)
        assert lam(at(v, (0, 1)+cut+(0,))[1])
        r = tagged(tagged(r, (0, 0)+cut), (0, 1)+cut)
        short = plain(at(r, (0, 1)))
    assert plain(r) == ap(short, short, step(t))
    actual = step(ap(parse("λt."+update), t))
    w = head(v)
    assert top(w[0]).count(bound[0]) == 2-int(unused)
    for loc in ((0, 0, 1, 0), (0, 1, 0)):
        w = action(w, loc)
        w = action(w, loc+(1,))
    for u in find(plain(w), ap(h, h, actual)):
        a = u+(1, 0)
        w = head(w, a+(0, 1))
        z = a+((1, 1, 0) if unused else (1, 0))
        w = head(w, z+(0,))
        w = fire(w, z)
        if unused:
            w = fire(fire(w, u+(0, 0)+cut), u+(0, 1)+cut)

    def size(j):
        return 5 if j in hosts else 1

    def width(x):
        return sum(map(size, x))

    def evaluates(n):
        return [sum(c*size(j) for j, c in x.items()) for x, _ in n.values()]

    def erase_star(x):
        return tuple(j for j in x if j >= 0)

    for child in literal(plain(r), w, copies):
        alpha = list(map(top, words(r)))
        marked = list(map(top, words(child)))
        delta = list(map(erase_star, marked))
        active = filtered(alpha, delta, erase_star(top(w[0])))
        permitted = []
        for a, d, m in zip(alpha, delta, marked, strict=True):
            assert width(d) >= width(a), (a, d)
            stats["all comparisons"] += 1
            if active.issuperset(a):
                if -1 in m:
                    assert width(d) > width(a)
                    stats["strict columns"] += 1
                permitted.append((a, d))
        aa, dd = zip(*permitted)
        assert alpha.count(bound) == aa.count(bound) == 2
        assert all(len(x) == 1 for x in aa)
        assert len(set(aa)) == len(aa)-1
        x, y = [j for j, a in enumerate(alpha) if a == bound]
        assert delta[x] == bound and bound[0] in delta[y]
        assert -1 in marked[y] and -1 not in marked[x]
        b = ambiguous(aa, dd)[0]
        c = ambiguous(dd, aa)[0]
        cross = intersection(b, c)
        sizes = (len(active), len(aa), len(b), len(c), len(cross))
        assert sizes == ((14, 13, 1, 6, 0) if unused else (18, 19, 2, 10, 2))
        assert any(evaluates(b)) and any(evaluates(c))
        assert (not any(evaluates(cross))) == unused
        if unused:
            two = set(delta[y])-{bound[0]}
            assert len(two) == 2 and all(two.isdisjoint(a) for a in alpha)
        stats["retained comparisons"] += len(aa)
        stats["paired spaces"] += 1
    return plain(r), tuple(alpha), tuple(delta), tuple(marked), active, bound, size


if __name__ == "__main__":
    for m in (1, 2):
        f = probe(m)
        trial(f, m, True)
        trial(f, m, False)
    assert counts["standard and diagonal probes"] == 12
    print("PASS", stats, "and 12 probes")
