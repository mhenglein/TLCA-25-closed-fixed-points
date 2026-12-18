"""Check literal word drivers and a stream with an unused displayed catalogue."""
from collections import Counter
from itertools import product
import json

from trace import I, K, OMEGA, Machine, app, expose, lam, replace


def cons(b, r, s):
    names = [f"c{i}" for i in range(b)]
    return lam(" ".join(names), app(names[r], s))


def code(b, path):
    s = I
    for digit in path:
        s = cons(b, digit, s)
    return s


def record(s, hidden):
    return app(OMEGA, s) if hidden else s


def driver(f, b, hidden, t):
    a = app(OMEGA, OMEGA, t)

    def guard(term):
        return app("h", a, app("w", I, I, app("w", I, term)))

    def decorate(term):
        if isinstance(term, str):
            return guard(term)
        kind, left, right = term
        child = decorate(right)
        return guard(lam(left, child) if kind == "L" else app(decorate(left), child))

    n = "m"
    for r in reversed(range(b)):
        n = app("w", cons(b, r, "s"), n)
    one = lam("p", app("h", a, n))
    q = lam("q", app("q", one))
    k = lam("k", app("k", record("s", hidden)))
    update = lam("s m", app("h", a, q, k))
    d = lam("d h w", guard(app(decorate(f), app("d", "d", "h", update))))
    return app(d, d, K, K)


def look(machine, pop):
    pos, = machine.bindings[pop].uses
    event, _, owner, frame = machine.events[pos]
    assert event == "use" and owner == pop and frame is not None
    return pos, frame.pop


def inspect(machine, b, depth, hidden):
    bindings = machine.bindings
    recipient = machine.sites("user")[depth]
    first = machine.sites("w")[depth]
    assert [bindings[machine.sites(t)[depth]].rank for t in ("d", "h", "w")] == [
        depth, depth + 1, depth + 2]
    extra = [i for i in machine.sites("zero") if first < i < recipient]
    assert len(extra) == 2
    # At this level the application and then its function each have two blocks.
    # The ordinary push between these guards is consumed at the user's lambda.
    plus, direct = extra[-1], recipient
    assert [machine.events[i][1] for i in (plus, direct)] == [2, 1]
    total = (b**depth - 1) // (b - 1)
    qs = [i for i in machine.sites("q") if first < i < direct]
    assert len(qs) == 4 * total
    maxima = []
    for block, target in enumerate((plus, direct), 2):
        entries = qs[block * total:(block + 1) * total]
        result = set(bindings[target].frame.result)
        assert set(entries) == set(qs).intersection(result)
        assert bindings[target].rank >= depth + 6
        actual = {}
        height = machine.events[target][1]
        for q in entries:
            uq, k = look(machine, q)
            uk, p = look(machine, k)
            assert q < uq < k < uk < p < target
            assert {q, k, p} <= result
            assert [bindings[e].name for e in (q, k, p)] == ["q", "k", "p"]
            assert bindings[k].frame.insert == [q]
            assert bindings[p].frame.insert == [k]
            assert not bindings[p].uses
            i = bindings[q].rank - 3
            assert 1 <= i <= depth
            assert [bindings[e].rank for e in (k, p)] == [i + 4, i + 5]
            assert all(machine.events[e][1] == height + 1 for e in (q, k, p))
            qp = machine.opened(q, None, None)
            pp = machine.opened(p, None, None)
            assert qp == lam("k", app("k", pp))
            actual.setdefault(i, []).append(pp)
        for i in range(1, depth + 1):
            expect = [record(code(b, w), hidden)
                      for w in product(range(b), repeat=depth - i)]
            assert actual[i] == expect
            assert len(set(actual[i])) == b ** (depth - i)
        maxima.append(max(map(len, actual.values())))
    assert maxima[0] == maxima[1]
    return {"base": b, "depth": depth, "hidden": hidden, "max_per_rank": maxima[0],
            "triples_per_block": total, "visits": len(machine.events),
            "recipient_ranks": [bindings[e].rank for e in (plus, direct)]}


def word_tests():
    data = []
    for b, j in ((2, 7), (3, 5), (4, 4)):
        for hidden in (False, True):
            f = lam("user", app(lam("alias", "alias"), "user"))
            term = driver(f, b, hidden, app(K, OMEGA, I))
            run = Machine(term, stop=j + 1)
            for r in range(1, j):
                inspect(run, b, r, hidden)
            data.append(inspect(run, b, j, hidden))
            # A different tag and a nested redex copying then erasing one copy.
            other = driver(f, b, hidden, OMEGA)
            peak = app(lam("copy", app(lam("delete", "copy"), "copy")), other)
            second = Machine(peak, stop=j + 1)
            assert second.reading(("copy", "delete")) == run.reading()
            assert inspect(second, b, j, hidden)["max_per_rank"] == b ** (j - 1)
    return data


FIRST = lam("choose discard", "choose")
J = lam("cat", app("cat", OMEGA, I))


def cell(a, d):
    return lam("select", app("select", a, d, FIRST))


def selector(g, d, catalog=J):
    return lam("val tail pick", app("pick", app(g, d), catalog))


def stream(catalog):
    q0 = selector(I, "val", catalog)
    g1 = app("grow", I)
    q1 = selector(g1, app("tail", "old"), catalog)
    # No rank trials in this test. A tail carries q and g as actual operands.
    step = lam("rec old grow param", cell(app("param", "old"),
               app("rec", "rec", q1, g1, "param")))
    return lam("input", cell(I, app(step, step, q0, I, "input")))


def at(j, catalog=J):
    g = I
    q = selector(I, "val", catalog)
    for _ in range(j):
        g = app(g, I)
        q = selector(g, app("tail", q), catalog)
    return q, g


def iterate(f, n, t):
    for _ in range(n):
        t = app(f, t)
    return t


def stack_tests():
    rows = []
    for j in (0, 1, 3, 7, 15):
        wanted, g = at(j)
        growth = Machine(app(g, "end"))
        ranks = Counter(x.rank for x in growth.bindings.values())
        assert sorted(ranks) == list(range(j + 1)) and max(ranks.values()) == 1
        for n in (1, 2, 4):
            f = stream(J)
            assert expose(app(iterate(f, n, "seed"), at(n + j)[0])) == ("seed", [wanted])
            assert expose(app(iterate(f, j, "seed"), wanted)) == ("seed", [at(0)[0]])
        # Dereferencing a catalogue now stops with an unexpected rigid name.
        # Check the full replay on a literal fixed point.
        f = stream("result")
        half = lam("delta", app(f, app("delta", "delta")))
        run = Machine(app(half, half, at(j, "result")[0], "end"))
        assert not run.sites("cat") and run.events[-1][2] == "end"
        # The displayed other field really is present before choosing FIRST.
        opened = replace(wanted[2][2][2], "pick", "seed")
        h, fields = expose(opened)
        assert h == "seed" and len(fields) == 2 and fields[1] == J
        rows.append({"j": j, "fixed_visits": len(run.events), "rank_width": max(ranks.values()),
                     "spine_pops": len(growth.bindings), "peak": max(v[1] for v in growth.events)})
    return rows



def five(k):
    """Replay both literal five-contraction projections of returning-supplies §6."""
    def ident(name):
        return lam(name, name)

    def left(head, n):
        return app(head, *([I] * n))

    def cells(p, q, trim=None):
        middle = app(*[ident(f"center{r}") for r in range(int(trim is not None), k)])
        pieces = ([] if trim == "pre" else [ident("pre")])
        pieces += [left(p, r) for r in range(k - 2)] + [middle]
        pieces += [left(q, r) for r in reversed(range(k - 2))]
        if trim != "post":
            pieces.append(ident("post"))
        row = "held"
        for a in reversed(pieces):
            row = app(a, row)
        return row

    def run(body):
        return Machine(app(lam("held", body), ident("outside"), I, "end"))

    def alpha(t):
        if isinstance(t, str):
            return t
        if t[0] == "L" and t[1] == t[2]:
            return I
        return t[0], alpha(t[1]), alpha(t[2])

    p, q = app(ident("shortP"), I), app(ident("shortQ"), I)
    source = run(app(lam("p q", cells("p", "q")), p, q))
    central = f"center{k - 1}"
    at, = source.sites(central)
    bz, = source.sites("outside")
    assert at in source.bindings[bz].frame.result and source.bindings[at].rank >= k - 1
    arms = []
    for trim, a, b, op in (("pre", I, q, "shortP"), ("post", p, I, "shortQ")):
        # Three identity steps in the binder body/operands. Then supply p and q.
        row = replace(replace(cells("p", "q", trim), "p", a), "q", b)
        t = run(row)
        assert source.reading(("p", "q", trim, op, "center0")) == t.reading()
        c, = t.sites(central)
        r, = t.sites("outside")
        assert c in t.bindings[r].frame.result
        arms.append((alpha(row), r, c))
    assert arms[0][:2] == arms[1][:2] and arms[0][2] < arms[1][2]
    return {"k": k, "rank": source.bindings[at].rank, "common_recipient": arms[0][1],
            "first": arms[0][2], "second": arms[1][2]}


if __name__ == "__main__":
    print(json.dumps({"five": [five(k) for k in (4, 8, 16, 32)], "gate": word_tests(), "consulted": stack_tests()}, sort_keys=True,
                     indent=2))
