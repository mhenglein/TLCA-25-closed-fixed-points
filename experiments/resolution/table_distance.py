"""Direct checks for the stream and iteration in distance.md, Python 3.12.

The controller has two possible answers, including a nonnormal one.
The list parameters in the iteration test are free, so a hidden copy
of the stream or the iterator cannot be silently changed.
"""

from heights import (A, E, I, J, K, L, OMEGA, app, bind, box, code, counts,
                     guard, normalize, numeral, restore, step, translate)
from walk_words import kind, positions, redexes

START = bind("f z", app("z", K, K))
TAIL = bind("s", app("s", K, K, J))


def successor(t):
    return bind("f z", ("f", app(t, "f", "z")))


def index(i):
    t = START
    for _ in range(i):
        t = successor(t)
    return t


def head(s):
    return app(s, K, K, K)


def increment(n):
    return bind("e c", app("c", K, K, box(n)))


def raw(controller, n):
    body = app(translate(controller), box(n), box(A), box(L))
    return (bind("i", body), E)


def builder(controller):
    rest = box(app("d", "d", increment("n")))
    return bind("d n h", app("h", raw(controller, "n"), rest))


def stream(d, i):
    return box(app(d, d, translate(numeral(i))))


def cell(x, t):
    return box(bind("h", app("h", x, t)))


def lookup(t, table):
    return head(app(t, TAIL, box(table)))


def front(t, l, table):
    return app(t, l, box(box(lookup(t, table))), K, K)


def field(l, table, x):
    # The entire list here has real recursive argument lists.
    f, g, t, y, z, a = "f", "g", "t", "y", "z", "a"
    s = successor(t)
    child = app(f, f, g, s, y, app(g, f, g, s))
    h = bind("f g t y z", app(
        f, f, g, t, (a, front(t, l, table)), (child, z)))
    k = bind("f g t", app(
        f, f, g, s, (a, head(table)), app(g, f, g, s), app(g, f, g, t)))
    tail = app(k, h, k, START)
    return (OMEGA, bind("a", app(h, h, k, START, (a, x), tail)))


def iterate(l, table):
    return bind("p", box(field(l, table, app("p", K, K))))


def supply_two(t, name):
    return step(step(t, "0", name), "", name)


def remove_box(t):
    return supply_two(app(t, K, K), "unbox")


def call_index(t, f, start, n):
    """Apply the unnormalized index. Never simplify an unapplied successor."""
    value = supply_two(app(t, f, box(start)), "index")
    if n == 0:
        assert value == app(box(start), K, K)
        return supply_two(value, "index")
    assert value == (f, app(index(n - 1), f, box(start)))
    return (f, call_index(index(n - 1), f, start, n - 1))


def unpack(s, ctrl, d, i):
    """Expose the next cell if needed, even inside a previously worked tail."""
    t = remove_box(s)
    if kind(t) == "l":
        return t
    assert t == app(d, d, translate(numeral(i)))
    t = supply_two(t, "cell")
    assert t == bind("h", app("h", raw(ctrl, translate(numeral(i))), stream(d, i + 1)))
    return t


def select(t, choice):
    r = step((t, choice), "", "select")
    return supply_two(r, "select")


def check_read(ctrl, d, prefix, table, i, expected):
    chain = call_index(index(i), TAIL, table, i)
    assert lookup(index(i), table) == head(app(index(i), TAIL, box(table)))
    trace = []
    for _ in range(i):
        assert chain[0] == TAIL
        trace.append(chain[0])
        chain = chain[1]
    assert chain == table
    for j, tail in enumerate(reversed(trace)):
        fun = step((tail, chain), "", "tail")
        assert fun == app(chain, K, K, J)
        chain = select(unpack(chain, ctrl, d, j), J)
    t = select(unpack(chain, ctrl, d, i), K)
    if i < len(prefix):
        assert t == prefix[i]
    else:
        assert t == raw(ctrl, translate(numeral(i)))
        code_head = normalize(t[0], "controller")
        assert code_head == bind("i", guard(expected, "i"))
        out = step((code_head, t[1]), "", "restore")
        assert restore(out, expected, "restore") == expected


def check_iteration():
    d = bind("d", iterate(("d", "d"), "table"))
    l = step((d, d), "", "prepare")
    assert l == iterate((d, d), "table")
    l = iterate("previous", "table")
    for n in range(6):
        old = lookup(index(n), "prepared")
        chain = call_index(index(n), l, box(old), n)
        assert front(index(n), l, "prepared") == app(index(n), l, box(box(old)), K, K)
        value = box(old)
        for _ in range(n):
            assert chain[0] == l
            chain = chain[1]
            applied = step((l, value), "", "field")
            # Find the one actual old expression below its binders.
            target = app(value, K, K)
            sites = [p for p, u in positions(applied) if u == target]
            assert len(sites) == 1
            r = sites[0]
            applied = step(step(applied, r + "0", "field"), r, "field")
            value = box(field("previous", "table", remove_box(value)))
            assert applied == value
        assert chain == box(old)
        out = remove_box(value)
        target = old
        for _ in range(n):
            target = field("previous", "table", target)
        assert out == target


def controls():
    small, large = (I, OMEGA), OMEGA
    ctrl = bind("n", app("n", code(small), bind("m", code(large))))
    assert not redexes(ctrl)
    d = builder(ctrl)
    reads = 0
    for k in range(5):
        table = stream(d, k)
        prefix = [("prepared", str(i)) for i in range(k)]
        for x in reversed(prefix):
            table = cell(x, table)
        for i in range(6):
            check_read(ctrl, d, prefix, table, i, small if i == 0 else large)
            reads += 1
    check_iteration()
    print("PASS", reads, "lookups, six depths,", dict(sorted(counts.items())))


if __name__ == "__main__":
    controls()
