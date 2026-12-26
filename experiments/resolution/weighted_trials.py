"""Finite controls for weighted-trials.md and hidden-state.md.

Python 3.12 with assertions enabled. Use the actual finite field of
payments.py, including its generators, reducible key and last P.
There is no self-referential enumeration here.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import heights as h
import payments as p
from walk_words import kind, positions, redexes


# A labelled tree consists of (natural, index or free name or tuple of children).
def label(t, price=lambda _: 0, path=""):
    if isinstance(t, tuple):
        t = tuple(label(v, price, path + str(i)) for i, v in enumerate(t))
    return price(path), t


def erase(tree):
    _, t = tree
    return tuple(map(erase, t)) if isinstance(t, tuple) else t


def at(tree, path):
    for digit in path:
        tree = tree[1][int(digit)]
    return tree


def put(tree, path, other):
    if not path:
        return other
    w, t = tree
    return w, tuple(put(child, path[1:], other) if i == int(path[0]) else child
                    for i, child in enumerate(t))


def add(tree, cost):
    return tree[0] + cost, tree[1]


def variables(tree, action, depth=0):
    w, t = tree
    if isinstance(t, tuple):
        inner = depth + (len(t) == 1)
        return w, tuple(variables(child, action, inner) for child in t)
    return action(w, t, depth)


def beta(tree):
    w, ((b, (body,)), value) = tree

    def supply(v, x, depth):
        if not isinstance(x, int) or x < depth:
            return v, x
        if x > depth:
            return v, x - 1

        def shift(cost, y, d):
            return cost, y + depth if isinstance(y, int) and y >= d else y

        return add(variables(value, shift), v)

    return add(variables(body, supply), w + b + 1)


def parallel(tree, marked):
    def visit(node, path):
        w, t = node
        if isinstance(t, tuple):
            t = tuple(visit(child, path + str(i)) for i, child in enumerate(t))
        return beta((w, t)) if path in marked else (w, t)

    # Check every selection against the unweighted parallel relation.
    expected = p.round_at(erase(tree), marked)
    result = visit(tree, "")
    assert erase(result) == expected
    return result


def steps(tree, *paths):
    for path in paths:
        tree = parallel(tree, {path})
    return tree


def deficits(left, right):
    assert erase(left) == erase(right)
    out = []
    for path, node in positions(erase(left)):
        diff = at(right, path)[0] - at(left, path)[0]
        if diff > 0:
            out.append((path, kind(node), diff))
    return out


def only_path(term, subterm):
    [path] = [r for r, u in positions(term) if u == subterm]
    return path


def selector_control():
    """Open the old child even while two surrounding supplies are pending."""
    inner = "000001"
    assert p.at(p.B, inner) == p.M and not redexes(p.B)
    initial = label(p.P, lambda r: 1 + int("1" + r, 2) % 101)
    price = at(initial, "1" + inner)[0]
    assert at(initial, "0" + inner)[0] != price

    def start(tree):
        assert erase(tree) == p.P
        for _ in range(8):
            tree = parallel(tree, {p.head(erase(tree))})
        [old] = [r for r, t in positions(erase(tree)) if t == p.P and r != "1"]
        assert erase(at(tree, "1")) == p.P
        for side in "01":
            assert at(tree, old + side + inner)[0] == price
        return tree, old

    def finish(tree):
        for _ in range(2):
            tree = parallel(tree, {p.head(erase(tree))})
        guards = {r for r, t in positions(erase(tree)) if kind(t) == "a" and t[0] == h.I}
        return parallel(tree, guards)

    roots = [at(initial, "1")[0]]
    current = initial
    for _ in range(4):
        pending, old = start(current)
        current = at(pending, old)
        roots.append(at(current, "1")[0])
        done = finish(pending)
        assert erase(done) == p.field(0, p.P)
        assert [at(done, r) for r, u in positions(erase(done))
                if u == p.P and r != "1"] == [current]
    assert roots[0] != roots[1]
    pending, old = start(initial)
    child, _ = start(at(pending, old))
    shell = parallel(put(pending, old, child), {"1"})
    done = finish(put(shell, old, finish(child)))
    copies = [r for r, t in positions(erase(done)) if t == p.P]
    assert len(copies) >= 3
    assert all(at(done, r + "1" + inner)[0] == price for r in copies)
    print("M price", price, "right roots", roots, "mixed P sites", len(copies))


def free_step(tree):
    op, arg = erase(tree)
    assert h.two(op) or h.two(arg) or h.I in (op, arg)
    return parallel(tree, {""})


def finish_normal(tree):
    for _ in range(650):
        path = h.first(erase(tree))
        if path is None:
            return tree
        tree = put(tree, path, free_step(at(tree, path)))
    raise AssertionError("finite normalization control exhausted")


def restore(tree, syntax, index=None):
    if kind(syntax) == "x":
        assert erase(tree) == (index if syntax == "t" else syntax)
    elif kind(syntax) == "l":
        tree = put(tree, "0", restore(at(tree, "0"), syntax[0], index))
    else:
        tree = put(tree, "00", finish_normal(at(tree, "00")))
        assert erase(at(tree, "00")) == h.E
        for r in ("0", "", "00", "0", "10", "1"):
            tree = put(tree, r, free_step(at(tree, r)))
        for i, subterm in enumerate(syntax):
            tree = put(tree, str(i), restore(at(tree, str(i)), subterm, index))
    return tree


def packet_control():
    """The successor case ignores its predecessor before the latter is supplied."""
    x = h.bind("z", (h.I, "z"))

    def count(r):
        return 1 + len(r) % 2

    def wrap(t, r=""):
        if isinstance(t, tuple):
            t = tuple(wrap(child, r + str(i)) for i, child in enumerate(t))
        for _ in range(count(r)):
            t = h.app(h.box(t), h.K, h.K)
        return t

    def strip(tree, t, r=""):
        for _ in range(count(r)):
            tree = free_step(put(tree, "0", free_step(at(tree, "0"))))
        if isinstance(t, tuple):
            for i, part in enumerate(t):
                path = str(i)
                tree = put(tree, path, strip(at(tree, path), part, r + path))
        return tree

    output = h.pair(h.I, wrap(x))
    program, syntax = h.program(h.I, output)

    def decode(index):
        term = variables(label(program), lambda w, y, d: add(index, w) if y == "t" else (w, y))
        idx = erase(index)
        assert erase(term) == h.fill(program, "t", idx)
        unit = restore(term, syntax, idx)
        unit = put(unit, "0", finish_normal(at(unit, "0")))
        result = restore(free_step(unit), output)
        assert erase(result) == output
        child = strip(at(result, "01"), x)
        assert erase(child) == x
        assert all(at(child, r)[0] >= count(r) for r, _ in positions(x))
        return child

    pending = h.successor("p")
    full = h.successor(h.level(0))
    zero = decode(label(pending))
    assert zero == decode(label(full))
    high = decode(label(pending, lambda r: 2 + len(r) % 7))
    assert not deficits(high, zero)
    upper = steps(high, "0")
    lower = steps(label(x, lambda r: count(r) - 1), "0")
    assert erase(upper) == erase(lower) == h.I
    assert all(at(upper, r)[0] > at(lower, r)[0] for r, _ in positions(h.I))
    print("pending index, delivered weights", [at(zero, r)[0] for r, _ in positions(x)])


def state_control():
    # Intrinsic prices for D sigma D. The two paths develop the same
    # marked lambdas. The second repeatedly chooses every current redex.
    d = h.bind("m x", h.app("m", "x", (h.app("x", h.J, h.app("x", h.K, "x")),)))
    seed = h.app(d, h.J, d)
    assert not redexes(d)
    current = other = label(seed)
    prices = []
    for j in range(7):
        path = "0" * j
        state = at(current, path)
        assert erase(state) == seed
        state = steps(state, "0", "", "0", "", "010", "01", "010", "01")
        prices.append(state[0])
        current = put(current, path, state)
        for _ in range(24):
            if kind(erase(at(other, path))) == "l":
                break
            other = parallel(other, set(redexes(erase(other))))
        assert kind(erase(at(other, path))) == "l"
        assert at(other, path)[0] == prices[-1]
    assert prices == [4, 4, 8, 16, 32, 64, 128]
    print("leading lambda prices on both paths", prices)


def unit_controls():
    # Addresses of the old argument from literal insertion, checked
    # independently of the labelled substitution code above.
    slot = only_path(p.field(0, "old"), "old")
    def box(t):
        return h.bind("k", ("k", t))

    tail = only_path(box("tail"), "tail")
    deficit = {}
    for sort in ("x", "l", "a"):
        arg = h.bind("f", ("f", h.I)) if sort == "a" else h.I
        new = ("i", "i") if sort == "l" else h.bind("f", ("i", "f"))
        next_call = (h.app("x", "x", new),)
        d = h.bind("x i", ("i", (next_call,) if sort == "a" else next_call))
        seed = h.app(d, d, arg)
        assert not redexes(d)
        update = {"x": ["0", "", "", "010"], "l": ["0", "", "", "01"],
                  "a": ["0", "", "", "", "010"]}[sort]
        delta = []
        for e in range(1, 4):
            # The e new binder prices match the intrinsic emissions exactly.
            intrinsic = label(seed)
            for j in range(e):
                emitted = steps(at(intrinsic, "0" * j), *update)
                intrinsic = put(intrinsic, "0" * j, emitted)
            data = ("u", h.I)
            for _ in range(e):
                data = (data,)
            half = h.bind("s u", p.field(0, h.app("s", "s", box(data))))
            x = h.app(half, half, box(seed))
            start = label(x)
            first = "00" + slot + "1" + tail
            for side in ("00", "01"):
                for j in range(e):
                    r = side + first + "0" * j
                    assert kind(erase(at(start, r))) == "l"
                    start = put(start, r, add(at(start, r), at(intrinsic, "0" * j)[0]))
            here = slot + "1" + tail
            left = steps(start, "0", "", here + "0" * e, here + "0" * e)
            right = put(label(p.field(0, x)), slot, put(start, "1" + tail, intrinsic))
            path = here + "0" * e + "1" + ("" if sort == "l" else "0")
            amount = 2 ** e - 1 if sort == "l" else e
            assert deficits(left, right) == [(path, sort, amount)]
            for _ in range(3):
                left = put(label(p.field(0, erase(left))), slot, left)
                right = put(label(p.field(0, erase(right))), slot, right)
                path = slot + path
            assert deficits(left, right) == [(path, sort, amount)]
            delta.append(amount)
        deficit[sort] = delta
    print("one deficient node, even after three more fields", deficit)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    selector_control()
    packet_control()
    state_control()
    unit_controls()
