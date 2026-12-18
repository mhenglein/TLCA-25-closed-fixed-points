"""Exact finite controls on the parallel unfolding and a self-referential list.
Python 3.12. Syntax is interned, counts are on the expanded de Bruijn tree.
"""
from collections import Counter
from functools import cache
import json
import sys

sys.setrecursionlimit(10000)
data = []


@cache
def node(k, u, v=0):
    t = len(data)
    data.append((k, u, v))
    return t


def bound(i):
    return node("b", i)


def free(a):
    return node("f", a)


def term(t):
    return free(t) if isinstance(t, str) else t


def ap(x, *args):
    x = term(x)
    for a in args:
        x = node("@", x, term(a))
    return x


def abs_(t):
    return node("L", t)


def lam(names, t):
    t = term(t)
    for a in reversed(names.split()):
        t = abs_(close(t, a))
    return t


@cache
def close(t, a, d=0):
    if not amount(t, a):
        return t
    k, l, r = data[t]
    if k == "L":
        return abs_(close(l, a, d+1))
    if k == "@":
        return ap(close(l, a, d), close(r, a, d))
    if k == "f" and l == a:
        return bound(d)
    return t


@cache
def shift(t, inc, d=0):
    if inc == 0 or loose(t) <= d:
        return t
    k, l, r = data[t]
    if k == "L":
        return abs_(shift(l, inc, d+1))
    if k == "@":
        return ap(shift(l, inc, d), shift(r, inc, d))
    return bound(l+inc) if k == "b" and l >= d else t


@cache
def inst(t, x, d=0):
    if loose(t) <= d:
        return t
    k, l, r = data[t]
    if k == "L":
        return abs_(inst(l, x, d+1))
    if k == "@":
        return ap(inst(l, x, d), inst(r, x, d))
    if k == "b" and l == d:
        return shift(x, d)
    return bound(l-1) if k == "b" and l > d else t


@cache
def loose(t):
    k, l, r = data[t]
    if k == "L":
        return max(0, loose(l)-1)
    if k == "@":
        return max(loose(l), loose(r))
    return l+1 if k == "b" else 0


def scoped(t):
    return loose(t) == 0


@cache
def put(t, a, x):
    # Replacements have no dangling bound variables, free names are allowed.
    assert scoped(x)
    k, l, r = data[t]
    if k == "L":
        return abs_(put(l, a, x))
    if k == "@":
        return ap(put(l, a, x), put(r, a, x))
    return x if k == "f" and l == a else t


@cache
def amount(t, a=None):
    k, l, r = data[t]
    count = int(a is None or (k == "f" and l == a))
    if k == "L":
        count += amount(l, a)
    if k == "@":
        count += amount(l, a)+amount(r, a)
    return count


@cache
def head(t):
    k, l, r = data[t]
    assert k == "@"
    return inst(data[l][1], r) if data[l][0] == "L" else ap(head(l), r)


def repeated(t, n):
    for _ in range(n):
        t = head(t)
    return t


def reach(t, target):
    for i in range(20000):
        if t == target:
            return i
        t = head(t)
    raise AssertionError("head budget exhausted")


@cache
def full(t):
    k, l, r = data[t]
    if k == "L":
        return abs_(full(l))
    if k == "@":
        if data[l][0] == "L":
            return inst(full(data[l][1]), full(r))
        return ap(full(l), full(r))
    return t


I = lam("x", "x")
K = lam("x y", "x")
KR = lam("x y", "y")
STOP = lam("x y", ap("x", KR))
OMEGA = ap(lam("x", ap("x", "x")), lam("x", ap("x", "x")))
B0 = ap(OMEGA, lam("r x", "x"))
B1 = ap(OMEGA, lam("r x", ap("r", "x")))


def numeral(n):
    q = lam("z s", "z")
    for _ in range(n):
        q = lam("z s", ap("s", q))
    return q


def pair(u, v):
    return lam("r", ap("r", u, v))


def old(x):
    return pair(numeral(0), x)


DEFAULT = pair(numeral(2), I)


def leaf(x):
    return pair(numeral(3), pair(numeral(9), x))


def axis(t):
    return lam("h", ap(t, "h", I))


def printer(t, args):
    v = I
    for a in reversed(args):
        v = lam("u", ap("u", pair(v, a), K))
    return ap(t, lam("x", v), STOP)


def seed(row):
    d = lam("d", put(row, "X", ap("d", "d")))
    return ap(d, d)


def iteration(row, n, x):
    for _ in range(n):
        x = put(row, "X", x)
    return x


T0 = lam("h", ap("h", I))


def instr(g):
    p = ap(g, g, DEFAULT)
    u = seed(ap(g, g, old("X")))
    return [old(p), old(u), DEFAULT, DEFAULT], [old(u), leaf(B0), old(p), old(u)]


def gens(g):
    left, right = instr(g)
    s = axis("t")
    u = ap("b", "f", "b", s)
    x = ap("a", printer("t", left))
    y = ap("a", printer("t", right))
    f = lam("f b t y v", ap("f", "f", "b", "t", x,
                            ap("f", "f", "b", s, "y", u, "v")))
    b = lam("f b t", ap("f", "f", "b", s, y, u, ap("b", "f", "b", "t")))
    return f, b


def end(g, t):
    f, b = gens(g)
    return ap(b, f, b, t)


def place(g, t, x, tail):
    f, b = gens(g)
    return ap(f, f, b, t, ap("a", x), tail)


AA = lam("g m a", place("g", T0, "m", end("g", T0)))


def lab(x):
    return ap(AA, AA, x)


P = lab(old("X"))
U = seed(P)
CENTER = lab(DEFAULT)


def body(x):
    step = repeated(lab(x), 2)
    assert step == lam("a", place(AA, T0, x, end(AA, T0)))
    return inst(data[step][1], free("a"))


def block(t, x, y):
    u = axis(t)
    return place(AA, t, x, ap(place(AA, u, y, end(AA, u)), end(AA, t)))


def fronts(t, x):
    left, _ = instr(AA)
    before = place(AA, t, x, end(AA, t))
    call = printer(t, left)
    assert repeated(before, 5) == block(t, call, x)
    z = left[0 if t == T0 else 1]
    return block(t, z, x), 5+reach(call, z)


def backs(t, x):
    _, right = instr(AA)
    u = axis(t)
    call = printer(t, right)
    installed = ap(place(AA, u, call, end(AA, u)), end(AA, t))
    assert repeated(end(AA, t), 3) == installed
    val = right[0 if t == T0 else 1]
    return block(t, x, val), 3+reach(call, val)


def frame(x, y):
    return lam("a", block(T0, old(x), old(y)))


def bottom(bit):
    t = axis(T0)
    return lam("a", place(AA, T0, old(CENTER), ap(block(t, old(U), leaf(bit)), end(AA, T0))))


def lower():
    # This finite positive control deliberately uses self-application
    # directly instead of compiling a general normal enumerator. It is
    # evidence for the two forward paths only, never for separation.
    c = Counter()
    assert scoped(AA) and amount(AA, "g") == 0
    x, y = free("X"), free("Y")
    assert head(U) == put(P, "X", U)
    assert body(old(x)) == place(AA, T0, old(x), end(AA, T0))
    l, t = backs(T0, old(x))
    r, _ = fronts(T0, old(y))
    assert lam("a", l) == frame(x, U)
    assert lam("a", r) == frame(CENTER, y)
    assert amount(frame(x, y), "X") == amount(frame(x, y), "Y") == 1
    assert scoped(frame(x, y))
    # One edit at a keyed leaf. Expand the old path to level 1 and use
    # opposite choices of block. Check both literal endpoints.
    root, t0 = fronts(T0, old(U))
    other, _ = fronts(T0, leaf(B1))
    for first, packet, move, bit in ((root, old(U), backs, B0), (other, leaf(B1), fronts, B1)):
        child, ticks = move(axis(T0), packet)
        assert first == block(T0, old(CENTER), packet)
        target = place(AA, T0, old(CENTER), ap(child, end(AA, T0)))
        assert lam("a", target) == bottom(bit)
        if bit == B0:
            c["initial"] = 1+2+t0+ticks
    c["increment"] = 2+t
    p = bottom(free("edit"))
    time, depth, out = c["initial"], 0, []
    for k in range(6):
        assert amount(p, "edit") == 1 and scoped(p)
        m, after = put(p, "edit", B0), put(p, "edit", B1)
        assert m != after
        out.append([k, time, depth, amount(m)])
        if k == 5:
            break
        s = time+c["increment"]
        row = frame(x, m)
        # The exact s-round development for this new row is checked in
        # Lean for all templates. Check the position, sizes and recurrence.
        layer = frame(seed(row), p)
        p = iteration(row, s-1, layer)
        assert put(p, "edit", B0) == iteration(row, s, seed(row))
        assert put(p, "edit", B1) == iteration(row, s-1, frame(seed(row), after))
        time, depth = s, depth+s
    return dict(steps=c, columns=["turn", "rounds", "depth", "syntax_size"], samples=out)


# Closed accumulator tests, using a mock normal layer with the same binder.
HALF = lam("s f", ap("f", ap("s", "s", "f")))
THETA = ap(HALF, HALF)
Q = lam("e z a", ap("a", ap("e", old("z"))))


def layer(u):
    return lam("a", ap("a", old(u)))


def loop(n, x, update, finish):
    body_ = lam("rec ct val cont", ap("ct", ap("cont", "val"),
                lam("pre", ap("rec", "pre", update(free("val")), "cont"))))
    return ap(THETA, body_, ap(I, numeral(n)), x, finish)


def stack(k):
    a = I
    for _ in range(k):
        a = lam("z", ap(a, "z", I))
    return a


def guard(k, v):
    w = ap("h", "s", *([I]*k), "s", "v", "h")
    piece = lam("s v h", ap("h", Q, I, w))
    for _ in range(k):
        piece = abs_(piece)
    return ap(I, piece, *([I]*k), piece, v, I), piece


def guarded(k, v, c):
    # The mock interpreter on the tag is I and is kept untouched.
    delay = lam("s v h", ap("h", Q, I, ap("A", ap("h", "s"), "s", "v", "h")))
    final = lam("P g ignored", old(ap("A", ap("g", I, "P"), "P", ap(I, v), I)))
    form = loop(k, I, lambda a: lam("z", ap(a, "z", I)),
                lam("A", loop(k, delay, lambda y: lam("z", y), final)))
    text = ap(form, I, OMEGA)
    acc = stack(k)
    core = lam("s v h", ap("h", Q, I, ap(acc, ap("h", "s"), "s", "v", "h")))
    for _ in range(k):
        core = abs_(core)
    expected = old(ap(acc, ap(I, I, core), core, ap(I, v), I))
    steps = reach(text, expected)
    c["longest_first_binder"] = max(c["longest_first_binder"], steps)
    # The flattening and final application are separate parallel choices.
    assert full(acc) == lam("x", ap("x", *([I]*k)))
    _, piece = guard(k, ap(I, v))
    assert full(full(core)) == piece
    first = ap(full(acc), ap(I, piece), piece, ap(I, v), I)
    lit, _ = guard(k, ap(I, v))
    assert head(first) == lit
    # Before release the outermost operand is I. Afterwards it is the
    # recursive call, which reaches an abstraction even on this tag.
    t = lit
    for j in range(k+4):
        assert data[t][0] == "@" and data[t][2] == I
        t = head(t)
        c["pending"] += 1
    assert t == ap(I, Q, I, lit)
    for _ in range(3):
        assert data[t][0] == "@" and data[t][2] == lit
        t = head(t)
        c["after_release"] += 1
    assert t == lam("a", ap("a", ap(I, old(lit))))
    c["guarded"] += 1


def compose(n):
    c = lam("u w a", ap("a", ap(I, old(ap("u", "w")))))
    for _ in range(n-1):
        c = lam("u w z", ap(c, ap("u", "z"), "w"))
    return lam("x", ap(c, "x", "x"))


def rotation(n, c):
    base = lam("u w a", ap("a", ap(I, old(ap("u", "w")))))
    nxt = lambda a: lam("u w z", ap(a, ap("u", "z"), "w"))
    copies = loop(n, free("d"), lambda a: ap(a, "d"), lam("q ignored", old("q")))
    end_ = lam("c", ap(lam("d", copies), lam("x", ap("c", "x", "x"))))
    raw = ap(loop(n-1, base, nxt, end_), OMEGA)
    d = compose(n)
    first = ap(d, *([d]*n))
    steps = reach(raw, old(first))
    c["longest_first_binder"] = max(c["longest_first_binder"], steps)
    names = ["x"+str(i) for i in range(n)]
    expected = lam(" ".join(names), layer(ap(*names, names[0])))
    plain = full(full(d))
    assert plain == expected
    lit = ap(plain, *([plain]*n))
    assert repeated(lit, n) == layer(lit)
    # Label each copy. The next row drops its first element and
    # duplicates the second at the far right.
    def tag(i):
        return lam(" ".join(names), ap("port"+str(i), ap(*names, names[0])))
    copies = list(range(n+1))
    states = set()
    for i in range(n+1):
        r = repeated(ap(*(tag(j) for j in copies)), n)
        copies = copies[1:]+[copies[1]]
        assert r == ap("port"+str(i), ap(*(tag(j) for j in copies)))
        states.add(i)
        c["visited"] += 1
    assert states == set(range(n+1))
    c["rotations"] += 1


def assembler():
    c = Counter()
    for n in (1, 2, 3, 4, 7, 10, 16, 25, 40):
        rotation(n, c)
        for v in (I, ap(OMEGA, B0)):
            guarded(n-1, v, c)
    return c


if __name__ == "__main__":
    print(json.dumps(dict(assembly=assembler(), switch=lower()), sort_keys=True, indent=2))
