"""Test the literal terms and projected paths of notes/resolution/return-machines.md.

Python 3.12 without -O. No input, random choices or outside dependencies.
A finite test, including a small receiver in place of the listing program.
Terms are interned for sharing. Addresses still refer to the unshared tree.
"""

from functools import cache
from itertools import count


# De Bruijn terms. A negative variable is a temporary free name for assembly.
nodes = []


@cache
def term(*node):
    nodes.append(node)
    return len(nodes) - 1


def var(i):
    return term("v", i)


def app(x, *args):
    for y in args:
        x = term("a", x, y)
    return x


names = count(-1, -1)


@cache
def scope(x):
    """Minimum enclosing binder count and set of temporary names."""
    match nodes[x]:
        case ("v", i):
            return (i+1, frozenset()) if i >= 0 else (0, frozenset([i]))
        case ("l", b):
            n, fv = scope(b)
            return max(0, n-1), fv
        case ("a", f, y):
            n, fv = scope(f)
            m, gv = scope(y)
            return max(n, m), fv | gv


def children(x, fn):
    match nodes[x]:
        case ("l", b):
            return term("l", fn(b, 1))
        case ("a", f, z):
            return app(fn(f, 0), fn(z, 0))
    raise ValueError("variable")


@cache
def close(x, name, depth):
    if name not in scope(x)[1]:
        return x
    if x == var(name):
        return var(depth)
    return children(x, lambda y, k: close(y, name, depth+k))


def lam(fn):
    ns = [next(names) for _ in range(fn.__code__.co_argcount)]
    x = fn(*(var(n) for n in ns))
    for n in reversed(ns):
        x = term("l", close(x, n, 0))
    return x


@cache
def lift(x, n, d=0):
    if n == 0 or scope(x)[0] <= d:
        return x
    if nodes[x][0] == "v":
        return var(nodes[x][1]+n)
    return children(x, lambda y, k: lift(y, n, d+k))


@cache
def sub(x, z, d=0):
    if scope(x)[0] <= d:
        return x
    if nodes[x][0] == "v":
        i = nodes[x][1]
        return lift(z, d) if i == d else var(i-1)
    return children(x, lambda y, k: sub(y, z, d+k))


def get(x, pos):
    for p in pos:
        assert nodes[x][0] != "v"
        x = nodes[x][p]
    return x


def redex(x):
    return nodes[x][0] == "a" and nodes[nodes[x][1]][0] == "l"


def step(x, pos):
    if not pos:
        assert redex(x)
        _, f, z = nodes[x]
        return sub(nodes[f][1], z)
    ys = list(nodes[x])
    ys[pos[0]] = step(ys[pos[0]], pos[1:])
    return term(*ys)


def head(x):
    pos = ()
    while not redex(x):
        assert nodes[x][0] == "a", ("stuck", nodes[x])
        x = nodes[x][1]
        pos += (1,)
    return pos


def prefix(x, stop, limit=5000):
    """The actual weak head path. Test for stopping before taking a step."""
    path = []
    while not stop(x):
        assert len(path) < limit
        p = head(x)
        path.append([p])
        x = step(x, p)
    return x, path


def witness(x, y, pos=(), fuel=200):
    """Build the open initial join by reducing towards its specified target."""
    if x == y:
        return []
    assert fuel > 0
    if nodes[x][0] == nodes[y][0] == "l":
        return witness(nodes[x][1], nodes[y][1], pos+(1,), fuel-1)
    if nodes[x][0] == nodes[y][0] == "a":
        if nodes[x][1] == nodes[y][1]:
            return witness(nodes[x][2], nodes[y][2], pos+(2,), fuel-1)
        if not redex(x):
            f = x
            while nodes[f][0] == "a":
                f = nodes[f][1]
            if nodes[f][0] == "v":
                return sum((witness(nodes[x][i], nodes[y][i], pos+(i,), fuel-1)
                            for i in (1, 2)), [])
    p = head(x)
    return [[pos+p]] + witness(step(x, p), y, pos, fuel-1)


# Each parallel step below consists of disjoint contractions. In a rectangle
# follow every surviving copy, including copies below newly formed binders.
@cache
def uses(x, d=0):
    if scope(x)[0] <= d:
        return ()
    match nodes[x]:
        case ("v", i):
            return ((),) if i == d else ()
        case ("l", b):
            return tuple((1,)+p for p in uses(b, d+1))
        case ("a", f, z):
            return tuple((i,)+p for i, t in [(1, f), (2, z)] for p in uses(t, d))


def move(p, ps):
    """Residual addresses of a redex root or a variable occurrence."""
    for q, copies in ps.items():
        if p[:len(q)] != q:
            continue
        tail = p[len(q):]
        if tail[:2] == (1, 1):
            return [q+tail[2:]]
        if tail[:1] == (2,):
            return [q+h+tail[1:] for h in copies]
        assert not tail
        return []
    return [p]


def residual(a, b):
    """Carry the root and all binding incidences, ignoring the other syntax."""
    out = {}
    if not b or not a:
        return a
    for p, bound in a.items():
        targets = move(p, b)
        if targets == [p] and any(q[:len(p)+2] == p+(1, 1) for q in b):
            # Contractions within the body can copy or erase bound occurrences.
            bound = tuple(sorted(t[len(p)+2:] for u in bound
                                 for t in move(p+(1, 1)+u, b)))
        # A redex transported in a body through an outer substitution
        # binds no new occurrences, by capture avoidance.
        for t in targets:
            assert t not in out
            out[t] = bound
    disjoint(out)
    return out


def disjoint(ps):
    """Stop even on an overlapping intermediate round in a rectangle."""
    ordered = sorted(ps)
    for p, q in zip(ordered, ordered[1:]):
        assert q[:len(p)] != p


def develop(x, ps):
    disjoint(ps)
    for p in ps:
        x = step(x, p)
    return x


def follow(x, path):
    for ps in path:
        x = develop(x, ps)
    return x


def under(pos, path):
    return [[pos+p for p in ps] for ps in path]


def annotate(x, path):
    out = []
    for ps in path:
        out.append({p: uses(get(x, p+(1, 1))) for p in ps})
        x = develop(x, ps)
    return x, out


def project(x, a, b):
    """Project using binding positions, then replay both complete paths."""
    xa, a = annotate(x, a)
    xb, b = annotate(x, b)
    across = []
    for ps in a:
        side = []
        for qs in b:
            side.append(residual(qs, ps))
            ps = residual(ps, qs)
        across.append(ps)
        b = side
    end_a, check_a = annotate(xb, across)
    end_b, check_b = annotate(xa, b)
    assert end_a == end_b and check_a == across and check_b == b
    return [list(ps) for ps in across], [list(ps) for ps in b]


I = lam(lambda x: x)
delta = lam(lambda x: app(x, x))
omega = app(delta, delta)


def pack(*xs):
    return lam(lambda h: app(h, *xs))


def selector(n, i):
    assert 0 <= i < n
    x = var(n-1-i)
    for _ in range(n):
        x = term("l", x)
    return x


def projection(n, i):
    return lam(lambda x: app(x, selector(n, i)))


def box(x):
    return pack(x, I)


def receive(m, y):
    return app(omega, m, pack(m, y), I)


OLD = (1, 2, 1, 2)  # y inside receive
KEY = (1, 1, 2)     # the exterior occurrence of m


class Machine:
    """Table indexed by q. A row is (swap destination, (next, prefix), ...)."""

    def __init__(self, rows):
        self.rows = rows
        self.alphabet = range(len(rows[0])-1)
        self.states = range(len(rows))
        self.halt = len(rows)-1
        self.codes = [selector(len(rows), q) for q in self.states]
        self.ctrl = [projection(len(rows), q) for q in self.states]
        self.empty = selector(len(self.alphabet)+1, 0)
        self.proj = [projection(len(self.alphabet)+1, i) for i in range(len(rows[0]))]
        self.root = self.proj[0]

        def interpreter(d, q, y, z):
            def branch(i):
                if i == self.halt:
                    return lam(lambda w, v: I)
                def cases(w, v):
                    swap, *actions = rows[i]
                    def act(j, u):
                        return lam(lambda t: self.call(d, j, t, self.word(u, v)))
                    return app(w, self.call(d, swap, v, self.empty),
                               *(act(j, u) for j, u in actions))
                return lam(cases)
            return app(q, *map(branch, self.states), y, z)

        def grow(d, h):
            def descend(a):
                return app(d, d, lam(lambda t: app(h, self.word((a,), t))))
            return pack(app(h, self.empty), *map(descend, self.alphabet))

        self.L = lam(interpreter)
        self.J = lam(grow)
        self.x0 = pack(*map(self.initial, self.states))
        self.G = lam(lambda x: pack(*(self.next_component(x, q) for q in self.states)))
        self.join = pack(*map(self.common, self.states))
        for t in (self.L, self.J, self.x0, self.G, self.join):
            assert scope(t) == (0, set())

    def advance(self, q, w, v):
        row = self.rows[q]
        if not w:
            return row[0], v, ()
        j, prefix_word = row[1+w[0]]
        return j, w[1:], prefix_word+v

    def word(self, letters, tail=None):
        x = self.empty if tail is None else tail
        k = len(self.alphabet)
        for a in reversed(letters):
            assert a in self.alphabet
            x = app(var(k-1-a), lift(x, k+1))
            for _ in range(k+1):
                x = term("l", x)
        return x

    def call(self, d, q, w, v):
        return I if q == self.halt else app(d, d, self.codes[q], w, v)

    def marker(self, q, w, v):
        return self.call(self.L, q, self.word(w), self.word(v))

    def tree(self, fn):
        return app(self.J, self.J, lam(fn))

    def initial(self, q):
        def row(g):
            return self.tree(lambda w: app(g, self.tree(
                lambda v: box(self.call(self.L, q, w, v)))))
        return lam(row)

    def next_component(self, x, q):
        swap, *actions = self.rows[q]
        def component(g):
            def desc(j, u):
                return app(self.ctrl[j], x, lam(lambda r: app(g, self.down(u, r))))
            return pack(app(g, app(self.ctrl[swap], x, self.root)),
                        *(desc(j, u) for j, u in actions))
        return lam(component)

    def down(self, u, x):
        for a in u:
            x = app(self.proj[a+1], x)
        return x

    def common(self, q):
        swap, *actions = self.rows[q]
        def component(g):
            def child(j, u):
                return self.tree(lambda t: app(g, self.tree(
                    lambda v: box(self.call(self.L, j, t, self.word(u, v))))))
            return pack(app(g, self.tree(
                lambda v: box(self.call(self.L, swap, v, self.empty)))),
                *(child(j, u) for j, u in actions))
        return lam(component)

    def driver(self, q, w, receiver):
        def driver(d, x):
            query = app(self.root, self.down(w, app(self.ctrl[q], x, self.root)))
            return app(query, lam(lambda m, z: receiver(m, app(d, d, app(self.G, x)))))
        return lam(driver)


    def check(self, w0, steps, squares):
        """Compare a direct machine, raw reading and transported comparison."""
        left = witness(self.x0, self.join)
        right = witness(app(self.G, self.x0), self.join)
        assert follow(self.x0, left) == follow(app(self.G, self.x0), right) == self.join
        reader, writer = (self.driver(0, w0, rec) for rec in (pack, receive))
        config = 0, w0, ()
        x = self.x0
        u = app(writer, writer, x)
        printed = receive(self.marker(*config), app(writer, writer, app(self.G, x)))
        _, start = prefix(u, lambda z: z == printed)
        a = start + under(OLD+(2,), right)
        b = under((2,), left)
        assert follow(u, a) == receive(self.marker(*config), follow(u, b))
        visited = []
        cost = len(self.rows) + len(self.alphabet) + 8
        for n in range(steps):
            visited.append(config[0])
            m = self.marker(*config)
            nxt = self.advance(*config)
            # Take the specified number of steps even on a self-loop.
            shown = m
            length = 0 if config[0] == self.halt else cost - int(not config[1])
            for _ in range(length):
                shown = step(shown, head(shown))
            assert shown == self.marker(*nxt)

            # No receiver or marker reduction after reaching a binder.
            pair, _ = prefix(app(reader, reader, x), lambda z: nodes[z][0] == "l")
            x = app(self.G, x)
            assert pair == pack(m, app(reader, reader, x))

            if n >= squares:
                config = nxt
                continue

            # Carry this very comparison, without constructing a new one.
            endpoint, v = follow(u, a), follow(u, b)
            assert get(endpoint, KEY) == m and get(endpoint, OLD) == v
            assert endpoint == receive(m, v)
            across, other = project(u, a, b)
            assert follow(endpoint, other) == follow(v, across)
            for ps in other:
                assert all(OLD[:len(p)] != p for p in ps)
            inside = [[p[len(OLD):] for p in ps if p[:len(OLD)] == OLD]
                      for ps in other]
            assert follow(v, across) == receive(self.marker(*nxt), follow(v, inside))
            u, config, a, b = v, nxt, across, inside
        print(f"input {w0}, {squares} squares, budgets {len(a)}, {len(b)}, controls {visited}")


def doubling_bits(n):
    """Observe a fixed finite piece of each raw output for the §5 table."""
    one = Machine([(0, (0, (0, 0))), (1, (1, ()))])
    reader = one.driver(0, (0,), pack)
    u = app(reader, reader, one.x0)
    hits = []
    for i in range(n):
        pair, _ = prefix(u, lambda z: nodes[z][0] == "l")
        marker, u = get(pair, (1, 1, 2)), get(pair, (1, 2))
        # In L L q w v, descend to the body under both binders of w.
        if nodes[get(marker, (1, 2, 1, 1))][0] == "v":
            hits.append(i)
    return hits


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use Python without -O")
    # Non-palindromic prefixes, erasure, swapping and a transition to I.
    machine = Machine([
        (1, (1, (0, 1)), (0, ())),
        (0, (2, (1, 0)), (1, (0,))),
        (2, (2, ()), (2, ())),
    ])
    machine.check((0, 1), 12, 4)
    machine.check((1, 0, 0), 8, 3)
    # Reverse and double each sweep, with a state change at every swap.
    growing = Machine([
        (1, (0, (0, 0))),
        (0, (1, (0, 0))),
        (2, (2, ())),
    ])
    growing.check((0,), 22, 6)
    hits = doubling_bits(40)
    assert hits == [1, 4, 9, 18, 35]
    print(f"empty first word at {hits} in 40 observations")
