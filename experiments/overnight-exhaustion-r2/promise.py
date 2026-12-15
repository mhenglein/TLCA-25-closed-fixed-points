"""#152. Small deterministic checks of sections 9-15, using E001."""
from itertools import combinations, product
from pathlib import Path
import platform
from runpy import run_path

lib = run_path(str(Path(__file__).resolve().parents[1] / "fixed-descent/control.py"))
app, lam, lift, run, check = (lib[k] for k in ("app", "lam", "lift", "run", "check"))
I, K, O = lib["I"], lib["K"], lib["omega"]
calls = 0


def replay(term, *paths):
    global calls
    for path in paths:
        try:
            term = run(term, path)
        except KeyError as exc:
            raise RuntimeError("UNKNOWN: missing requested contraction") from exc
        calls += 1
    return term


def wrap(x):
    return lam(1, app(0, lift(x, 1)))


def constant(x):
    return lam(1, lift(x, 1))


def escape():
    # h and r may contain free variables. Join after one unfolding inside W.
    for h in (0, I, O, app(K, O)):
        for r in (1, I, O, app(O, K)):
            d = lam(2, app(lift(h, 2), wrap(app(1, 1, 0))))
            c = lam(1, wrap(app(lift(h, 1), 0)))
            b = wrap(app(d, d, r))
            middle = wrap(app(h, b))
            check(replay(b, (0, 1, 0), (0, 1)) == middle)
            check(replay(app(c, b), ()) == middle)
            if h == app(K, O):
                check(replay(middle, (0, 1, 0), (0, 1)) == wrap(O))


def connect():
    # Use a free w as well as the particular zero O in h(t) = (K (t w), t t).
    for w in (0, O):
        def g(t):
            return app(K, app(t, w))

        check(replay(app(g(w), app(w, w)), (0,), ()) == app(w, w))
        for c in (I, K, O):
            k = constant(c)
            check(replay(app(g(k), app(k, k)), (0,), (), ()) == c)
            check(replay(app(k, k), ()) == c)
        check(replay(app(g(I), app(I, I)), (0,), (), ()) == w)
        check(replay(app(I, I), ()) == I)


def transport():
    def image(t, x):
        return lam(1, app(lift(t, 1), app(0, lift(x, 1))))

    # λy p.y (s p) goes to λy p.y p at s = I, without eta.
    change = lam(3, app(1, app(2, 0)))
    check(replay(app(change, I), (), (0, 0, 1)) == lam(2, app(1, 0)))
    for f in (0, I, O, app(K, O)):
        h = lam(2, app(1, lam(1, app(1, app(lift(f, 3), 0)))))
        q = lam(1, wrap(app(lift(f, 1), app(0, I))))
        s = lam(2, app(1, app(lift(f, 2), 0)))
        check(replay(app(change, s), (), (0, 0, 1)) == h)
        for x in (1, I, O, app(O, K)):
            for t in (2, I, O, K, constant(I)):
                left = app(h, image(t, x))
                check(replay(left, (), (0,), (0, 1)) == image(t, app(f, x)))
            check(replay(image(I, x), (0,)) == wrap(x))
            check(replay(app(q, wrap(x)), (), (0, 1, 1), (0, 1, 1)) ==
                  wrap(app(f, x)))
            # K x fixed by H, while Q always wraps. The variable p remains.
            k = constant(x)
            check(replay(app(h, k), (), (0,)) == k)
            check(replay(app(q, k), (), (0, 1, 1)) == wrap(app(f, x)))
            check(replay(app(change, 0, k), (0,), (), (0,)) == k)
            check(replay(image(constant(I), x), (0,)) == constant(I))
    # A concrete failing equality with distinct normal forms. F = K I fixes I.
    q = lam(1, wrap(app(constant(I), app(0, I))))
    check(replay(app(q, constant(I)), (), (0, 1)) == wrap(I))
    check(wrap(I) != constant(I))
    check(not list(lib["steps"](wrap(I))) and not list(lib["steps"](constant(I))))


def swapping():
    def pair(u, v):
        return lam(1, app(0, lift(u, 1), lift(v, 1)))

    last = lam(2, 0)
    swap = lam(1, pair(app(0, last), app(0, K)))
    # The second spelling exposes an arbitrary unsolvable argument before erasing it.
    spelling = app(constant(swap), app(O, K))
    q = lam(5, app(2, 1))

    def encode(term, i):
        if isinstance(term, int):
            return term
        if len(term) == 1:
            return lam(1, encode(term[0], i + 1))
        return app(i, encode(term[0], i), encode(term[1], i))

    # Finish all ten spine contractions. Then contract precisely the
    # inserted identities. Ordinary normal order can erase a part of the
    # requested spelling before it has been restored.
    prefix = [(0,) * n for n in (3, 7, 6, 5, 4, 3, 3, 2, 1, 0)]

    def decode(t, path=()):
        if isinstance(t, int):
            return
        if len(t) == 1:
            yield from decode(t[0], path + (0,))
            return
        yield path + (0,)
        yield from decode(t[0], path + (0,))
        yield from decode(t[1], path + (1,))

    def transpose(z):
        project = [(), (0,), ()]
        return replay(app(swap, z), (),
                      *((0, 0, 1) + p for p in project),
                      *((0, 1) + p for p in project))

    for op in (swap, spelling):
        v = lam(4, encode(op, 3))
        check(not list(lib["steps"](v)))
        for tag in (I, K, last):
            u = lam(1, app(0, q, tag, v, I, app(0, 0)))
            p = app(u, u)
            check([s for s, _ in lib["steps"](p)] == [()])
            head = app(u, q, tag, v, I)
            check(replay(p, ()) == app(head, p))
            paths = prefix + list(decode(op))
            check(replay(head, *paths) == op)
            # Replay a single change of level, with a free argument.
            check(replay(app(head, app(op, 0)), *((0,) + p for p in paths)) ==
                  app(op, app(op, 0)))
            # Check copying, erasing and capture avoidance at a mixed site.
            dup = lam(2, app(0, 1, 1))
            check(replay(app(dup, p), ()) == pair(p, p))
            check(replay(app(dup, 0), ()) == pair(0, 0))
            check(replay(app(constant(I), p), ()) == I)

    alpha = lam(2, app(0, app(1, 1, 0)))
    for x, y in ((I, K), (0, 1), (I, O), (O, app(O, K))):
        first, second = pair(x, y), pair(y, x)
        check(transpose(first) == second and transpose(second) == first)
        check(replay(app(alpha, alpha, constant(y)), (0,), (), ()) == y)
    # A single swap is not the identity on all the pairs in C.
    check(pair(I, K) != pair(K, I))
    check(not list(lib["steps"](pair(I, K))) and not list(lib["steps"](pair(K, I))))
    # A nonconstant expression can have the required two equalities at a
    # closed substitution if openness is dropped. Application at I,I.
    check(replay(app(I, I), ()) == I and replay(app(I, K), ()) == K and I != K)


def missing_rows():
    # The abstract L and p only need the two selector laws in this test.
    # Test both open variables and closed values. O stands for a zero,
    # not for the program implementing the waiting construction.
    last = lam(2, 0)
    for code, tag in ((0, 1), (I, K), (O, app(O, I))):
        for a, u in ((2, 3), (O, I), (K, O)):
            for response, h, r in ((K, code, tag), (last, app(K, I), u)):
                t = app(K, response, a)
                for arg, other, expected in ((code, app(K, I), h), (tag, u, r)):
                    check(replay(app(t, arg, other), (0, 0, 0), (0, 0), (0,), ()) ==
                          expected)
            h, r = app(O, a, code, app(K, I)), app(O, a, tag, u)
            d = lam(2, app(lift(h, 2), wrap(app(1, 1, 0))))
            s = app(d, d, r)
            check(replay(s, (0,), ()) == app(h, wrap(s)))
    # The control R returns b_O(g). Its target is C_O at both
    # selectors and at a zero. This tests fixedness, not separation.
    op = lam(1, wrap(app(O, 0)))
    d = lam(2, app(O, wrap(app(1, 1, 0))))
    for h in (0, app(K, I), app(O, K, I, app(K, I))):
        g = lam(1, wrap(app(lift(h, 1), 0)))
        z = wrap(app(d, d, g))
        check(replay(app(op, z), ()) == replay(z, (0, 1, 0), (0, 1)))
        check(replay(app(g, O), ()) == wrap(app(h, O)))
    # I is missed by the required operator shape at every h.
    check(replay(app(I, O), ()) == O)
    check(list(lib["steps"](O)) == [((), O)])


def gates():
    # Exhaust all truth tables of one designated output up to three inputs.
    # Compare the synthesized tables with the independent implications.
    counts = []
    for n in (1, 2, 3):
        states = list(product((0, 1), repeat=n))
        all_tables = list(product((0, 1), repeat=len(states)))
        for i in range(n):
            implemented = {tuple(u[i] if flag else 0 for u, flag in zip(states, table))
                           for table in all_tables}
            permitted = {table for table in all_tables
                         if all(u[i] or not y for u, y in zip(states, table))}
            check(implemented == permitted)
            local = set()
            for table in all_tables:
                adj = [(u, v) for u, v in combinations(range(len(states)), 2)
                       if states[u][i] == states[v][i] and table[u] != table[v]
                       and sum(x != y for x, y in zip(states[u], states[v])) == 1]
                if not adj:
                    local.add(table)
                    continue
                # The oriented binary readout recovers the changed bit.
                u, v = adj[0]
                j, = [a for a in range(n) if states[u][a] != states[v][a]]
                check(tuple(table[k] ^ table[u] for k in (u, v)) ==
                      tuple(states[k][j] for k in (u, v)))
            check(local == {tuple(f[u[i]] for u in states)
                            for f in product((0, 1), repeat=2)})
            check(len(local & implemented) == 2)
            row = (len(all_tables), len(implemented), len(local))
            if not i:
                counts.append(row)
            check(row == counts[-1])
    return counts


if __name__ == "__main__":
    escape()
    connect()
    transport()
    swapping()
    missing_rows()
    print("Python", platform.python_version(), "replayed contractions", calls)
    print("truth tables per output (all, preserving 0, local)", gates())
