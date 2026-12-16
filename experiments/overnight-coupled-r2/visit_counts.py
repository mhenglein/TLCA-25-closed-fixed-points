"""§80. Trace comparison for two reductions with an inert shift.

Python 3.10+, single process. Terminal input x = 1 and free f = 0.
Use exact positive and negative fixtures. A large trace is UNKNOWN.
"""
from collections import Counter
from itertools import count

from box_words import add, develop, number, plain, words
from check import ap, ident, lam, parse
from power_paths import apply_many
from terminal_system import project, system
from terminal_use import examples, peak, inv, product as mul

stats = Counter()


def cut(t, g, h, d):
    root = number(t, count(1))
    u = develop(root, g)
    v = develop(root, h)
    pre = ()
    for _ in range(d):
        w, (f, u) = u
        pre += w+f[0]
        assert f[1] == 0
    labs = []

    def read(a, b, i=0):
        w, c = a
        y, z = b
        if isinstance(c, int):
            j = c-i
            if j == 1:
                assert plain(b) == apply_many(i, d, i+1)
                labs.append((w, sum(words(b), ()), j))
            else:
                assert c == z and j < 1
                labs.append((w, y, j))
        else:
            assert lam(c) == lam(z)
            labs.append((w, y, None))
            for x, r in zip(c, z, strict=True):
                read(x, r, i+lam(c))

    read(u, v)
    return plain(u), pre, labs


def size(t):
    return 1 if isinstance(t, int) else 1+sum(map(size, t))


def trace(t, budget=4000, steps=40):
    state = t, 0, []
    stack, out, word = [], [], []
    for _ in range(budget):
        a, j, env = state
        word.append(j)
        if isinstance(a, int):
            if a < len(env):
                state = env[a]
            elif a == len(env):
                assert len(stack) == 1
                state = stack.pop()
                out.append(tuple(word))
                word = []
                if len(out) == steps:
                    return out, False
            else:
                assert not stack and a == len(env)+1
                return out+[tuple(word)], True
        elif lam(a):
            state = a[0], j+1, [stack.pop()]+env
        else:
            stack.append((a[1], j+1+size(a[0]), env))
            state = a[0], j+1, env
    raise RuntimeError("UNKNOWN: trace limit")


def equations(u, pre, labs):
    # n represents the number of f's emitted by U and n+1 stands for 1.
    n = len(labs)
    rows = [{n+1: 1, 0: -1}]
    terms = {(0,): {n: -1}, (1,): {n+1: -1}}
    for j, c in Counter(pre).items():
        terms[j] = {n+1: c}
    for i, (a, b, k) in enumerate(labs):
        if k in (0, 1):
            terms[k,][i] = 1
        for j, c in add(Counter(a), Counter(b), -1).items():
            terms.setdefault(j, {})[i] = c
    rows.extend(terms.values())
    uses, balance, arguments = {}, {}, {}

    def visit(s, i, env=()):
        if isinstance(s, int):
            if s <= len(env):
                arguments[i] = arguments.get(i, 0)-1
                if s == len(env):
                    balance[i] = -1
                else:
                    uses[env[s]][i] = -1
            return i+1
        rows.append({i: -1, i+1: 1})
        balance[i] = -1 if lam(s) else 1
        if lam(s):
            uses[i] = {}
            return visit(s[0], i+1, (i,)+env)
        j = visit(s[0], i+1, env)
        if s[0] == len(env):
            rows.append({i: -1, j: 1})
        if lam(s[0]):
            rows.append(add(uses[i+1], {j: 1}, 1))
        arguments[j] = arguments.get(j, 0)+1
        return visit(s[1], j, env)

    assert visit(u, 0) == n
    rows.extend([balance, {i: a for i, a in arguments.items() if a}])
    return n, rows, terms


def result(t, g, h, d, finite=None):
    u, pre, labs = cut(t, g, h, d)
    n, rows, terms = equations(u, pre, labs)
    data = project(rows, n)
    old = len(examples)
    peak(number(t, count(1)), g, h, d)
    assert len(examples) == old+1
    v, stop = trace(u, steps=80 if finite else 10)
    w, last = trace(t, steps=80 if finite else 10+d)
    assert last == stop == bool(finite)
    tau = sum(v, ())
    first = pre+sum((labs[i][0] for i in tau), ())
    second = sum((labs[i][1] for i in tau), ())
    target = tuple(i+1 for row in w for i in row)
    assert first == target
    assert second == (target if finite else tuple(i+1 for row in w[:-d] for i in row))
    stats["trace letters"] += len(target)
    if finite:
        assert len(w)-1 == finite
        z = Counter(tau)
        z[n], z[n+1] = finite-d, 1
        assert all(sum(a*z[j] for j, a in row.items()) == 0 for row in rows)
        stats["finite row checks"] += len(rows)
    return data, terms, rows, n


def compare_labels(labs):
    eq, ell, d = examples[-1]
    ids = [j for j, (_, _, k) in enumerate(labs) if k not in (0, None)]

    def conj(a, b):
        return mul(a, b, inv(a))

    a31 = conj((6, -2), (31, -27))
    a44 = conj((6, -2), (44, -27))
    a1 = conj((15, -2), (31, -27))
    a2 = conj((6, -2), (27, -31, 32, -27))
    d0 = conj((15, -2), (36, -28))
    w = mul(conj(conj(d0, (22, -21)), conj((15, -2), (41, -40))),
            conj((15, -2), (46, -26)), (18, -9))
    e = mul(conj((6, -2), (46, -26)), (7,))
    assert d == 1 and eq[-1] == (1, mul(conj(a31, w), e), mul(conj(a44, w), e), 5)
    for j, pos, raw, col in [(10, 33, (19, -8), 1), (11, 36, (22, -21), -1)]:
        assert ids[j] == pos
        assert ell[j] == ell[-1] == 0
        assert eq[j] == (-1, conj(mul(a31, a1, (19, -8), a2), raw),
                         conj(a31, raw), col)
    stats["group readings"] += 6


def tower(m):
    inner = "(z (r r) (λe.e) (r r s))"
    for _ in range(m):
        inner = f"(r r {inner})"
    w = f"(λs r z.{inner})"
    b = "(λr t.f (w (f t) r (λa b.b)))"
    body = f"(λw.w x {b} (λa b.a)) {w}"
    t = parse("λx f."+body)[0][0]
    entry = [(0, 0), (0,), ()]
    choose = [(1,)*m+p for p in [(0, 0), (0,)]]
    both = [()]+entry+choose
    open_c = [(0,), ()]+[(1,)+p for p in entry+choose+[(1,)*m]]
    g = both+open_c
    h = both+[(1,)*(m+1)+p for p in open_c]
    data, terms, _, n = result(t, g, h, 1)
    assert data is None
    assert list(system(examples[-1])) == [(1, None)]
    if m == 1:
        compare_labels(cut(t, g, h, 1)[2])
        assert n == 291
        assert terms[8] == {n+1: 1, 144: -1}
        assert terms[44] == {74: 1, 144: -1}
        assert terms[39] == {109: -1, 183: 1}
        assert terms[32] == {2: 1, 37: 1, 74: 1, 109: 1, 183: -1}
    stats["infeasible despite unbounded (166)"] += 1


def finite_case(m, d):
    body = "z"
    for _ in range(d):
        body = f"f ({body})"
    a = parse(f"λf y.(λz.{body}) ({ident} y)")[0]
    t = ((apply_many(0, m, 2),), a)

    def path(p):
        return [(), p, p, p+(1,)*d]

    data, _, _, _ = result(t, path(()), path((1,)*(m-1)), d, m*d)
    assert data == (d*(m-1), d*(m-1))
    stats["exact intervals"] += 1


def control(extra):
    s = "(λc.c ((λu.c f u) y)) (λx.x)" if extra else "(λc.c f y) (λh z.h z)"
    a = parse("λf y."+s)[0]
    t = ((ap(0, ap(0, 2)),), a)
    both = [(), (1,)]
    tail = [(), (), (), (0,)] if extra else [(), (0,), ()]
    g = both+[()]+tail
    h = both+[(1,)+p for p in tail]+[()]
    data, _, rows, n = result(t, g, h, 1, 2)
    if not extra:
        assert project(rows[:-2], n) == (0, None)
        assert data == (1, 1)
        stats["stack gains"] += 1
        return
    assert n == 14 and data == (0, None)
    for j in (1, 2, 10, 100):
        z = [1]*4+[j]*6+[1, 1, j+1, j+1, j, 1]
        assert all(sum(a*z[l] for l, a in row.items()) == 0 for row in rows)
        stats["unbounded controls"] += 1


if __name__ == "__main__":
    for m in (2, 3, 5, 11):
        for d in (1, 2, 4, 7):
            finite_case(m, d)
    for m in (1, 2, 3):
        tower(m)
    for flag in (False, True):
        control(flag)
    print("PASS", stats)
