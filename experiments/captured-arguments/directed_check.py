"""Finite tests on unary head paths, including every old-redex subset in small trees.
All positions are in finite de Bruijn syntax. The trace evaluator never reduces it.
"""
from collections import Counter
from itertools import product
import json
import sys

sys.setrecursionlimit(20000)


def vr(x):
    return ("v", x)


def ap(x, *ys):
    x = vr(x) if isinstance(x, str) else x
    for y in ys:
        x = ("@", x, vr(y) if isinstance(y, str) else y)
    return x


def bind(b):
    return ("L", b)


def lam(xs, t):
    def close(t, x, h):
        if t[0] == "v":
            return vr(h) if t[1] == x else t
        return (t[0], *(close(s, x, h+(t[0] == "L")) for s in t[1:]))
    t = vr(t) if isinstance(t, str) else t
    for x in reversed(xs.split()):
        t = bind(close(t, x, 0))
    return t


I = lam("v", "v")
DUP = lam("v", ap("v", "v"))
O = ap(DUP, DUP)
F = vr("f")
SKIP = vr("*")


def tower(r, t):
    for _ in range(r):
        t = ap(F, t)
    return t


def raw(t, addr=()):
    yield addr, t
    if t[0] != "v":
        for i, x in enumerate(t[1:]):
            yield from raw(x, addr+(i,))


def redex(t):
    return t[0] == "@" and t[1][0] == "L"


def sites(t):
    return {a for a, s in raw(t) if redex(s)}


def step(t, words, selected):
    """Compose inverse deletion words. Also mark the residual redexes
    belonging to the complement of the selected parallel step.
    """
    assert selected <= sites(t)

    def copy(t, q, d):
        if t[0] == "v":
            k = t[1]
            if not isinstance(k, int) or k < d:
                return t
            if k == d:
                value = shift(q, d, 0)
                return (value[0], *value[1:-2], t[-2]+value[-2], value[-1])
            return ("v", k-1, *t[-2:])
        return (t[0], *(copy(u, q, d+(t[0] == "L")) for u in t[1:-2]), *t[-2:])

    def shift(t, inc, d):
        if t[0] == "v":
            j = t[1]
            if isinstance(j, int) and j >= d:
                return ("v", j+inc, *t[-2:])
            return t
        return (t[0], *(shift(u, inc, d+(t[0] == "L")) for u in t[1:-2]), *t[-2:])

    def run(t, a):
        if t[0] == "v":
            return (*t, words[a], False)
        children = [run(u, a+(i,)) for i, u in enumerate(t[1:])]
        if a not in selected:
            return (t[0], *children, words[a], redex(t))
        left, right = children
        z = copy(left[1], right, 0)
        return (*z[:-2], words[a]+left[-2]+z[-2], z[-1])

    y, residual = {}, set()

    def read(t, a):
        y[a] = t[-2]
        if t[-1]:
            residual.add(a)
        if t[0] == "v":
            return t[:-2]
        return (t[0], *(read(u, a+(i,)) for i, u in enumerate(t[1:-2])))

    value = read(run(t, ()), ())
    assert residual <= sites(value)
    return value, y, residual


def names(t):
    return {a: (a,) for a, _ in raw(t)}


def advance(t, s):
    v, _, c = step(t, names(t), s)
    return v, c


def full(t):
    return advance(t, sites(t))[0]


def proof(t, steps):
    labels = names(t)
    for s in steps:
        t, labels, _ = step(t, labels, s)
    return t, labels


def move(t, steps):
    # If T => V then V => star(T) => star(V) by two triangles.
    start, out = t, []
    for s in steps:
        v, c = advance(t, s)
        m, d = advance(v, c)
        assert m == full(t)
        assert advance(m, d)[0] == full(v)
        out.append(d)
        t = v
    assert proof(full(start), out)[0] == full(t)
    return out


def head_tail(t, n):
    start, steps = t, []
    for segment in range(n):
        while True:
            r, p = t, ()
            while r[0] == "@" and r[1][0] != "L":
                r, p = r[1], p+(0,)
            if not redex(r):
                assert t[0] == "@" and t[1] == F
                t = t[2]
                break
            steps.append({(1,)*segment+p})
            t = advance(t, {p})[0]
            assert len(steps) < 2000
    assert proof(start, steps)[0] == tower(n, t)
    return steps, t


def machine(t, n):
    # Actual dynamic address sequence, with no sharing of evaluation.
    d = dict(raw(t))
    p, env = (), ()
    for _ in range(n):
        trace, stack = [], []
        while True:
            trace.append(p)
            assert len(trace) < 160000
            r = d[p]
            if r[0] == "@":
                stack.append((p+(1,), env))
                p += (0,)
            elif r[0] == "L":
                env = (stack.pop(), env)
                p += (0,)
            elif isinstance(r[1], int):
                old = env
                for _ in range(r[1]):
                    old = old[1]
                p, env = old[0]
            else:
                assert r == F and len(stack) == 1
                yield tuple(trace)
                p, env = stack.pop()
                break


def code(t):
    return {a: (x if x[0] == "v" else x[0]) for a, x in raw(t)}


def support(t, k, steps):
    s, labels = proof(t, steps)
    for _ in range(k):
        assert s[0] == "@" and s[1] == F
        s = s[2]
    u, v = code(t), code(s)
    initial = set()
    for row in machine(t, k):
        initial.update(row)
    seen, todo, last = set(initial), set(initial), k
    w = {p: labels[(1,)*k+p] for p in v}
    while todo:
        new = set()
        for p in todo:
            if u.get(p) != v.get(p):
                return None
            new.update(w[p])
        todo = new-seen
        if todo:
            last += k
        seen.update(todo)
    return s, seen, w, last

def prune(t, seen, a=()):
    if a not in seen:
        return SKIP
    if t[0] == "v":
        return t
    return (t[0], *(prune(u, seen, a+(i,)) for i, u in enumerate(t[1:])))


def rename(t, x, y):
    if t[0] == "v":
        return y if t == x else t
    return (t[0], *(rename(u, x, y) for u in t[1:]))


def eta(t):
    return rename(t, F, lam("h", ap("f", "h")))


def up(t, d=0):
    if t[0] == "v":
        return vr(t[1]+1) if isinstance(t[1], int) and t[1] >= d else t
    return (t[0], *(up(u, d+(t[0] == "L")) for u in t[1:]))


def passive(t):
    return bind(ap(vr(0), I, up(t)))


def inline(t):
    if t[0] == "v":
        assert t != F
        return t
    if t[0] == "@" and t[1] == F:
        return passive(inline(t[2]))
    return (t[0], *(inline(u) for u in t[1:]))


def fits(tree, installed):
    if tree == SKIP:
        return True
    if tree[0] == "v":
        return tree == installed
    if tree[0] == "@" and tree[1] == F:
        # Opening the passive layer shifts exterior binders.
        target = bind(ap(vr(0), I, SKIP))
        return (installed[0] == "L" and installed[1][0] == "@"
                and installed[1][1] == target[1][1]
                and fits(up(tree[2]), installed[1][2]))
    if installed[0] != tree[0]:
        return False
    return all(fits(u, v) for u, v in zip(tree[1:], installed[1:]))


def stable(t, k, steps, out, columns, steps_done=5):
    state = support(t, k, steps)
    assert state is not None
    q, hits, edges, delay = state
    actual = list(machine(t, delay+steps_done+k))
    right = list(machine(q, len(actual)))
    assert actual == right
    assert set().union(*actual[:delay]) == hits
    assert [tuple(x for a in row for x in edges[a])
            for row in right[:-k]] == actual[k:]
    p = prune(t, hits)
    assert prune(q, hits) == p
    out["witnesses"] += 1
    out["nonliteral"] += int(t != q)
    out["segments"] += len(actual)
    out["visits"] += sum(map(len, actual))
    out["max_exhaustion"] = max(out["max_exhaustion"], delay)
    out["live"] += len(hits)
    out["ignored"] += len(code(t))-len(hits)
    if columns:
        z = inline(t)
        assert fits(p, z)
        # An actual development may already consume some of the extra
        # binders in unused code. The support check must ignore that code.
        expected = full(p)
        assert fits(expected, full(z))
        out["outside_changed"] += int(inline(full(t)) != full(z))
        out["boxed"] += 1


def rotation(d, r):
    names = ["x"+str(i) for i in range(d)]
    u = lam(" ".join(names), tower(r, ap(*names, names[0])))
    return ap(u, *([u]*d))


def changes(d):
    u = lam("d t", ap("f", ap("d", "d", ap(O, "t"))))
    # The hidden argument includes a use of f with multiple operands.
    t = ap(F, I, O) if d == 0 else ap(lam("q", ap("q", I)), ap(F, F, O))
    return ap(u, u, t)


def erased(x, k):
    def half(a):
        return lam("v", tower(k, ap(lam("q", ap("v", "v")), a)))
    return ap(half(x), half(O))


def examples():
    for d in (1, 2, 3, 5, 11):
        for k in (1, 2, 5):
            t = rotation(d, k)
            s, q = head_tail(t, k)
            assert q == t
            yield t, k, s
    for i in range(2):
        t = changes(i)
        s, q = head_tail(t, 1)
        assert q != t
        yield t, 1, s
    for x in (O, I, ap(O, I)):
        for r in (1, 3):
            t = erased(x, r)
            s, q = head_tail(t, r)
            assert redex(q)
            yield t, r, s+[{(1,)*r}]
    a = lam("x f0", ap("f0", ap("x", "x", "f0")))
    t = ap(a, a, F)
    s, q = head_tail(t, 1)
    assert t == q
    yield t, 1, s
    # An optional reduction inside the duplicating body before the
    # outer application. Substitution must copy the right residuals.
    t = rotation(1, 1)
    v = ap(lam("x", ap("x", "x")), ap(I, t[1]))
    right = ap(t[1], ap(I, t[1]))
    path = [{()}, {(0,)}, {(1,)}, {()}]
    assert advance(advance(v, {()})[0], {(0,)})[0] == right
    assert proof(v, path)[0] == ap(F, t)
    # Neither the right root nor the left can have the same pruning here.
    assert support(v, 1, path) is None


def activation(out):
    """Read the same application trees in two ways.
    With W W = W they all fold to one atom.
    The hypothetical other case installs iota and a value function.
    """
    atom = vr("W")
    I0 = ap(atom, atom)
    K0 = ap(atom, ap(atom, I0))
    S0 = ap(atom, K0)
    KP = ap(K0, I0)
    k = lam("x y", "x")
    kp = lam("x y", "y")
    s = lam("x y z", ap("x", "z", ap("y", "z")))
    iota = lam("x", ap("x", s, k))

    def abstract(x, body):
        if body == vr(x):
            return I0
        if not any(v == vr(x) for _, v in raw(body)):
            return ap(K0, body)
        assert body[0] == "@"
        return ap(S0, abstract(x, body[1]), abstract(x, body[2]))

    def fold(tree):
        if tree == atom:
            return atom
        assert tree[0] == "@"
        assert fold(tree[1]) == fold(tree[2]) == atom
        return atom

    def read(t):
        stack, env, words = [], (), []
        for _ in range(150000):
            out["activation_steps"] += 1
            if t[0] == "@":
                stack.append((t[2], env))
                t = t[1]
            elif t[0] == "L":
                env = (stack.pop(),)+env
                t = t[1]
            elif isinstance(t[1], int):
                t, env = env[t[1]]
            elif t == F:
                assert len(stack) == 1
                words.append(t)
                t, env = stack.pop()
            else:
                assert not stack
                return words, t
        raise AssertionError("activation budget")

    # A reducible choice of projections, including the search result,
    # rather than the assignments obtained by cancelling them directly.
    value = lam("n", ap("n", F, "end"))
    success = lam("q", ap("q", iota, value))
    W, v = ap(success, k), ap(success, kp)
    R = lam("u q", ap("q", "state", v))
    assert read(ap(W, R)) == ([], vr("state"))
    numeral = vr("z")
    for i in range(13):
        number = abstract("g", abstract("z", numeral))
        tree = abstract("r", abstract("y", ap("r", I0, KP, number)))
        assert fold(tree) == atom
        active = rename(tree, atom, W)
        for y in (O, I, ap(O, k, kp)):
            assert read(ap(active, R, y)) == ([F]*i, vr("end"))
            out["activated"] += 1
        out["trees"] += 1
        out["tree_nodes"] += len(code(tree))
        numeral = ap("g", numeral)
    # The stronger result uses a single zero W for the assignments
    # and the equation. In the exceptional assignment G G = iota
    # and G (G G) = V. Check both projections of each chosen pair.
    guard = lam("l r", iota)
    test_s = lam("j", ap("j", value, ap("pick", O)))
    delay = lam("x y", ap("y", test_s))
    trigger = lam("a", ap("a", delay, guard))
    assert read(ap(trigger, trigger, I, I, I, "base")) == ([], vr("base"))
    assert read(ap(trigger, ap(trigger, trigger), k, lam("g z", "z"))) == ([], vr("end"))
    # Use a Church list of pairs (s_i, K x_i), reaching each field
    # by nested choices computed from W alone.
    def pair(a, b):
        return lam("p", ap("p", a, b))

    data = O
    for i in reversed(range(11)):
        data = pair(pair("s"+str(i), lam("v", "x"+str(i))), data)
    g = lam("a", ap("a", lam("x y", ap("y", data)), guard))
    project = lambda t: rename(t, atom, g)
    field = ap(atom, ap(atom, atom))
    # Recompile each selector at W W instead of W.
    left = rename(K0, atom, I0)
    right = rename(KP, atom, I0)
    for i in range(11):
        entry = ap(field, left)
        s_i, y_i = ap(entry, left), ap(entry, right)
        assert fold(s_i) == fold(y_i) == atom
        assert read(project(s_i)) == ([], vr("s"+str(i)))
        assert read(ap(project(y_i), O)) == ([], vr("x"+str(i)))
        field = ap(field, right)
        out["moving_pairs"] += 1


def check():
    out = Counter()
    for t, r, s in examples():
        out["inputs"] += 1
        # A disjoint decomposition at each old redex tests both triangles.
        old = sorted(sites(t))
        assert len(old) < 11
        for sel in product((True, False), repeat=len(old)):
            first = {a for a, yes in zip(old, sel) if yes}
            move(t, [first])
            out["triangles"] += 1
        for columns in (False, True):
            p, steps = t, s
            if columns:
                p = eta(t)
                # eta introduces no redex in the corresponding source
                # contractions. After the path peel r inserted binders.
                steps = s+[{(1,)*i for i in range(r)}]
            for i in range(5):
                stable(p, r, steps, out, columns)
                steps = move(p, steps)
                p = full(p)
    # Late visible damage despite one good answer, plus two failures
    # when an omitted subtree or a whole unary call is applied.
    t = rotation(5, 1)
    u = lam("a b c d e", ap("x", ap("a", "b", "c", "d", "e", "a")))
    damaged = ap(*([t[2]]*5), u)
    assert list(machine(damaged, 1)) == list(machine(t, 1))
    assert support(damaged, 1, head_tail(damaged, 1)[0]) is None
    out["late_visible_rejected"] += 1
    a = ap(SKIP, I)
    assert not fits(full(a), full(ap(I, I)))
    b = ap(ap(F, I), I)
    assert not fits(full(b), full(inline(b)))
    out["unsafe_applications"] = 2
    activation(out)
    return out


if __name__ == "__main__":
    print(json.dumps(check(), sort_keys=True, indent=2))
