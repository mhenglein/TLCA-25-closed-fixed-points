"""§11. Literal joins with different readings of the same syntax.

Unshared closures use push visits as in experiments/exit-diamond/trace.py.
Each beta contraction is also checked with the external named substitution.
The finite tests do not check the general decision or the printer.
"""
from collections import Counter
from itertools import product

from one_history import beta, change, omega, stats
from readers import is_app, is_lam
from replay import app, at, graft, nodes
from towers import bind, reach
from words_pair import reduce_word

f, c, a, b, x, y, g, u, v = range(-1, -10, -1)
H = omega
half = bind(y, x, app(H, app(app(y, y), app(app(y, y), x))))
G = app(half, half)
L = bind(x, app(c, app(f, app(f, x))))
G1 = beta(G, ())
X = bind(x, app(G, app(x, x)))
T = app(X, X)
images = {c: H, f: G, a: T}
counters = Counter()


def add(term, times, arg):
    for _ in range(times):
        arg = app(term, arg)
    return arg


def fill(word, arg):
    for op in reversed(word):
        arg = app({"c": c, "f": f}[op], arg)
    return arg


def score(word):
    height = peak = 0
    for letter in word:
        height += 1 if letter == "f" else -1
        peak = max(peak, height)
    return height, peak


def depth(t):
    if isinstance(t, int):
        return 0
    return max(i+depth(child) for i, child in enumerate(t))


def run(t, fuel=2500):
    env, stack, site, path, out = (), (), (), (), ""
    for _ in range(fuel):
        if is_app(t):
            stack = ((t[1], env, site+(1,), path, len(out)),)+stack
            t, site = t[0], site+(0,)
        elif is_lam(t):
            assert stack
            env, stack = (stack[0],)+env, stack[1:]
            t, site = t[0], site+(0,)
        else:
            if t in (a, b):
                assert not stack and sum(j-i for i, j in path) == len(out)
                assert len(path) == sum(site)
                return out, t, site, path
            if t in (f, c):
                assert len(stack) == 1
                out += "f" if t == f else "c"
                item, stack = stack[0], ()
            else:
                assert 0 <= t < len(env)
                item = env[t]
                counters["binding lookups"] += 1
            t, env, site, path, start = item
            path += ((start, len(out)),)
    raise AssertionError("UNKNOWN at closure fuel")


def contractions(t):
    for pos in nodes(t):
        r = at(t, pos)
        if is_app(r) and is_lam(r[0]):
            yield pos


def normal(t, fuel=150):
    for _ in range(fuel):
        pos = next(contractions(t), None)
        if pos is None:
            return t
        t = beta(t, pos)
    raise AssertionError("UNKNOWN at normalization fuel")


def audit(t):
    word, label, site, path = run(t)
    assert normal(t) == fill(word, label)
    assert at(t, site) == label
    return word, path


def expand(t, pos):
    h, r = at(t, pos)
    assert h == f
    return graft(t, pos, fill("cff", r))


def expansions(t):
    for pos in nodes(t):
        v0 = at(t, pos)
        if is_app(v0) and v0[0] == f:
            yield pos


def check_expansion(term, pos):
    w, spans = audit(term)
    after = expand(term, pos)
    z, pieces = audit(after)
    assert score(w) == score(z)
    large = {(score(w[:i]), score(w[:j]), score(w[i:j])) for i, j in spans}
    for i, j in pieces:
        if score(z[i:j])[1] > 1:
            assert (score(z[:i]), score(z[:j]), score(z[i:j])) in large
            counters["preserved large intervals"] += 1
    assert beta(change(term, images), pos+(0,)) == graft(
        change(term, images), pos, app(G1, change(at(term, pos)[1], images)))
    assert beta(beta(change(term, images), pos+(0,)), pos) == change(after, images)
    counters["expansions"] += 1
    counters["extra emissions"] += len(z) - len(w)


def local_tests():
    # Alternating which piece is erased, used in an operator, or duplicated.
    for w in ("f", "ff", "fc", "cff", "ffccff"):
        for fun in (bind(x, fill(w, x)), bind(x, app(bind(y, fill(w, y)), x))):
            cases = [
                app(bind(g, add(g, 4, a)), fun),
                app(bind(g, add(g, 3, b)), bind(y, app(fun, app(fun, y)))),
                app(bind(x, app(bind(y, app(x, app(x, a))), fill(w, b))), fun),
                app(bind(g, app(bind(x, app(g, app(g, x))), b)), fun),
                app(bind(y, app(bind(g, app(fun, app(g, y))), fun)), a),
            ]
            for t in cases:
                for r in [t, *(beta(t, p) for p in contractions(t))]:
                    for pos in expansions(r):
                        check_expansion(r, pos)


def layer(bit, d, end):
    # All calls in a layer use the very same operand saved for g.
    fn = L if bit else f
    return app(bind(x, app(bind(g, add(g, d, x)), fn)), end)


def tower(bits, d, arg):
    for bit in reversed(bits):
        arg = layer(bit, d, arg)
    return arg


def supply(t, pos, bit, d):
    t = beta(beta(t, pos), pos)
    if bit:
        for i in range(d):
            t = beta(t, pos+(1,)*(3*i))
    return t


def under_binders(t, bits):
    # Replace each bare G in the designated lambda bodies by its binder.
    for n, bit in enumerate(bits):
        if not bit:
            pos = (1,)*n+(0, 0, 1)
            assert at(t, pos) == G
            t = beta(t, pos)
            counters["under binders"] += 1
    return t


def joins(bits, d):
    p = tower(bits, d, a)
    q = change(p, images)
    V, _ = audit(p)
    assert V == "".join(("cff" if bit else "f")*d for bit in bits)
    B = ("cff" if bits[0] else "f")*d
    m = len(bits)-1
    # Left arm. The last input T is read as a whole while being developed.
    left = supply(q, (), bits[0], d)
    assert left == change(fill(B, tower(bits[1:], d, a)), images)
    middle = under_binders(at(left, (1,)*len(B)), bits[1:])
    for i in range(d):
        middle = beta(middle, (1,)*(m+i))
    for i in range(d):
        pos = (1,)*(m+3*i)
        middle = beta(beta(middle, pos+(0,)), pos)
    # Right arm. Expand the free heads of the final block instead.
    right = supply(q, (1,)*m, bits[-1], d)
    if not bits[-1]:
        for i in range(d):
            pos = (1,)*(m+3*i)
            right = beta(beta(right, pos+(0,)), pos)
    right = under_binders(right, bits[:-1])
    assert right == middle
    assert score(V)[1] <= d*(1+depth(right))
    assert score(B) == (d, d)
    # The two readings of the common physical tail. Align every right edge.
    P = tower(bits[1:], d, a)
    Q = tower(bits[:-1], d, fill("cff"*d, a))
    w, _, sp, lp = run(P)
    z, _, sq, lq = run(Q)
    assert sq[:len(sp)] == sp
    assert len(lp) == m and len(lp) <= depth(right)
    assert B+w == V and score(z) == score(V)
    w0, left_raw = audit(fill(B, P))
    z0, right_raw = audit(tower(bits[:-1], d,
                               fill(("cff" if bits[-1] else "f")*d, a)))
    assert w0 == z0 == V
    assert len(lq) == m+3*d
    for (i, j), (u0, v0) in zip(lp, lq):
        assert score(w[i:j]) == score(z[u0:v0]) == (d, d)
        assert score(B+w[:i])[1] == d+score(z[:u0])[1]
        assert score(B+w[:j])[1] == d+score(z[:v0])[1]
        assert (len(B)+i, len(B)+j) in left_raw
        assert (u0, v0) in right_raw
        assert v0 <= len(B)+i
        counters["different lengths"] += j-i != v0-u0
        counters["disjoint high intervals"] += d > 1
    counters["literal joins"] += 1


def printed(t, last, keep_binders):
    word = ""
    while t != last:
        assert is_app(t)
        h, t = t
        if h == H:
            word += "c"
        else:
            word += "f"
            if h != G:
                assert keep_binders and is_lam(h)
                tail = printed(h[0], 0, True)
                assert tail.startswith("c") and reduce_word(tail, True) == "f"
    return word


def finish(t):
    # The operand is the same free name throughout. Only supply binders.
    pos = ()
    for _ in range(120):
        current = at(t, pos)
        if current == b:
            return t
        if is_lam(current[0]):
            t = beta(t, pos)
            counters["cleaned binders"] += 1
        else:
            pos += (1,)
    raise AssertionError("UNKNOWN at cleaning fuel")


def chain_tests():
    for d in range(1, 4):
        for end in reach(add(G, d, b), 4):
            before = printed(end, b, True)
            after = printed(finish(end), b, False)
            assert reduce_word(before, True) == reduce_word(after, True) == "f"*d
            assert score(before) == score(after) == (d, d)
            counters["power endpoints"] += 1


def controls():
    # The equality of weights does not extend to minimum prefix heights.
    assert score("f") == score("cff") == (1, 1)
    assert min(score("cff"[:i])[0] for i in range(4)) < 0
    # A peak test is not an output counter. Length grows at fixed peak.
    w = "f"
    for _ in range(14):
        w = w.replace("f", "cff", 1)
        assert score(w) == (1, 1)
    assert len(w) == 29
    # Literal template using U(c) but never f. At c=H gives T, fixed by G.
    free_half = bind(y, x, app(c, app(app(y, y), app(app(y, y), x))))
    free_op = app(free_half, free_half)
    free_X = bind(x, app(free_op, app(x, x)))
    term = app(free_X, free_X)
    assert change(term, {c: H}) == T and change(free_op, {c: H}) == G
    assert beta(T, ()) == app(G, T)
    term = beta(term, ())
    for i in range(12):
        pos = (1,)*i
        term = beta(beta(term, pos+(0,)), pos)
        assert at(term, pos)[0] == c
    assert f not in (at(term, pos) for pos in nodes(term))
    # Single probe does not guarantee unary productivity on two free names.
    assert T == change(T, {f: G, c: H}) and beta(T, ()) == app(G, T)
    assert at(beta(beta(beta(T, ()), (0,)), ()), (0,)) == H


if __name__ == "__main__":
    controls()
    chain_tests()
    local_tests()
    for height in range(1, 5):
        for bs in product((0, 1), repeat=height):
            for power in range(1, 4):
                joins(bs, power)
    print(dict(sorted(counters.items())), dict(stats))
