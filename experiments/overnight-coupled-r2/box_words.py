"""Single-process controls for the boxed-stream comparison in §45.

Python 3.10+, no dependencies. Cross-check root words against a closure
machine operating on the unlabelled input. All reductions are beta.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import count
from check import ap, i, k, lam, parse, sub
from power_paths import apply_many

box = parse("λx z.z x")
seed = parse("λr t z.z (r r t)")
a = ap(seed, seed, i)
b = ap(seed, seed, k)
stats = Counter()


def number(t, nums):
    j = next(nums)
    return (j,), t if isinstance(t, int) else tuple(number(u, nums) for u in t)


def plain(t):
    w, u = t
    return u if isinstance(u, int) else tuple(map(plain, u))


def prefix(w, t):
    return w + t[0], t[1]


def bind(t, v, n=0):
    w, u = t
    if isinstance(u, int):
        if u == n:
            return prefix(w, lift(v, n))
        return w, u - (u > n)
    return w, tuple(bind(c, v, n + lam(u)) for c in u)


def lift(t, n, k=0):
    w, u = t
    if isinstance(u, int):
        return w, u + n if u >= k else u
    return w, tuple(lift(c, n, k + lam(u)) for c in u)


def fire(t, path):
    w, u = t
    if path:
        ch = path[0]
        return w, tuple(fire(c, path[1:]) if j == ch else c for j, c in enumerate(u))
    (d, (m,)), v = u
    result = prefix(w + d, bind(m, v))
    assert plain(result) == sub(plain(m), plain(v))
    stats["checked labelled contractions"] += 1
    return result


def develop(t, path):
    for redex in path:
        t = fire(t, redex)
    return t


def words(t):
    w, u = t
    yield w
    if not isinstance(u, int):
        for c in u:
            yield from words(c)


def trace(t, levels):
    # A closure is an unlabelled subterm, its preorder start and its
    # environment. Jump to an argument on a bound variable. On the
    # exposed variable of the box, start the next root word.
    def size(s):
        return 1 if isinstance(s, int) else 1 + sum(map(size, s))

    c, stack, out, w = (t, 0, []), [], [], []
    for _ in range(50000):
        u, j, env = c
        w.append(j)
        if isinstance(u, int):
            if env[u] is None:
                assert len(stack) == 1
                c = stack.pop()
                w = []
            else:
                c = env[u]
        elif lam(u):
            if stack:
                arg = stack.pop()
            else:
                out.append(tuple(w))
                if len(out) == levels:
                    return out
                arg = None
            c = u[0], j + 1, [arg, *env]
        else:
            stack.append((u[1], j + 1 + size(u[0]), env))
            c = u[0], j + 1, env
    raise AssertionError("UNKNOWN: trace budget exhausted")


def histories(u, levels):
    # Independent computation by full substitution to each box.
    def head(s, path):
        if isinstance(s, int) or lam(s):
            return None
        return path if lam(s[0]) else head(s[0], path+(0,))

    out = []
    for _ in range(levels):
        while (at := head(plain(u), ())) is not None:
            u = fire(u, at)
        assert lam(u[1])
        out.append(u[0])
        while (at := head(plain(u)[0], (0,))) is not None:
            u = fire(u, at)
        bound, child = u[1][0][1]
        assert bound[1] == 0
        u = child  # the checked examples have closed children
    return out


def add(v, w, c):
    result = dict(v)
    for j, x in w.items():
        result[j] = result.get(j, 0) + c*x
        if result[j] == 0:
            del result[j]
    return result


def reduce_pair(v, w, basis):
    # Subtract identical multiples in the two rows of each column.
    for j, (x, y) in basis.items():
        if j in v:
            c = -v[j]
            v, w = add(v, x, c), add(w, y, c)
    return v, w


def insert(v, w, basis):
    if not v:
        return
    j = min(v)
    scale = Q(1, v[j])
    assert j not in basis
    basis[j] = (add({}, v, scale), add({}, w, scale))


def ambiguous(left, right):
    # N starts at zero. At each stage find all Bv with Av in N,
    # using exact rational Gaussian elimination on [N  A] over [0  B].
    n, sizes = {}, []
    while True:
        basis, nxt = dict(n), dict(n)
        for l, r in zip(left, right, strict=True):
            v, w = reduce_pair(dict(Counter(l)), dict(Counter(r)), basis)
            if v:
                insert(v, w, basis)
            else:
                insert(*reduce_pair(w, {}, nxt), nxt)
        if len(n) == len(nxt):
            return n, sizes, len(basis) - len(n)
        sizes.append(len(nxt))
        n = nxt


def filtered(alpha, beta, start, marked):
    # A remaining column must be able to occur before the first hit.
    used = set(start) - marked
    while True:
        cols = [j for j, x in enumerate(alpha) if used.issuperset(x)]
        nxt = used.union(*(beta[j] for j in cols)) - marked
        if nxt == used:
            break
        used = nxt
    n, sizes, rank = ambiguous([alpha[j] for j in cols], [beta[j] for j in cols])
    return not any(marked.intersection(x) for x, _ in n.values()), sizes, rank


def pairs(w, last=-1):
    return tuple(zip(w, (*w[1:], last)))


def adjacent(alpha, beta, start, marked):
    # At length two each column represents the first letter and
    # either the next letter or the right-end sentinel.
    def blocks(mapping):
        return [pairs(w, y) for w in mapping for y in [-1, *(v[0] for v in mapping)]]

    a2, b2 = blocks(alpha), blocks(beta)
    boundaries = {x for w in [*a2, *b2, pairs(start)] for x in w if marked.intersection(x)}
    return filtered(a2, b2, pairs(start), boundaries)


def compare(name, t, left, right, levels, expected, verbose=False):
    orig = number(t, count())
    # The final operand is the distinguished input, except for the
    # direct tests where the sole seed occurs farther in.
    def sources(tree):
        if plain(tree) in (a, b):
            return {x for w in words(tree) for x in w}
        if isinstance(tree[1], int):
            return set()
        return set().union(*(sources(c) for c in tree[1]))

    marked = sources(orig)
    assert marked
    u, wrap = develop(orig, left), develop(orig, right)
    assert plain(wrap) == ((0, plain(u)),)
    v = wrap[1][0][1][1]
    alpha, beta = list(words(u)), list(words(v))
    path = trace(t, levels + 1)
    assert histories(orig, levels + 1) == path
    strand = trace(plain(u), levels)
    assert wrap[0] == path[0]
    for j, w in enumerate(strand):
        assert sum((alpha[x] for x in w), ()) == path[j]
        assert sum((beta[x] for x in w), ()) == path[j+1]
        stats["adjacent word comparisons"] += 1
    hit = next((j for j, w in enumerate(path) if marked.intersection(w)), None)
    assert hit == expected
    ok, sizes, rank = filtered(alpha, beta, wrap[0], marked)
    if ok and hit is not None:
        assert hit <= rank
    if verbose:
        print(name, "directions", sizes, "rank", rank, "test", ok, "first input", hit)
    ok2 = None
    if not ok:
        ok2, sizes2, rank2 = adjacent(alpha, beta, wrap[0], marked)
        if verbose:
            print(" adjacent", sizes2, "rank", rank2, "test", ok2)
        if ok2 and hit is not None:
            assert hit <= rank2
    return ok, ok2, rank


def unfold(site):
    return [site+(0,), site]


def finite(d):
    # From B^d(A) to U and to box(U), where box wraps a term literally.
    return ([(1,)*(d-1)], [(), *unfold((0, 1)+(1,)*(d-1))]) if d else ([], unfold(()))


def squaring(n):
    # (L^n B) A. Find the short open reductions to B^(2^n) A
    # with B,A treated as variables throughout.
    dup = parse("λg x.g (g x)")
    def outside(s, p):
        if isinstance(s, int):
            return None
        if lam(s[0]):
            return p
        if s[0] == 0:
            return outside(s[1], p+(1,))
        return outside(s[0], p+(0,))

    def reduce_at(t, p):
        if not p:
            return sub(t[0][0], t[1])
        return tuple(reduce_at(c, p[1:]) if z == p[0] else c for z, c in enumerate(t))

    t = ap(apply_many(dup, n, 0), 1)
    steps = []
    while (at := outside(t, ())) is not None:
        steps.append(at)
        t = reduce_at(t, at)
    assert t == apply_many(0, 2**n, 1)
    s1, s2 = finite(2**n)
    return ap(apply_many(dup, n, box), a), steps + s1, steps + s2


def hidden():
    # From §33 with f=B, x=A. Q(t) = λk.k I t.
    h = parse("λr t.(λx z.z x) (r r (λk.k (λu.u) t))")
    c = parse("λr x k.k (λu.u) (r r ((λx z.z x) x))")
    t = ap(h, h, ap(c, c, a))
    left = [*unfold((1,)), (1, 0, 1, 1)]
    right = [*unfold(()), (), *unfold((0, 1, 1, 0, 1, 1))]
    return t, left, right


def main():
    for d in (0, 1, 2, 4, 7):
        ok, _, _ = compare(f"B^{d}", apply_many(box, d, a), *finite(d), d+3, d, True)
        assert ok
    m = parse("λr t.(λx z.z x) (r r t)")
    ok, _, _ = compare("always", ap(m, m, b), [], [*unfold(()), ()], 23, None, True)
    assert ok
    assert compare("hidden", *hidden(), 23, None, True) == (True, None, 22)
    for n in range(1, 5):
        test, more, rank = compare(f"L^{n}", *squaring(n), 2**n+2, 2**n, True)
        assert (test, more, rank) == ((True, None, 5) if n == 1 else (False, False, 7))
    print(stats)


if __name__ == "__main__":
    main()
