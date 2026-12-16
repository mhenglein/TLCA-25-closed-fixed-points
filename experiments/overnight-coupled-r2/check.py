"""Small, single-process beta witnesses for the parameter-changing construction.

Run with python3 -B. Tuples of lengths 1 and 2 mean abstraction and
application. Indices are de Bruijn indices. No reductions up to eta.
"""
from collections import Counter, deque
from functools import lru_cache
import re


def parse(source):
    tokens = deque(re.findall(r"[^\s().λ]+|[().λ]", source))

    def read(names):
        items = []
        while tokens and tokens[0] != ")":
            t = tokens.popleft()
            if t == "(":
                v = read(names)
                assert tokens.popleft() == ")"
            elif t == "λ":
                bs = []
                while tokens[0] != ".":
                    bs.append(tokens.popleft())
                tokens.popleft()
                v = read(bs[::-1] + names)
                for _ in bs:
                    v = (v,)
            else:
                v = names.index(t)
            items.append(v)
        return ap(*items)

    term = read([])
    assert not tokens
    return term


def ap(fn, *args):
    for a in args:
        fn = (fn, a)
    return fn


def lam(t):
    return isinstance(t, tuple) and len(t) == 1


@lru_cache(maxsize=4096)
def shift(t, n, k=0):
    if isinstance(t, int):
        return t + n if t >= k else t
    return tuple(shift(v, n, k + lam(t)) for v in t)


def sub(t, v, k=0):
    if isinstance(t, int):
        return shift(v, k) if t == k else t - (t > k)
    return tuple(sub(u, v, k + lam(t)) for u in t)


def normal(t):
    return isinstance(t, int) or ((lam(t) or not lam(t[0])) and all(map(normal, t)))


def spine(t):
    stack = []
    while isinstance(t, tuple) and not lam(t):
        t, v = t
        stack.append(v)
    return t, stack[::-1]


counts = Counter()


def step(t):
    h, args = spine(t)
    assert lam(h) and args
    counts["head steps"] += 1
    return ap(sub(h[0], args[0]), *args[1:])


def wh(t, fuel=80):
    for _ in range(fuel):
        if lam(t):
            return t
        t = step(t)
    raise AssertionError("UNKNOWN: head budget exhausted")


def head_path(t, fuel):
    yield t
    for _ in range(fuel):
        if lam(t):
            break
        t = step(t)
        yield t


def pair(u, v):
    return (ap(0, shift(u, 1), shift(v, 1)),)


def fields(t):
    h, args = spine(wh(t)[0])
    assert h == 0 and len(args) == 2
    # Both fields must be closed. A reference to the pair binder is an error.
    def close(x, k=0):
        if isinstance(x, int):
            assert x < k
        else:
            for u in x:
                close(u, k + lam(x))
    for u in args:
        close(u)
    return args


ident = " (λi.i) "
fst = " (λj k.j) "
snd = " (λj k.k) "
theta = " (λr b.b (r r b)) "
delta = " (λx.x x) "
zero = " (λh i.i) "
succ = " (λh i.h (t h i)) "
decode = f" (λu n.n n {ident} {fst} u) "
arm_y = f" (λr d w.r (w w {ident} {fst})) "
arm_s = f" (λr d w.d r w (d r w) r {decode} w) "
seed = f" (λr w v p y.y (v v r {decode} w)) "
curry = " (λf.(λx.f (x x)) (λx.f (x x))) "
omega = delta + delta
i, k, k2 = map(parse, (ident, fst, snd))
a, d = map(parse, (decode, seed))


def program(choose, raw, twin=False):
    # Each level uses one of the two real dispatch shapes. The other end
    # uses Turing. The full infinite certificate schedule is not simulated.
    def endpoint(flag, data):
        return f"(t {ident} {ident} {flag} {arm_y} {arm_s} {data} {seed} w)"
    e = endpoint(choose, raw)
    e0 = endpoint(fst, f"(t {ident} {ident} {theta} {theta})")
    def label(u, v):
        f = f"(λf g t y z.f f g t (a {u}) ((f f g {succ} y (g f g {succ})) z))"
        g = f"(λf g t.(f f g {succ} (a {v}) (g f g {succ})) (g f g t))"
        return f"(λa.q {f} {f} {g} {zero} (a x) (q {g} {f} {g} {zero}))"
    lab = label(e, e0)
    branch = f"(λx p.p {lab} (w w {ident} {snd} {lab}))"
    # The companion really depends on the changed label. Here the row
    # operator is the zero (Omega c) and the exponent is two.
    op = f"(q {delta} {delta} c)"
    row = f"(λu b.{op} (u u ({op} ({op} b))))"
    auxiliary = f"(λc.q {theta} {theta} (q {row} {row}))"
    if twin:
        branch = f"(λx p.p {lab} {label(e0, e)})"
        auxiliary = ident
    w = parse(f"λw q m.m {branch} {auxiliary}")
    assert normal(w)
    return w


def probes(w, f):
    yield "Curry", ap(parse(curry), f)
    yield "Turing", ap(parse(theta), parse(theta), f)
    for n in range(4):
        call = ap(n, n, *reversed(range(n)))
        block = ap(f, call)
        for _ in range(n + 1):
            block = (block,)
        yield f"diagonal {n}", ap(block, block, *([i] * n))
    if w is None:
        return
    for j, tag in enumerate((i, k, k2, parse(omega))):
        packet = ap(d, tag, w)
        yield f"probe {j}", ap(packet, packet, tag, a, w)


def fixture(w):
    f, v = ap(w, w, i, k), ap(w, w, i, k2)
    assert step(step(ap(a, i, w))) == ap(f, i)
    sample, right = fields(ap(f, i))
    assert right == ap(v, sample)
    # Extract J as a lambda in the actual gate expansion of F.
    body = wh(f)[0]
    p, (first, second) = spine(body[0])
    assert p == 0 and second == ap(v, first)
    classifier = (shift(first, -1, 1),)
    assert step(ap(classifier, i)) == sample
    # First four stage frontiers, plus the empty tail. Check arity and
    # exact first pair at every printed end, including pending arguments.
    front = sample[0]
    for level in range(4):
        lengths = []
        for j in range(6 if level == 0 else 5):
            lengths.append(len(spine(front)[1]))
            front = step(front)
        assert lengths == ([6] if level == 0 else []) + [5, 4, 3, 2, 1]
        _, args = spine(front)
        assert len(args) == 5 and args[3][0] == 0
        # Head expansion leaves a marked item applied to the old tail.
        exposed = args[3][1]
        x, y = fields(exposed)
        assert y == ap(v, x)
        counts["first ends"] += 1
        tail = args[-1][1]
        for _ in range(4 if level == 0 else 3):
            tail = step(tail)
        partner = spine(tail[0])[1][3][1]
        x, y = fields(partner)
        assert y == ap(v, x)
        counts["partners"] += 1
        front = args[-1][0]
    # Standard and diagonal candidates. A common head stop is a direct
    # witness. Check the first label of the reached pair against that stop.
    for name, point in probes(w, f):
        x, y = fields(point)
        assert y == ap(v, x)
        path = list(head_path(point, 24))
        assert any(step(ap(classifier, t)) == x for t in path), name
        counts["fixed probes"] += 1
    # Insert the unrolled classifier body in the other order.
    loop = ap(1, 1, 0)
    template = step(ap(classifier, pair(loop, ap(v, loop))))
    half = ((template,),)
    for tag in (i, k, k2, parse(omega)):
        y = ap(half, half, tag)
        x = pair(y, ap(v, y))
        lhs, rhs = fields(ap(f, x))
        assert step(step(y)) == lhs and rhs == ap(v, lhs)
        counts["rotated joins"] += 1


def twin_checks():
    w = program(snd, ident, twin=True)
    f = ap(w, w, i, k)
    variables = wh(f)[0][0]
    h, (left, right) = spine(variables)
    assert h == 0
    l0, l1 = ((shift(side, -1, 1),) for side in (left, right))
    assert l0 != l1
    for name, point in probes(w, f):
        out = fields(point)
        assert any([step(ap(l, t)) for l in (l0, l1)] == out
                   for t in head_path(point, 24)), name
        counts["two-list probes"] += 1
    # V = Theta (lambda v c. L1(pair c (v c))). Test both coordinates
    # in the context of the actual pair. Compare without expanding L1.
    body = step(ap(l1, pair(0, ap(1, 0))))
    v = ap(parse(theta), parse(theta), ((body,),))
    loop = ap(1, 1, 0)
    half = ((step(ap(l0, pair(loop, ap(v, loop)))),),)
    for tag in (i, k, k2, parse(omega)):
        y = ap(half, half, tag)
        x = pair(y, ap(v, y))
        left, right = fields(ap(f, x))
        assert step(step(y)) == left
        assert wh(ap(v, y)) == right
        counts["two-list joins"] += 1


def axis_checks():
    # Work under the free stage name a (index 0), with x=1 and y=2.
    # Compare both specializations with literal expansions at depth j.
    def advance(t, n):
        for _ in range(n):
            t = step(t)
        return t

    def follow(t, depth, action):
        if depth:
            head, (child, rest) = advance(t, 5)
            return head, (follow(child, depth - 1, action), rest)
        if action == "root":
            return advance(t, 5)
        child, rest = advance(t[1], 3)
        if action == "mixed":
            assert child[0][1][0] == 0
            child = ap(child[0][0], ap(0, 2), child[1])
        return t[0], (child, rest)

    for other in (ident, fst):
        f = f"(λf g t y z.f f g t (a {ident}) ((f f g {succ} y (g f g {succ})) z))"
        g = f"(λf g t.(f f g {succ} (a {other}) (g f g {succ})) (g f g t))"
        j = parse(f"λx a.{f} {f} {g} {zero} (a x) ({g} {f} {g} {zero})")
        t = step(ap(j, 0))[0]
        for depth in range(5):
            mixed = follow(t, depth, "mixed")
            assert sub(mixed, i, 1) == follow(t, depth, "root")
            # A different second end breaks this particular literal join.
            assert (sub(mixed, i, 2) == follow(t, depth, "tail")) == (other == ident)
            counts["axis pairs"] += 1


def address_checks():
    # Use a changing root index and a terminal pair whose second field
    # contains a bound variable and a loop. The decoder ignores that field.
    f = f"(λf g t y z.f f g t (a t) ((f f g {succ} y (g f g {succ})) z))"
    g = f"(λf g t.(f f g {succ} (a t) (g f g {succ})) (g f g t))"
    r = f"(λj.j x (λp.p a ({omega})))"
    b = parse(f"λx a.{f} {f} {g} x (a x) ({g} {f} {g} {r})")
    reader = parse(f"λw.w {ident} {fst}")

    def terminal_value(tail, prefix):
        for _ in range(prefix):
            assert len(spine(tail)[1]) == 6
            tail = tail[1]
        return tail[1]

    for arg in (0, i, k, k2, parse(omega)):
        stage = step(ap(b, arg))[0]
        for j in range(15):
            assert len(spine(stage)[1]) == 5 - j % 5
            tail = stage[1]
            depth = j // 5
            for _ in range(depth):
                assert len(spine(tail)[1]) == 6
                tail = tail[1]
            for n in range(9):
                index = terminal_value(tail, n // 3)
                # Five literal contractions, even when the final result
                # is the free name or an unsolvable application.
                value = ap(reader, (index,))
                for _ in range(5):
                    value = step(value)
                assert value == arg
                counts["addresses"] += 1
                front = tail
                for _ in range(n // 3):
                    front = front[1]
                new = step(front)

                def replace_last(t, depth):
                    if not depth:
                        return new
                    return t[0], replace_last(t[1], depth - 1)

                tail = replace_last(tail, n // 3)
            stage = step(stage)
    for name, point in probes(None, b):
        path = list(head_path(point, 16))
        assert any(step(ap(b, t)) == path[-1] for t in path), name
        counts["address probes"] += 1


if __name__ == "__main__":
    assert step(parse("(λx y.x) (λz.z)")) == parse("λy z.z")
    assert step((((1,),), 0)) == (1,)  # capture-avoiding open control
    axis_checks()
    address_checks()
    twin_checks()
    protected = f"(λf.t {ident} {ident} (λx.f (x x)) (λx.f (x x)))"
    assert not normal(parse(curry))
    for inputs in ((fst, protected), (snd, ident), (snd, fst)):
        fixture(program(*inputs))
    print(dict(counts))
