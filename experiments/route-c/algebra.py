"""Attack the argument positions used by route-c-algebra on literal terms."""
from itertools import product
from random import Random

from beta import app, lam, parse, steps, subst
import reference

# The even link is reflexive, the odd link is C(d0,T(d1)) ~ A1.
env = "w f0 f1 g0 g1"
zero = "(λu v.v)"
one = "(λu v.u v)"
tag_a = "(λq.q)"
tag_c = "(λq.q q)"


def pair(x, y):
    return f"(λs.s {x} {y})"


def box(x):
    return pair(x, tag_a)


def cell(p, x):
    return pair(pair(p, x), tag_c)


def label(m):
    return f"(λb.f0 {env} b {zero} (b {m}) (g0 {env} b {zero}))"


def code(p):
    return f"(w {env} {p})"


def install(t):
    for v in D:
        t = subst(t[0], v)
    return t


def term(s):
    return install(parse(f"λ{env}.{s}"))


def call(t, *args):
    for a in args:
        t = (t, a)
    return t


p0, p1 = label(box(zero)), label(box(one))
left, right = cell(p0, code(p1)), box(one)
succ = "(λr h.r (k r h))"
D = tuple(map(parse, (
    f"λ{env} p x.{code(label(cell('p', 'x')))}",
    *(f"λ{env} a k y z.f{i} {env} a k (a {p}) "
      f"((f{1-i} {env} a {succ} y (g{1-i} {env} a {succ})) z)"
      for i, p in enumerate((box(zero), left))),
    *(f"λ{env} a k.(f{1-i} {env} a {succ} (a {q}) "
      f"(g{1-i} {env} a {succ})) (g{i} {env} a k)"
      for i, q in enumerate((box(zero), right))),
)))
W = D[0]
T = call(W, *D)


def contract(t, path):
    # Compare a contraction by index substitution with a named reduction.
    redex = t
    for i in path:
        redex = redex[i]
    result = subst(redex[0][0], redex[1])
    for j in reversed(range(len(path))):
        a = t
        for i in path[:j]:
            a = a[i]
        i = path[j]
        result = a[:i] + (result,) + a[i+1:]
    name, _ = reference._named(t, [], 0)
    assert result == reference._debruijn(reference._contract(name, path), [])
    return result


def head(t, n, prefix=()):
    for _ in range(n):
        r = t
        for i in prefix:
            r = r[i]
        path = prefix
        while app(r) and not lam(r[0]):
            r, path = r[0], path + (0,)
        t = contract(t, path)
    return t


def check_blocks():
    assert not any(list(steps(v)) for v in D)
    assert head(term(p0), 9, (0,)) == head(term(p0), 7, (0, 1))
    # Transport the odd link up to the even root. Check the pending
    # last binder as well as its application to the original tail.
    a = head(term(label(right)), 9, (0,))
    b = head(term(label(left)), 9, (0,))
    child = (0, 1, 0)
    pending = head(a, 8, child)
    assert lam(pending[0][1][0][0])
    assert contract(pending, child) == head(b, 7, child + (1,))
    assert head(call(term(code(p0)), term(code(p1))), 7) == term(code(label(left)))
    # Countercontrol: T itself has infinite order but takes a state as input.
    assert call(T, term(p1)) == term(code(p1))
    for i in range(len(D)+1):
        args = (*D[i:], term(p1))
        assert call(call(W, *D[:i]), *args) == term(code(p1))
    print("normal generators, 9/7 blocks, product link, 6 prefix traps")


def paths(t, marker, path=()):
    if t == marker:
        yield path
    elif isinstance(t, tuple):
        for i, a in enumerate(t):
            yield from paths(a, marker, path + (i,))


def check_arguments():
    # Enter a pre-expanded receiver. Reduce under its binders or consume
    # only part of the supplied stack, then attack the surviving operands.
    markers = [parse("λa.a" + " a" * k) for k in (7, 8, 9)]
    rng = Random(151)
    count = 0
    for r, k in product(range(4), range(1, 4)):
        base = term(code(p0))
        for i in range(r):
            base = head(base, 6, (0,) * i)
        for _ in range(3):
            t = call(base, *markers[:k])
            for j in range(9):
                # Preferentially attack redexes above at least one marker.
                candidates = list(reference._paths(reference._named(t, [], 0)[0]))
                locations = []
                for mark in markers[:k]:
                    pos, = paths(t, mark)
                    locations.append(pos)
                    assert not any(p[:len(pos)] == pos for p in candidates)
                upper = [p for p in candidates if any(q[:len(p)] == p for q in locations)]
                if j != 8:
                    t = contract(t, rng.choice(upper if upper and j % 3 else candidates))
                count += 1
    print("mixed stops with unique input positions", count)


def check_calls():
    # L(v) = T(J(C(d0, v (v E1)))). Expand twice, so every call
    # of arity 0 or 1 exposes a literal binder after the stack is used.
    seed = term(code(p1))
    inner = f"(u u tag (u u tag {code(p1)}))"
    state = label(cell(p0, inner))
    state = label(cell(label(cell(state, "x")), "y"))
    half = term(f"(λu tag x y.{code(state)})")
    omega = parse("(λx.x x) (λx.x x)")
    for tag in (parse(zero), parse(one)):
        y = call(half, half, (omega, tag))
        nested = call(y, call(y, seed))
        for stack in ((), (nested,)):
            initial = call(y, *stack)
            for k in range(3 + len(stack)):
                t = head(initial, k)
                if k < 2:
                    assert t[1] == (stack[-1] if stack else (omega, tag))
                elif k == 2 and stack:
                    assert t[1] == nested
                else:
                    assert lam(t)
                    assert any(paths(t, nested))
    print("nested calls, both tags and stack lengths checked")


if __name__ == "__main__":
    check_blocks()
    check_arguments()
    check_calls()
