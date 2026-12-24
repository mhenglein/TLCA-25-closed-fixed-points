"""Two reducers on the controls and finite head tests in route-c-probe.md."""
from itertools import product

from beta import app, cone, head, lam, parse
from inert import apply, contract, head_steps
from menu import cell
from probe import I, OMEGA
from transmission import stage, tail, NEXT


K = parse(r"\x y.x")
N = parse(r"\x y z.z")
triple = parse(r"\x.x x x")
W = cell(OMEGA, I)  # finite sample. No property of W is used by the selector.


def recursive_operator():
    # Literal finite λ-templates with Turing's combinator. Unfold exactly,
    # without reducing any inner occurrence of the recursive operator.
    omega = r"((\x.x x) (\x.x x))"
    theta = r"((\x f.f (x x f)) (\x f.f (x x f)))"
    pair = r"(\k.k i a)"
    g = r"((\r t.f (r r t)) (\r t.f (r r t)))"
    builder = rf"(\i.{theta} (\a.{g} {pair}))"
    selector = rf"(\u v s w t.{builder} (s (\x y z.z)))"
    body = rf"(\f.{omega} {selector} {omega} (\w.w))"
    f = (parse(theta), parse(body))
    c = contract((parse(rf"\f.{selector}"), f), ())
    assert head_steps(f, 3) == apply(OMEGA, c, OMEGA, I)
    build = contract((parse(rf"\f.{builder}"), f), ())
    r = contract((parse(r"\f r t.f (r r t)"), f), ())
    for y in [cell(K, I), cell(OMEGA, K)]:
        for s, i in [(OMEGA, (OMEGA, N)), (y, I)]:
            a = contract((build, i), ())
            assert head_steps(a, 3) == apply(r, r, cell(i, a))
            d = apply(y, c, s, I)
            call = contract((parse(r"\f r t.f (r r t)"), d), ())
            result = head_steps(apply(call, call, K), 8)
            assert result == (build, (s, N))
            if s == y:
                for pos in [(1,), (1, 0), (1,)]:
                    result = contract(result, pos)
            assert contract(result, ()) == a
    for x in [I, K]:
        proof = cone((OMEGA, x))
        assert proof.complete and set(proof.parents) == {(OMEGA, x)}
    print('recursive F and both A selectors replayed; Ω operand retained')


def selectors():
    # Abstract Z_f as a closed tag builder. Neither reducer enters the builder.
    template = parse(r"\Z u v s w t.Z (s (\x y z.z))")
    cases = 0
    for left, right, builder in product([I, OMEGA, K], repeat=3):
        c = contract((template, builder), ())
        y = cell(left, right)
        for use_y in [False, True]:
            s = y if use_y else OMEGA
            t = apply(y, c, s, W, left)
            t = head_steps(t, 6)  # pair, then C at five arguments
            assert t == (builder, (s, N))
            if use_y:
                for path in [(1,), (1, 0), (1,)]:
                    t = contract(t, path)
            assert t == (builder, I if use_y else (OMEGA, N))
            cases += 1
    print(cases, 'selector checks with independent substitution')


def rigid():
    cases = 0
    # Unfold the protected C. Even edited trailing arguments cannot change
    # the new head when the displayed outer Ω is replaced by a pair.
    for k in range(6):
        c = apply(triple, *([triple] * (k+1)))
        assert head_steps(c, 1) == (c, triple)
        assert head(c, 12, 500) == '⊥'
        for z, s, w in product([OMEGA, cell(I, I), cell(K, OMEGA)], repeat=3):
            f = apply(z, c, s, w)
            if lam(z):
                t = head_steps(f, 1)
                assert t == apply(c, z[0][0][1], z[0][1], s, w)
                assert head_steps(t, 1) == apply(c, triple, z[0][0][1], z[0][1], s, w)
            else:
                assert head(f, 12, 500) == '⊥'
                assert head_steps(f, 1) == f
            cases += 1
    # Negative control: with a selector a single edited operator is a binder.
    assert lam(head_steps(apply(cell(I, K), parse(r"\u v s w t.t"), I, W), 5))
    print(cases, 'rigid heads and a binder-producing edit')


def tagged_calls():
    for f in [apply(OMEGA, I, OMEGA, W), K, OMEGA]:
        r = contract((parse(r"\f r t.f (r r t)"), f), ())
        for t in [I, K, OMEGA, cell(I, K)]:
            call = apply(r, r, t)
            assert app(call) and lam(head_steps(call[0], 1))
            assert head_steps(call, 2) == (f, call)
    print('12 parameter unfoldings checked')


def slots():
    # A finite schematic spine. At index 0 both test prints reduce to Ω.
    # Repeating the enclosing stage tests transport of a deeper join.
    def wrap(tree, levels):
        for _ in range(levels):
            tree = stage(I, OMEGA, (tree, tail(I)))
        return (tree,)

    count = 0
    for x in [I, K, OMEGA]:
        for levels in range(4):
            path = (0,) + (1, 0) * levels
            for front in [True, False]:
                u = wrap(stage(I, x, tail(I)), levels)
                base = path if front else path + (1,)
                for j in reversed(range(5 if front else 3)):
                    u = contract(u, base + (0,)*j)
                u = contract(u, base + ((0, 1, 1, 0) if front else (0, 0, 1, 1, 0)))
                a, b = (OMEGA, x) if front else (x, OMEGA)
                assert u == wrap(stage(I, a, (stage(NEXT, b, tail(NEXT)), tail(I))), levels)
                count += 1
    print(count, 'front/back slot reductions under enclosing stages')


if __name__ == '__main__':
    recursive_operator()
    selectors()
    rigid()
    tagged_calls()
    slots()
