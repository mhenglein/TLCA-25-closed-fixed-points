"""Falsify shortcuts for lists of normal terms. Two independent beta steppers."""
from itertools import product
from beta import parse, steps, lam, app, head, size, lift
from check import terms
from perfect import check_step
from window_cost import I, pair, field, heads

omega = '((λx.x x) (λx.x x))'
h = '(λh.' + pair(I, '(h h)') + ')'
stream = f'({h} {h})'
ident = parse(I)


def pitfalls():
    # Normal syntax with an identity parameter can already produce divergence.
    dup = parse('(λu.u (λx.x x) (λx.x x))')
    assert next(steps(dup), None) is None
    assert check_step(check_step((dup, ident), ()), (0,)) == parse(omega)
    # A parameter with an external head can itself have an infinite tree.
    t = parse(f'λz.z {stream}')
    assert head(t[0], 10, 100) == (0, 0, (parse(stream),))
    assert check_step(parse(stream), ()) == parse(pair(I, stream))
    # With no visible stream, one opaque parameter can supply the entire J.
    j = field(I, I)
    raw = parse('λx.' + pair(I, 'x'))
    assert next(steps(raw), None) is None
    assert check_step((raw, parse(j)), ()) == parse(pair(I, j))
    # An arbitrary finite prefix can be supplied without any parameter.
    prefix = I
    for _ in range(12):
        prefix = pair(I, prefix)
        assert next(steps(parse(prefix)), None) is None


def visible(t):
    count = 0
    while True:
        node = head(t, 30, 2000)
        assert node is not None
        if node == '⊥' or node[:2] != (1, 0) or len(node[2]) != 2:
            return count
        count += 1
        assert count <= 12
        t = node[2][1]


def cold():
    # Keep z free by stepping under the outer binder. Include a hidden stream.
    data = [parse('λz.' + t)[0] for t in
            ('z', f'(z {stream})', f'(λx.z x {stream})', omega, f'(λx.{omega} x)')]
    cases = 0
    for n in range(1, 8):
        for body in terms(n, 2):
            if next(steps(body), None) is not None:
                continue
            for u, v in product(data, repeat=2):
                applied = (((((body,),), u), v),)
                result = heads(applied, (0,), 2)[0]
                assert visible(result) <= size(body)
                cases += 1
    return cases


def compile_body(source, gate, depth=0):
    # gate is neutral with a free parameter. Shift it under each binder.
    if lam(source):
        return (compile_body(source[0], gate, depth+1),)
    if app(source):
        a, b = (compile_body(v, gate, depth) for v in source)
        return ((lift(gate, depth), a), b)
    return source


def replay(t, path, source, cost):
    if lam(source):
        return replay(t, path+(0,), source[0], cost)
    if app(source):
        t = replay(t, path+(0, 1), source[0], cost)
        t = replay(t, path+(1,), source[1], cost)
        for block in cost:
            t = heads(t, path+(0, 0), block)
        t = check_step(t, path+(0,))
    return t


def hot():
    # State is obtained from the second input by projection. First input
    # supplies the identity after two binders and two ignored operands.
    arg = parse(f'λa b.b {omega} a')
    gate = parse('λu v.u (λx.x) (λa b x.x)')[0][0]
    state = parse(stream)
    data = parse(pair(stream, omega))
    proj = parse('λa b.a')
    cases = 0
    for n in range(1, 8):
        for program in terms(n, 0):
            source = (program, (0, proj))
            nf = ((compile_body(source, gate),),)
            assert next(steps(nf), None) is None
            value = heads(((nf, arg), data), (), 2)
            result = replay(value, (), source, (2, 2))
            assert result == (program, (data, proj))
            assert heads(check_step(result, (1,)), (1,), 2) == (program, state)
            cases += 1
    return cases


if __name__ == '__main__':
    pitfalls()
    print('shortcut controls passed, bounded inactive and active cases:', cold(), hot())
