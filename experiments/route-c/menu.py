"""Check the two-input identification, tree projections, and failure controls."""
from beta import app, cone, lam, lift, parse, size, steps
from inert import apply, contract, head_steps
from patterns import K, S, tree
from probe import I, OMEGA
import reference


def cell(x, u):
    return (apply(0, lift(x, 1), lift(u, 1)),)


def fields(term):
    assert lam(term) and app(term[0]) and app(term[0][0])
    assert term[0][0][0] == 0
    return term[0][0][1], term[0][1]


def merge(x, y, z):
    # x,y,z closed. In the first body u and r have indices 0 and 1.
    r = ((((1, 1), cell(x, 0)),),)
    s = (cell(y, (0, 0)),)
    a, b = (r, r), (s, s)
    return (a, cell(z, b)), (a, b)


def read(term, xs, ys, zs):
    """Parse the pending functions on a reduct with finite payload cones."""
    fn, data = term
    while lam(fn):
        fn, stack = fn[0]
        n = 0
        while lam(stack):
            x, stack = fields(stack)
            assert x in xs
            n += 1
        assert n > 0 and stack == n
    assert app(fn)
    for r in fn:
        assert r in {merge(x, I, I)[1][0][0] for x in xs}
    vals = []
    while lam(data):
        v, data = fields(data)
        vals.append(v)
    assert app(data) and all(
        s in {merge(I, y, I)[1][1][0] for y in ys} for s in data)
    assert any(v in zs and all(s in xs for s in vals[:i])
               and all(t in ys for t in vals[i+1:]) for i, v in enumerate(vals))


def check_merge():
    joins = checked = 0
    cases = [(I, K, S), (OMEGA, I, K), ((I, K), (I, OMEGA), (I, S)),
             (I, I, OMEGA), (K, (I, K), (I, OMEGA))]
    for x, y, z in cases:
        at_x, base = merge(x, y, x)
        at_y, _ = merge(x, y, y)
        assert head_steps(base, 2) == at_x
        assert contract(base, (1,)) == at_y
        joins += 2
        args = [cone(t) for t in (x, y, z)]
        assert all(c.complete for c in args)
        payloads = [set(c.parents) for c in args]
        t = merge(x, y, z)[0]
        for u in cone(t, limit=80, nodes=3*size(t)).parents:
            read(u, *payloads)
            assert list(steps(u)) == list(reference.steps(u))
            checked += 1
    # Negative control for capture. Omitting the shift would bind the
    # tail of a cell to its own receiver instead of the outer u.
    assert cell(I, 0) != (apply(0, I, 0),)
    assert head_steps((cell(K, OMEGA), K), 3) == K
    print(joins, "joins and", checked, "pending reductions, including equal labels")


def edit(term, path, replacement):
    """Unfold only the specified spine, changing one top field."""
    for _ in range(8):
        if lam(term):
            break
        term = head_steps(term, 1)
    assert lam(term)
    values, cursor = [], term[0]
    while app(cursor):
        values.append(cursor[1])
        cursor = cursor[0]
    assert cursor == 0 and len(values) == 4
    values.reverse()  # all four fields are independent of the receiver
    if path:
        i = 1 + path[0]
        values[i] = edit(values[i], path[1:], replacement)
    else:
        values[0] = replacement
    return (apply(0, *values),)


def get(term, path):
    for i in [*(1 + j for j in path), 0]:
        select = parse("λa b c d."+"abcd"[i])
        term = head_steps((term, select), 5)
    return term


def check_projection():
    tests = 0
    d = merge(I, K, I)[1]
    for path in [[], [0], [1], [0, 1, 2]]:
        for u in [I, S, OMEGA, d]:
            assert get(edit(tree(), path, u), path) == u
            tests += 1
    print(tests, "exact readbacks through tree addresses, divergent fillings included")


def check_hits():
    u = tree()
    f = (apply(OMEGA, 0, u),)
    r = ((apply(OMEGA, apply(1, 1, 0), u),),)
    for tag in (K, S, I):
        p = apply(r, r, tag)
        assert head_steps(p, 2) == contract((f, p), ())
    # Q forgets the changed field in the simple, noninjective presentation.
    # Use F = I in this control.
    for w in (I, K, OMEGA):
        assert head_steps((cell(S, w), K), 3) == S
    # The first field can even be a free name under a closing binder.
    body = ((cell(0, u), K),)
    for pos in [(0,), (0, 0), (0,)]:
        body = contract(body, pos)
    assert body == I
    print("three fixed joins and projection erasing the second field checked")


if __name__ == "__main__":
    check_merge()
    check_projection()
    check_hits()
