"""A register carrying an arbitrary guarded term, with two-slot fields."""
from itertools import product

from beta import parse
from directions import D, I, K, O, branches, fill, fire, label, open_field, step
from recurrence import at, erase, positions

left, right = (0, 0, 1), (0, 1)
identity = parse(I)


def guard(t, i):
    if isinstance(t, tuple):
        t = tuple(guard(a, i + (len(t) == 1)) for a in t)
    return i, t


def program(t):
    # In λg i k.k (guard t) (g g (i I)), i is index 1 in the pair.
    g = (((((0, guard(t, 1)), ((2, 2), (1, identity))),),),)
    z = ((g, g), identity)
    y = parse(f'λy t h a.a {D} (t {K}) (y y (t (λu v.v)) h)')
    # Substitute t and y into the controller without embedding them as text.
    template = parse(f'λm v x t h a.a {D} (v v t h) (x x (λk.k m t) h)')
    x = erase(fire(fire(label(((template, t), y)), (0,)), ()))
    return z, (((x, x), z), parse(O))


def expand(w, pos, t):
    for q in ((0,), ()):
        w = fire(w, pos+q)
    for p in positions(t):  # top-down stripping, including under lambdas
        w = fire(w, pos+left+p)
    w = fire(w, pos+right+(1,))
    assert erase(at(w, pos+left)) == t
    return w


def select(w, z, t):
    if erase(at(w, (0,))) == z:
        w = expand(w, (0,), t)
    for p in ((), (0,), ()):
        w = fire(w, p)
    return w


def arrive(w, k, n, z, t):
    for _ in range(n):
        w = at(open_field(w), right)
    w = at(open_field(w), left)
    for _ in range(k):
        child = at(open_field(w), right)
        arg = select(at(child, right), z, t)
        # Replace the argument by its reduct. A projection is a closed term.
        p, ((q, (op, _)), h) = child
        w = p, ((q, (op, arg)), h)
    w = select(at(open_field(w), left), z, t)
    assert erase(w) == t
    return w


def check(t, limit):
    z, src = program(t)
    w = label(src)
    a = at(open_field(w), right)
    b = expand(w, right, t)
    assert erase(a) == erase(b)
    for k in range(limit+1):
        slow = arrive(w, k, 0, z, t)
        fast = arrive(w, k, k+1, z, t)
        paths = set(map(''.join, product('RA', repeat=k+1)))
        v = arrive(label(erase(b)), k, 0, z, t)
        shifted = arrive(w, k, 1, z, t)
        for p in positions(t):
            if p:
                assert fill(at(v, p)[0], b) == at(slow, p)[0]
                assert fill(at(v, p)[0], a) == at(shifted, p)[0]
            assert paths <= set(branches(at(slow, p)[0]))
            if p:
                assert len(at(fast, p)[0]) == 1
        # Replacing a whole term's root word can change only its new root.
        # Compare every one-step reduct, with both orders of internal work.
        for p in positions(t):
            v = erase(at(slow, p))
            if (isinstance(v, tuple) and len(v) == 2 and
                    isinstance(v[0], tuple) and len(v[0]) == 1):
                # The examples contracted here have only closed operands
                # or variables used without crossing another binder.
                r = fire(fast, p)
                assert r[1] == step((((),), fast[1]), p)[1]
                r = fire(slow, p)
                assert all(paths <= set(branches(at(r, q)[0]))
                           for q in positions(erase(r)))
    print(len(list(positions(t))), 'sites through offset', limit)


def costs():
    # Distinguish a bound on loss from a lower bound relative to the minimum.
    for tau, c, k in product(range(1, 18), range(12), range(21)):
        base = max(0, tau-c)
        guarded = base+k+1
        assert guarded-base == k+1
        for h in (c+1, c+7):
            assert base+h+3 > tau
    # Test the strict comparison at the boundary without a guard allowance.
    tau, c = 8, 5
    assert (tau-c) + (c-3) + 3 == tau
    print('4284 minimum comparisons')


if __name__ == '__main__':
    for sample in (I, O, f'(λv.v) {D}', 'λu.(λx.x) u'):
        check(parse(sample), 5)
    costs()
