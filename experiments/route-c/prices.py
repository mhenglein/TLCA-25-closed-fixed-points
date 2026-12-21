"""Finite controls for literal price dispatch and the threshold rows."""
from itertools import product

from algebra import call, head
from beta import app, lam, parse, steps, subst
from kits import opening
from wheels import I, K


def develop(t):
    if lam(t):
        return (develop(t[0]),)
    if not app(t):
        return t
    f, a = map(develop, t)
    return subst(f[0], a) if lam(t[0]) else (f, a)


def dispatch():
    # Normal open constants for the numeral accumulator, count supplied
    # after selection. The continuation inserts literal n into Eval n.
    loop = parse("λr n f k.n (k f) (λm.r r m (λz s.s f) k)")
    assert not list(steps(loop))
    front = parse("λn u a.a ((λv.v) n) (λx.x)")
    numeral = K
    total = 0
    for _ in range(10):
        for lag in (0, 1, 5, 23):
            arg = numeral
            for _ in range(lag):
                arg = (I, arg)
            current = call(loop, loop, arg, K, front, I)
            for _ in range(200):
                if lam(current):
                    break
                assert app(current) and current[1] == I
                current = head(current, 1)
            assert current == (((0, (I, numeral)), I),)
            # Direct insertion of the computed count leaks the timestamp.
            assert (head(call(front, arg, I), 2) == current) == (lag == 0)
            total += 1
        numeral = (((0, numeral),),)
    print(total, "literal dispatches and timestamp controls")


def rows():
    # F = λx a.a x I. The guarded template encodes both applications.
    z = parse("λh p a.p (λv.v) (λx y.x) (λv.v) (λv.v) (h p) a")
    make = parse("λm q i j k l.j (λx a.i (i a x) (λv.v)) (λr.r m q)")
    phase = K
    codes = set()
    for level in range(1, 11):
        g = level + 9
        args = " ".join(["(λx.x)"] * g)
        params = " ".join(f"u{j}" for j in range(g))
        gen = parse(f"λz {params} r.z (r {args} r)")
        n = head(head((gen, z), 1), 1, (0,) * (g+1))
        assert not list(steps(n))
        for tag in (I, K, parse("λx.x x")):
            code = head(call(make, phase, tag), 2)
            assert code not in codes and not list(steps(code))
            codes.add(code)
            term = call(n, *([I] * g), n, code)
            w = term
            for _ in range(g):
                assert app(w) and w[1] == code
                assert len(list(steps(w))) == 1
                w = develop(w)
            a = opening(w)
            assert a == (call(code, I, K, I, I, term, 0),)
            # Six selector steps, one parallel round just on F',
            # then two steps to consume the recursive call and receiver.
            b = head(a, 6, (0,))
            f = develop(b[0][0][0])
            assert head((call(f, term, 0),), 2, (0,)) == (((0, term), I),)
        phase = (((0, phase),),)
    print(len(codes), "distinct row codes and nine-round right openings")


def histories():
    tested = 0
    for cells in product(range(5), repeat=5):
        old = 0
        lit = set()
        for price in cells:
            if price:
                lit.update(range(1, price+1))
            old = max(old, price)
            assert all((m in lit) == (m <= old) for m in range(1, 6))
            tested += 1
    # Firing only the exact price misses lower thresholds after a jump.
    assert 2 not in {1, 4} and 2 <= max(1, 4)
    print(tested, "finite prefixes, with gaps and repeated prices")


if __name__ == "__main__":
    dispatch()
    rows()
    histories()
