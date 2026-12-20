"""Finite attacks on the same-action construction. All reductions are pure beta."""
from itertools import product

from algebra import head, lam, pair, parse, paths
from transversals import identity, numeral, omega, step


def block(p, q):
    # One repeating link, with no level counter, for the inner classifier.
    f = f"(λf g a y z.f f g a (a {p}) ((f f g a y (g f g a)) z))"
    g = f"(λf g a.(f f g a (a {q}) (g f g a)) (g f g a))"
    return lambda x: f"(λa.{f} {f} {g} a (a {x}) ({g} {f} {g} a))"


def markers():
    i, j = numeral(0), numeral(1)
    # A constant mark disappears even at a variable.
    bad = block(i, j)
    assert head(parse(f"λd.{bad(i)}"), 3, (0, 0, 1)) == head(
        parse(f"λd.{bad(j)}"), 5, (0, 0))
    for t in (identity, omega, numeral(2)):
        p, q = pair(i, t), pair(j, t)
        mark = block(p, q)
        assert head(parse(mark(p)), 3, (0, 1)) == head(parse(mark(q)), 5, (0,))
        # Same attempted join fails on an open spine. This is only
        # a test of the witnessed paths, not of all possible reductions.
        for k in range(4):
            arg = "(d " + (identity + " ")*k + "d)"
            left, right = (parse(f"λd.{mark(pair(tag, arg))}") for tag in (i, j))
            assert head(left, 3, (0, 0, 1)) != head(right, 5, (0, 0))
    print("constant mark erased, 3 closed joins, 12 failed open joins")


def pending():
    # Use the bound observation name in place of the outer block.
    # Use a literal inner block in both copies, including on a loose Omega.
    mark = block(identity, identity)
    count = 0
    for i, k in product(range(2), range(4)):
        tag = f"({identity} {numeral(i)})"

        def inline(x):
            return f"(λa.a {pair(x, mark(pair(tag, x)))})"

        names = [f"t{j}" for j in range(k)]
        u = "(λd.d " + (omega + " ")*k + ")"
        v = "(λ" + " ".join(names + ["d"]) + ".d " + " ".join(names[::-1]) + ")"
        z = f"(λg d.{inline('(g d d)')})"
        a = f"(λd.{inline(f'({u} d d)')})"
        b = f"({numeral(k)} {step} {z} {v})"
        t = parse(f"{a} {b}")
        saved = t[1]
        for _ in range(3):
            while not lam(t):
                assert t[1] == saved
                t = head(t, 1)
                count += 1
            packet = t[0][1]
            assert lam(packet) and packet[0][0][0] == 0
            t = packet[0][0][1]
            assert t[1] == saved
            assert any(paths(packet[0][1], parse(tag)))
            assert sum(1 for _ in paths(packet, t)) >= 2
    print(count, "head steps, 24 openings with both packet fields")


if __name__ == "__main__":
    markers()
    pending()
