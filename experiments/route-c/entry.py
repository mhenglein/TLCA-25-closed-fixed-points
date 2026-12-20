"""Route C. Try to shift the designated recursive payload, then attack its operands."""
from itertools import product

from algebra import (D, T, call, cell, code, contract, head, label, lam, one,
                     p0, p1, parse, paths, term, zero)


def words():
    # Each bit means this payload is kept. P,Q stand for unchanged
    # printed and unprinted slots. X can vary. R must match in order.
    total = 0
    for n in range(1, 8):
        for pattern in product("PQRX", repeat=n):
            if "R" not in pattern or pattern.count("X") > 1:
                continue
            for x, y in product((0, 1), repeat=2):
                a, b = [[i for i, c in enumerate(pattern)
                         if c in "QR" or (c == "X" and bit)] for bit in (x, y)]
                if len(a) == len(b):
                    assert a == b
                total += 1
    # Two uncontrolled positions: the R at index 1 misses its mate.
    a, b = ("", "a", "b"), ("a", "b", "")
    assert "".join(a) == "".join(b) and a[1] != b[1]
    # One uncontrolled position, but forgetting order also loses.
    assert sorted("ab") == sorted("ba") and "ab" != "ba"
    print(total, "alignment cases, two rejected relaxations")


def check_erasing_input():
    # S ignores its argument. Restoration must tolerate local h and
    # the inner pair binder, neither of which was in the original code.
    goal = term(code(label(cell(p0, code(p1)))))
    assert head(call(term(code(p0)), term(code(p1))), 7) == goal
    junk = "(λq.q q) (λq.q q)"
    body = code(label(cell(p0, f"(v (b s v ({junk})))")))
    operator = term(f"(λv.{body})")
    e = term(code(p1))
    source = head(call(operator, (e,)), 1)
    outer, inner = sorted(paths(source, (e,)), key=len)
    assert inner != outer and outer[-1] == 0
    assert contract(source, outer[:-1]) == goal
    # A mark at a partial generator, before the state is supplied.
    assert call(T, term(p1)) == e
    print("entry by erasure with two local binders and a generator prefix")


def check_projectors():
    payload = term(cell(p0, code(p1)))
    state = term(label(cell(p0, code(p1))))
    for project in ("λp.p (λx y.x)", "λp.p (λx y.y)", "λp.p"):
        h = parse(project)
        assert lam(head((h, payload), 4 if "λx" in project else 1))
        front = head((state, h), 1)
        for _ in range(4):
            # At the state the same projector only travels as h.
            cursor = front
            for expected in (None, None, parse(zero), h, *D[::-1]):
                if expected is not None:
                    assert cursor[1] == expected
                cursor = cursor[0]
            assert cursor == D[1]
            front = head(front, 9)
    print("three projectors through four front blocks each")


def check_stacks():
    # Two explicit leading binders, one hidden operand. The operand
    # mentions local binders, the supplied argument and a recursive call.
    q = "(r r t (b s x (r r t)))"
    state = label(cell(label(cell(label(cell(p0, q)), "x")), "y"))
    half = term(f"(λr t x y.{code(state)})")
    omega = parse("(λz.z z) (λz.z z)")
    seeds = [call(half, half, (omega, parse(tag))) for tag in (zero, one)]
    total = 0
    for a, b in (seeds, seeds[::-1]):
        for arg in (b, (omega, b), T, term(p0), parse("λx.x x"), (b, a)):
            start = (a, arg)
            assert head(start, 2)[1] == arg
            end = head(start, 3)
            assert lam(end)
            assert len(list(paths(end, arg))) >= 2
            # A whole copy of the original seed remains as the operator
            # of a call, independently of any hidden copies in the operand.
            assert any(path[-1:] == (0,) for path in paths(end, a))
            total += 1
    print(total, "stacks including opposite tags and non-display operands")


if __name__ == "__main__":
    words()
    check_erasing_input()
    check_projectors()
    check_stacks()
