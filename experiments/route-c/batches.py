"""Falsification controls for route-c-batches.md. Finite tests, not a beta proof."""
from itertools import combinations, product

import beta
import reference


def wrapper_tests():
    delta = beta.parse("λx.x x")
    omega = delta, delta
    wrap = omega, omega
    pins = [(omega, beta.parse(s)) for s in ("λx y.x", "λx y.y")]
    for steps in beta.steps, reference.steps:
        for t in pins:
            assert list(steps(t)) == [((0,), t)]
            assert t not in (wrap, omega)
        for t in pins + [(pins[0], pins[1]), (delta, delta)]:
            expected = [((0, i), (wrap, t)) for i in (0, 1)]
            expected += [((1,) + p, (wrap, v)) for p, v in steps(t)]
            assert sorted(steps((wrap, t))) == sorted(expected)


def test_pair_boundary():
    k = beta.parse("λx y.x")
    other = beta.parse("λx y.y")
    identity = beta.parse("λx.x")
    pair = beta.parse("λu v s.s u v")
    omega = beta.parse("(λx.x x)(λx.x x)")
    a = beta.parse("λs.s (λx.x) (λx.x)")
    # This is the body of w with one free index for the outer s.
    w = ((((0, (k, omega)), (k, identity)), (k, (k, a))),)

    def reaches(term, target, reduce):
        for _ in range(12):
            if term == target:
                return True
            step = next(reduce(term), None)
            if step is None:
                return False
            term = step[1]
        return False

    for reduce in beta.steps, reference.steps:
        for reader, expected in ((k, omega), (other, identity), (pair, a)):
            assert reaches((w, reader), expected, reduce)
        assert reaches((a, pair), a, reduce)
        rebuilt = beta.parse("λs.s ((λx.x x)(λx.x x)) (λx.x)")
        assert reaches((((pair, omega), identity), pair), rebuilt, reduce)


def subsets(items):
    for n in range(len(items) + 1):
        for xs in combinations(items, n):
            yield frozenset(xs)


def maximal(sets):
    return {s for s in sets if not any(s < t for t in sets)}


def test_domains():
    # 3 extra first coordinates. Pair probes come in two copies,
    # one with a fixed second coordinate and one with a nonfixed one.
    rows = list(subsets(range(3)))
    probes = list(product(range(3), (0, 1)))
    samples = list(subsets(probes))
    fixed = frozenset(p for p in probes if p[1])
    families = 0
    for family in subsets(rows):
        if not family:
            continue
        direct = {fixed}
        direct.update(frozenset(p for p in probes if p[0] in r) for r in family)
        recovered = maximal(direct)
        assert len(recovered) <= len(maximal(family)) + 1
        for s in samples:
            assert any(s <= r for r in recovered) == (
                s <= fixed or any({i for i, _ in s} <= r for r in family))
        families += 1
    print(families, "row families,", len(samples), "samples each")
    # Taking a union with the automatic domain may exceed both domains.
    mixed = {(0, 0), (1, 1)}
    assert not mixed <= fixed and not any({0, 1} <= r for r in ({0}, {1}))


def combine(left, right):
    # Two positive slots minus a single constant token. No information
    # about the order of the slots or the origin of the constant is used.
    for negative in set(left[:1] + right[:1]):
        out = []
        for x, y in zip(left, right):
            if negative == x:
                out.append(y)
            elif negative == y:
                out.append(x)
            else:
                break
        else:
            yield tuple(out)


def close(vectors):
    # Arbitrary nesting and sharing of this finite binary operation.
    seen = set(vectors)
    while True:
        new = {z for x in seen for y in seen for z in combine(x, y)}
        if new <= seen:
            return seen
        seen |= new


def test_mixing():
    # Coordinates are the two pins and two further inputs 2,3.
    # No row contains both further inputs. We grant arbitrary answers
    # at them and even arbitrary changes between nonzero pin values.
    colors = range(4)
    allowed = {w for w in product(colors, repeat=4)
               if (w[0] != 0 and w[1] != 0) or w == (0,) * 4}
    outputs = close(allowed)
    assert all((w[0] == 0) == (w[1] == 0) for w in outputs)
    # Without rigidity a single anomalous slot can combine with a second
    # row. Neither row has the required two pin answers on its own.
    weak = allowed | {(0, 2, 2, 2)}
    assert not any(w[:2] == (0, 1) for w in weak)
    assert (0, 1, 1, 1) in close(weak)
    print(len(outputs), "possible vectors after mixing")


if __name__ == "__main__":
    wrapper_tests()
    test_pair_boundary()
    test_domains()
    test_mixing()
