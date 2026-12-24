"""A small two-pass gate with the real D. The exterior list is omitted."""
from itertools import product

from beta import parse, steps, lam
from copy_patterns import get, residual, uses
from directions import D, I
from perfect import check_step

# The all-I traversal returns I. At K the second traversal returns R
# with k=K, i=I. It copies x into a discarded argument. The extra e e
# in the last field gives a distinct, unmarked D D.
R = '(λe x.k (λa.a e (a x) (a (e e i))) x)'
Q = f'(λj c k i.k (λt.t {R}) (λu v.v) i)'
P = parse(f'{D} {D} {Q}')
DELTA = parse(f'{D} {D}')
NEXT = (0, 1, 1, 0)
OLD = (0, 0, 1, 1)
OTHER = (0, 1, 1, 0)
assert next(steps(parse(Q)), None) is None


def move(t, marks, p):
    out = {}
    for q, gen in marks.items():
        if p == q:
            out[p+NEXT] = gen+1
        else:
            for new in residual(t, q, p):
                assert new not in out
                out[new] = gen
    t = check_step(t, p)
    assert all(get(t, q) == DELTA for q in out)
    return t, out


def head(t):
    path = ()
    while not lam(t[0]):
        path += (0,)
        t = t[0]
    return path


def test(pre, discard):
    t, marks = P, {(0,): 0}
    # Fire successors before supplying the waiting q. Activation inside
    # a discarded copy should not force another surviving opening.
    for _ in range(pre):
        t, marks = move(t, marks, next(iter(marks)))
    root = ()
    discarded = 0
    for level in range(max(pre, 1)):
        while not lam(get(t, root)):
            p = root+head(get(t, root))
            if discard and len(marks) > 1:
                arg = p+(1,)
                candidates = [q for q in marks if q[:len(arg)] == arg]
                if candidates and not list(uses(get(t, p+(0, 0)))):
                    victim = candidates[0]
                    before = len(marks)
                    t, marks = move(t, marks, victim)
                    t, marks = move(t, marks, p)
                    assert len(marks) < before
                    discarded += 1
                    continue
            t, marks = move(t, marks, p)
        assert get(t, root+OTHER) == DELTA and root+OTHER not in marks
        root += OLD
    assert get(t, root) == P
    assert marks == {root+(0,): max(pre, 1)}
    if discard:
        assert discarded == max(pre, 1)
    return t


def thresholds():
    # Forward chain indexed in the order sections are applied.
    # Check that all intermediate comparisons see the same suffix.
    cases = 0
    for sequence in product(((1, 0), (1, 8), (2, 4), (7, 1)), repeat=6):
        start = max(b-sum(l for l, _ in sequence[:i])
                    for i, (_, b) in enumerate(sequence))
        prefix = start
        suffix = (2, -1, 3)
        word = (0,)*start+suffix
        for ell, threshold in sequence:
            assert prefix >= threshold
            word = (0,)*ell+word
            prefix += ell
            assert word[prefix:] == suffix
        if start:
            assert any(start-1+sum(l for l, _ in sequence[:i]) < b
                       for i, (_, b) in enumerate(sequence))
        cases += 1
    print(cases, 'changing threshold checks')


if __name__ == '__main__':
    for pre in range(6):
        assert test(pre, False) == test(pre, True)
    print('12 gate runs, including pending and discarded activations')
    thresholds()
