"""§76. Full affine equalities (166) and small exact polyhedral controls.

Characters for signs and magnitudes are reduced separately. No floating
point or search. Each interval uses rational multiplicities. A cost guard
throws UNKNOWN, which does not mean that an interval is empty.
"""
from fractions import Fraction as Q
from collections import Counter
from box_words import add, reduce_pair, insert
from terminal_use import examples, shared, guard, finite

stats = Counter()


def exponent(w):
    v = {}
    for a in w:
        v = add(v, {abs(a): 1}, 1 if a > 0 else -1)
    return v


def reduce_sign(k, basis):
    for j, b in basis.items():
        if k & j:
            k ^= b
    return k


def parity(v):
    return sum(1 << j for j, a in v.items() if a % 2)


def slopes(rels, flat=False):
    basis, signs = {}, {}
    for w in rels:
        v = exponent(w)
        h = reduce_sign(parity(v), signs)
        if h:
            signs[h & -h] = h
        insert(*reduce_pair(v, {}, basis), basis)

    def char(v):
        if flat:
            return ()
        r = reduce_pair(v, {}, basis)[0]
        return tuple(sorted(r.items())), reduce_sign(parity(v), signs)

    return char


def offset(w, char):
    # t_j has coefficient s^prefix, or -s^(prefix-e_j) for an inverse.
    pos, terms = {}, {}
    for a in w:
        if a < 0:
            pos = add(pos, {-a: 1}, -1)
        letter = (abs(a), char(pos))
        terms = add(terms, {letter: 1}, 1 if a > 0 else -1)
        if a > 0:
            pos = add(pos, {a: 1}, 1)
    return terms


def canon(row):
    if not row:
        return ()
    s = Q(1, abs(row[min(row)]))
    return tuple(sorted((i, c*s) for i, c in row.items()))


def project(equal, n):
    # Variables 0,...,n-1 are uses. Symbol n is the remaining length.
    # Column n+1 stands for 1. All rows of inequalities have value >= 0.
    basis, inequalities = {}, set()
    for row in equal:
        v = reduce_pair(row, {}, basis)[0]
        if v and min(v) >= n:
            inequalities.update((canon(v), canon(add({}, v, -1))))
        else:
            insert(v, {}, basis)
    for j in range(n+1):
        inequalities.add(canon(reduce_pair({j: 1}, {}, basis)[0]))
    inequalities.discard(())
    while True:
        both = {}
        for row in inequalities:
            for j, a in row:
                if j < n:
                    both.setdefault(j, [0, 0])[a > 0] += 1
        if not both:
            break
        j = min(both, key=lambda k: (both[k][0]*both[k][1], k))
        plus, minus, keep = [], [], set()
        if both[j][0]*both[j][1] > 2048:
            raise RuntimeError("UNKNOWN: elimination size limit")
        for row in inequalities:
            r = dict(row)
            if j in r:
                (plus if r[j] > 0 else minus).append(r)
            else:
                keep.add(row)
        for a in plus:
            for b in minus:
                keep.add(canon(add(a, b, -a[j]/b[j])))
                stats["opposite sign pairs"] += 1
        keep.discard(())
        inequalities = keep
    lo, hi = Q(0), None
    for row in inequalities:
        r = dict(row)
        a, b = r.get(n, 0), r.get(n+1, 0)
        if a > 0:
            lo = max(lo, -b/a)
        elif a < 0:
            hi = -b/a if hi is None else min(hi, -b/a)
        elif b < 0:
            return None
    if hi is not None and hi < lo:
        return None
    return lo, hi


def system(example, flat=False):
    eq, ell, d = example
    bound = [j for j, (x, *_) in enumerate(eq) if x == -1]
    n = len(bound)
    char = slopes([w for j in bound for w in eq[j][1:3]], flat)
    cols = []
    for (x, a, b, r), l in zip(eq, ell, strict=True):
        if char(exponent(a)) != char(exponent(b)):
            assert x == 1
            cols.append(None)
            continue
        col = add(offset(a, char), offset(b, char), -1)
        if l:
            col["l"] = l
        if r:
            col["r"] = r
        cols.append(col)
    for i, (x, *_) in enumerate(eq):
        if x != 1:
            continue
        if cols[i] is None:
            yield None
            continue
        rows = {"r": {n: -1}}
        for k, j in zip([*range(n), n+1], bound+[i], strict=True):
            for s, a in cols[j].items():
                rows.setdefault(s, {})[k] = a
        answer = project(list(rows.values()), n)
        if answer is None:
            yield None
        else:
            l, h = answer
            yield (l+d, None if h is None else h+d)


def checks():
    c = slopes([(1, 1), (2, 3, -1)])
    assert c({1: 1}) != c({}) and c({1: 2}) == c({})
    assert c({2: 1, 3: 1}) == c({1: 1})
    assert c({2: 1}) != c({1: 1})
    assert offset((1, 1), c) != {} and offset((1, 2, -2, -1), c) == {}
    # Two nonnegative variables summing to 3 with length = i + 2*j.
    rows = [{0: 1, 1: 1, 3: -3}, {2: 1, 0: -1, 1: -2}]
    assert project(rows, 2) == (3, 6)
    assert project(rows+[{2: 1, 3: -7}], 2) is None
    assert project([{0: 2, 1: -1, 2: 1}], 1) == (1, None)
    assert project([{0: -3, 1: 1}], 0) == (Q(1, 3), Q(1, 3))


def main():
    checks()
    shared()
    guard()
    for m in (2, 3, 5, 11):
        for d in (1, 2, 4, 7):
            finite(m, d)
            assert list(system(examples[-1])) == [(m*d, m*d)]
            stats["exact intervals"] += 1
    for j, example in enumerate(examples):
        if j < 2:
            result = list(system(example))
            assert result == [None]*(1 if j == 0 else 5)
            stats["excluded origins"] += len(result)
        if j != 1:
            ((lo, hi),) = system(example, flat=True)
            assert lo >= 1 and hi is None
            stats["unbounded translation systems"] += 1
    print(dict(stats))


if __name__ == "__main__":
    main()
