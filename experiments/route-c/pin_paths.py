"""Order and endpoint controls for route-c-pin-paths.md. No beta oracle."""
from itertools import product

from absorption import closure, compose


def schedules():
    count = 0
    for n in range(13):
        for word in product((False, True), repeat=n):
            # Orient a forward link from the exceptional value to the constant.
            before = [i for i in range(n) if not word[i]]
            after = [i for i in range(n) if word[i]]
            k = max(len(before), len(after))
            slots = {}
            for leg in (before, after[::-1]):
                slots.update((index, j) for j, index in enumerate(leg, 1))
            # Independent stable sorting, read from the middle outwards.
            order = sorted(range(n), key=word.__getitem__)
            cut = word.count(False)
            assert sorted(slots) == list(range(n))
            for arm in (order[:cut][::-1], order[cut:]):
                assert [slots[i] for i in arm[::-1]] == list(range(1, len(arm)+1))
                assert len(arm) <= k
            count += 1
    print("checked schedules:", count)


def relation_tests():
    n = 3
    ids = {(i, i) for i in range(n)}
    all_pairs = set(product(range(n), repeat=2))
    extra = sorted(all_pairs - ids)
    rels = [ids | {e for e, take in zip(extra, bits) if take}
            for bits in product((0, 1), repeat=len(extra))]
    noncommuting = 0
    for first, last in product(rels, repeat=2):
        s = compose(first, last)
        noncommuting += s != compose(last, first)
        # Maximal equivalence whose steps absorb before this particular product.
        equal_rows = {(x, y) for x, y in all_pairs
                      if all(((x, z) in s) == ((y, z) in s) for z in range(n))}
        assert compose(closure(n, equal_rows), s) == s
        assert equal_rows <= s
        # A walk backwards uses the converses in the opposite order.
        rev = lambda r: {(y, x) for x, y in r}
        assert rev(s) == compose(rev(last), rev(first))
    assert noncommuting
    print("ordered products:", len(rels)**2, "order matters:", noncommuting)
    # Shared pin 2 has both outputs, with no common successor for them.
    r = ids | {(2, 0), (2, 1)}
    assert not any((0, x) in r and (1, x) in r for x in range(n))
    first, last = ids | {(0, 1)}, ids | {(1, 2)}
    assert (0, 2) in compose(first, last) - compose(last, first)


if __name__ == "__main__":
    schedules()
    relation_tests()
