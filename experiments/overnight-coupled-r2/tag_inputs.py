"""Open and divergent tags in both stream examples, §58.
Small constant decoders only. No test of the proof enumeration.
"""
from itertools import product

import entry_test as header
import reserved_slot as front
from check import ap, counts, i, k, lam, omega, pair, parse, shift, spine, step
from fresh_gate import word
from shared_gate import enter


def pending_tags():
    loop = parse(omega)
    assert step(loop) == loop
    for variant in (header, front):
        variant.standard()
        for depth in (0, 1, 3, 6):
            c = word(depth)
            z = depth + 1
            v = depth + 2
            tags = (z, ap(z, c), ap(loop, i), ap(loop, k), ap(i, loop))
            for tag in tags:
                before = ap(i, variant.n, variant.n, tag, v, c, i)
                gate = enter(before, 5)
                assert gate[1] == i and lam(gate[0])
                body = step(gate)
                h, args = spine(body[0][0])
                assert h == 0 and args[0] == shift(c, 2)
                if variant is header:
                    assert args[1] == shift(v, 2)
                e = ap(shift(c, 3), 2)
                for field in args[-2:]:
                    _, entries = front.split(enter(field[0], 3))
                    if variant is front:
                        assert entries[3] == ap(0, shift(v, 3))
                        _, entries = front.split(entries[4][0])
                    nxt = ap(i, variant.n, variant.n, shift(tag, 3),
                             pair(header.a, shift(v, 3)), e, i)
                    assert entries[3] == ap(0, nxt)
                    _, ys = spine(nxt)
                    assert ys[2] == shift(tag, 3)
                    # In particular c is not replaced by c d in the tag.
                    if tag == ap(z, c):
                        assert ys[2] != ap(shift(z, 3), e)
                        counts["letter change controls"] += 1
                    counts["expanded tag slots"] += 1


def tables():
    # Abstract consequences only. 0 = S, 1 = P, 2,3 = normal tags.
    domain = range(4)
    addresses = list(product(domain, repeat=2))
    for j in (0, 1):
        # Consider tables with a contact in column j. The nonzero
        # entries of this input force that input as the answer.
        for rest in product(domain, repeat=4):
            table = {a: a[j] or rest[a[1-j]] for a in addresses}
            for a, b in table.items():
                if a[j] == 0 and b:
                    # Only the j-th input varies. At zero it cannot
                    # supply either a P or a tagged field. Some other
                    # row gives a result outside the indicated family.
                    other = list(a)
                    other[j] = 2 if b == 1 else 1
                    assert (table[tuple(other)] == 1) != (b == 1)
                    counts["rejected tables"] += 1
                    break
            else:
                assert all(a[j] == b for a, b in table.items())
                counts["projections"] += 1
    assert counts["projections"] == 2
    assert counts["rejected tables"] == 510


if __name__ == "__main__":
    pending_tags()
    tables()
    print(counts)
