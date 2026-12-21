"""Falsification tests for the two-response condition on recursive systems."""
from itertools import product, permutations

from beta import parse
from inert import apply, contract
from interleaving import A, B, I, O, normal


def call(ops, rows, tag, reader, update=I):
    # λc r h.h (T₁ (r (N c) r P₁)) ... (Tₘ (r (N c) r Pₘ))
    assert len(ops) == len(rows)
    loop = apply(1, (update, 2), 1)
    body = apply(0, *((op, (loop, row)) for op, row in zip(ops, rows)))
    half = (((body,),),)
    return apply(half, tag, half, reader)


def unfold(t):
    for path in ((0, 0), (0,), ()):
        t = contract(t, path)
    return t


def check_calls():
    # Use different row widths, repeated labels and distinct projection rows.
    total = 0
    for n in (1, 2, 3):
        slots = [parse("λ" + " ".join("x" + str(k) for k in range(n))
                       + ".x" + str(i)) for i in range(n)]
        ops = [(O, slot) for slot in slots]
        for rows, tag, h in product(product(slots, repeat=n), (A, B, O), slots):
            expected = apply(h, *((op, call(ops, rows, (I, tag), row))
                                   for op, row in zip(ops, rows)))
            assert unfold(call(ops, rows, tag, h)) == expected
            total += 1
    # The second cable has the same response in both experiments.
    # It can have a constant operand that discards the full recursive tag.
    rows = (A, parse("λx y.λz.z"))
    ops = ((O, A), (O, B))
    for tag in (A, B):
        t = unfold(call(ops, rows, tag, B))
        t = contract(contract(t, (0,)), ())
        t = contract(contract(t, (1, 0, 0)), (1, 0))
        t = contract(t, (1,))
        t = contract(contract(t, (1, 0)), (1,))
        assert t == (ops[1], I)
    print(total, "unfoldings, unchanged output can erase a tag")


def pack(xs):
    return (apply(0, *xs),)


def check_compression():
    # Exactly one failed pin is needed per nonempty set of ordered
    # unequal pairs, irrespective of how many labels repeat each pair.
    count = 0
    for n in range(1, 5):
        for assignments in product(tuple(product((A, B), repeat=2)), repeat=n):
            active = list(dict.fromkeys(p for p in assignments if p[0] != p[1]))
            if not active:
                continue
            for b in (0, 1):
                reduced = pack([p[b] for p in active])
                def project(p):
                    if p[0] == p[1]:
                        return p[0]
                    s = (I,) if len(active) == 1 else (A, B)
                    return (reduced, s[active.index(p)])
                assert normal(pack(map(project, assignments))) == pack(p[b] for p in assignments)
                count += 1
    print(count, "compressed tuple projections")


def check_orders():
    # Bad comparisons at colour c would require earlier colours from
    # support s. Test every system of support requirements on three colours.
    n = 3
    pairs = [(c, s) for c in range(n) for s in range(1 << n) if s & (1 << c)]
    good = 0
    for mask in range(1 << len(pairs)):
        edges = [p for i, p in enumerate(pairs) if mask & (1 << i)]
        def protected(order):
            return all(next(j for j in order if s & (1 << j)) != c for c, s in edges)
        exists = any(protected(order) for order in permutations(range(n)))
        left = (1 << n) - 1
        chosen = []
        while left:
            bad = {c for c, s in edges if s & left == s}
            rest = [j for j in range(n) if left & (1 << j) and j not in bad]
            if not rest:
                break
            chosen.append(rest[0])
            left ^= 1 << rest[0]
        assert exists == (not left)
        if exists:
            good += 1
            assert protected(chosen)
        else:
            assert all(any(c == j and s & left == s for c, s in edges)
                       for j in range(n) if left & (1 << j))
    print(1 << len(pairs), "support patterns,", good, "admit a priority order")


if __name__ == "__main__":
    check_calls()
    check_compression()
    check_orders()
