"""Checks of §§45–47. Finite logic and schedules, not lambda conversion."""
from itertools import product


def table_test():
    # Two candidate records. On each assignment the three coordinates
    # are the premises, requested output equalities and conclusions.
    # Input equalities are separate to test the reverse implication.
    good = drop_forward = drop_back = drop_realize = 0
    for state in product(range(2), repeat=8):
        p, w, x, i, q, z, y, j = state
        forward = (not (p and w) or x) and (not (q and z) or y)
        back = (not (p and x) or i) and (not (q and y) or j)
        # The chosen conflict has both records. Trigger each on its
        # own premise, even when that proof arrives last.
        realized = (not p or w) and (not q or z)
        valid = (not p or x) and (not q or y)
        harmless = (not p or i) and (not q or j)
        if forward and back and realized:
            assert valid and harmless
            good += 1
        if back and realized and not valid:
            drop_forward += 1
        if forward and realized and not harmless:
            drop_back += 1
        if forward and back and not valid:
            drop_realize += 1
    assert all((drop_forward, drop_back, drop_realize))
    return good, drop_forward, drop_back, drop_realize


def cut_test():
    # Two unguarded equation bits. A test list or a group of required
    # conditions is its set of satisfying valuations. The base laws
    # exclude no valuations here. For each inconsistent subset we select
    # the whole finite set of requirements. A selected batch must hold
    # at the actual valuation. Never assume all unselected batches hold.
    inspected = consistent = masked = 0
    for a, b, c, rules in product(range(16), repeat=4):
        lists = (a, b, c)
        conflicts = set()
        for mask in range(8):
            models = rules
            for j, s in enumerate(lists):
                if mask & (1 << j):
                    models &= s
            if not models:
                conflicts.add(mask)
        for actual in (1, 2, 4, 8):
            inspected += 1
            true_models = 15
            for s in lists:
                if s & actual:
                    true_models &= s
            if not conflicts or rules & actual:
                assert true_models & rules
                consistent += 1
            # A broken version lets the first false test end the
            # search with zero records. It can miss a real conflict.
            if a == 0 and rules and not true_models & rules:
                masked += 1
    assert 0 < masked < inspected and 0 < consistent < inspected
    return inspected, consistent, masked


def address_test():
    # A request is sent once, on the earliest conflict record, at
    # the earliest independent positive proof. Include both partner
    # spellings. None models a machine that does not halt.
    finite = range(5)
    seen = pairs = repeated = 0
    for eligible, conflict, proof in product((*finite, None), repeat=3):
        def checker(a, c, p, first):
            def found(t, k):
                return t is not None and t <= k and (not first or t == k)
            return found(eligible, a) and found(conflict, c) and found(proof, p)

        slots = list(product(finite, repeat=3))
        active = [i for i, s in enumerate(slots) if checker(*s, first=True)]
        assert len(active) == int(None not in (eligible, conflict, proof))
        if active:
            k = 2 * active[0]
            assert k ^ 1 == k+1 and (k+1) ^ 1 == k
            ends = [j for i in (k, k+1) for j in (i, i ^ 1)]
            assert sorted(ends) == [k, k, k+1, k+1]
            pairs += 1
        if sum(checker(*s, first=False) for s in slots) > 1:
            repeated += 1
        seen += 1
    assert 0 < repeated < pairs
    return seen, pairs, repeated


if __name__ == "__main__":
    print("records, omitting forward / back / link", *table_test())
    print("valuation tests, consistent, false-first masks", *cut_test())
    print("schedules, linked, repeated without first", *address_test())
