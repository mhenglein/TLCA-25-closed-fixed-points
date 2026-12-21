"""Adversarial finite checks for the gate, not a lambda-calculus count."""
from itertools import product
from math import inf

from beta import cone, parse


def has_hit(table, horizon, last_only=False, top_only=False):
    # Worst allowed oracle: return all required hits inside
    # max(1,k)+5 < L. All inputs are assumed already certified fixed.
    threshold = min(n + d for n, d in table)
    rows = table[-1:] if last_only else table
    for _, depth in rows:
        queries = (horizon,) if top_only else range(horizon+1)
        if any(depth <= k and max(1, k)+5 < threshold for k in queries):
            return True
    return False


def tables():
    checked = 0
    values = (0, 1, 2, 4, 6, 9, 14, 17, inf)
    for count in range(1, 4):
        for depths in product(values, repeat=count):
            for extra in product((0, 6, 24), repeat=count):
                rows = [(10+i+p, d) for i, (p, d) in enumerate(zip(extra, depths))]
                for horizon in (0, 1, 4, 6, 10, 15, 20, 32):
                    if not has_hit(rows, horizon):
                        # Check each entry independently, including older ones.
                        assert all(d > horizon for _, d in rows)
                    checked += 1
    print(checked, "table/horizon checks")
    old, new = (10, 6), (11, 17)
    assert not has_hit([old], 4)
    assert not has_hit([old, new], 10, last_only=True)
    assert has_hit([old, new], 10)
    # A probe at k=20 is outside the completeness interval, even
    # for an oracle returning every required positive answer.
    assert 20+5 >= old[0]+old[1]
    assert not has_hit([old], 20, top_only=True)
    assert has_hit([old], 20)
    # Checking only a candidate table does not constrain a rejected row.
    # An unissued P can have a display, even under separation.
    assert has_hit([(10, 0)], 2)
    assert not has_hit([(11, inf)], 2)
    print("last only, top only and global rejection controls distinguished")


def firing():
    # Normal code obtained only after the external head program finishes.
    # A stall can still take steps. Before firing,
    # M I is an application even if M has already exposed a lambda.
    identity = parse("λx.x")
    omega = parse("(λx.x x) (λx.x x)")
    delayed = parse("(λu.λv.λw.w) (λx.x) (λx.x)")
    inert = parse("(λu.u) ((λx.x x) (λx.x x))")
    for start, success in ((delayed, True), (inert, False)):
        graph = cone((start, identity))
        assert graph.complete
        fired = [term for term in graph.parents
                 if () in graph.path(term)]
        assert bool(fired) == success
        if success:
            assert identity in fired
        else:
            assert (omega, identity) in graph.parents
    print("finite beta controls for witnessed firing and stalling passed")


if __name__ == "__main__":
    tables()
    firing()
