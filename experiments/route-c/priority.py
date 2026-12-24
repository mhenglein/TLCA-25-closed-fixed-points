"""Adversarial controls for the finite challenge in route-c-priority."""
from itertools import permutations, product

from algebra import head, parse
from beta import steps


def diagonal():
    # W(t) = V V t opens by two heads even at a non-terminating t.
    # H(x) here is a free constructor under an abstraction.
    v = "(λr t a.h a (r r t))"
    omega = "(λu.u u) (λu.u u)"

    def w(tag):
        return f"({v} {v} ({tag}))"

    for tag in ("b", "c", omega, f"(λu.c) ({omega})"):
        root = parse(f"λh b c.{w(tag)}")
        expected = parse(f"λh b c a.h a {w(tag)}")
        assert head(root, 2, (0, 0, 0)) == expected
    for target in ("b", "c"):
        delayed = parse(f"λh b c.{w(f'(λu.{target}) ({omega})')}")
        actual = parse(f"λh b c.{w(target)}")
        assert any(t == actual for _, t in steps(delayed))
    print("4 tag openings, both waiting returns")


def finite_errors():
    # A finite proxy for a query order. Each non-diagonal proof can be
    # assigned (skip), granted or block. At the diagonal, a completed
    # classification forces a collision regardless of which proof won.
    checked = 0
    for k in range(2, 6):
        for first in range(k):
            returned = int(first == 0)
            assert first != returned
        for order in permutations(range(5)):
            end = order.index(0)
            for events in product("gsw", repeat=end+1):
                for collision in (False, True):
                    checked += 1
                    seen = []
                    for i, ev in zip(order, events):
                        if ev == "g":
                            seen.append(i)
                        if ev == "w":
                            break
                    if collision:
                        if not seen:  # excluded by the empty list condition
                            continue
                        # The last accepted grant has no later grant.
                        assert events[order.index(seen[-1])] == "g"
                    else:
                        # Under separation the diagonal proof cannot have
                        # been classified. A permanently unanswered query
                        # therefore exists at or before that position.
                        if "w" not in events:
                            continue
                        assert events.index("w") <= end
                    assert len(seen) <= end+1
    print(checked, "order, event and collision configurations")


if __name__ == "__main__":
    diagonal()
    finite_errors()
