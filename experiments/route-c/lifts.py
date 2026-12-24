"""Finite falsification tests for the two conditional proofs. Python 3.12."""
from itertools import product

# Two fixed points and a 2-cycle. A slot's time-zero state determines its
# backwards history uniquely in this finite control.
F = (0, 1, 3, 2)
states = list(product(range(4), repeat=3))


def premises():
    # -2 means unused, -1 means an adjacent equation only, 0/1 pins a root.
    for pattern in product(range(-2, 2), repeat=3):
        allowed = {s for s in states if all(
            p == -2 or (p == -1 and F[x] == x) or p == x
            for p, x in zip(pattern, s))}
        yield pattern, allowed


def check_choices():
    patterns = list(premises())
    pairs = failed_shortcut = 0
    for (left, a), (right, b) in product(patterns, repeat=2):
        # There exists a single binary-valued function forced to 0 on a
        # and 1 on b precisely if those cylinders are disjoint.
        if a & b:
            continue
        pairs += 1
        assert any({i, j} == {0, 1} for i, j in zip(left, right))
        support = {i for i in range(3) if max(left[i], right[i]) > -2}
        for branch, goal in ((left, a), (right, b)):
            # All untouched states, even 2-cycles, may be chosen adversarially.
            for old in states:
                new = tuple(max(branch[i], 0) if i in support else x
                            for i, x in enumerate(old))
                assert new in goal
                short = tuple(p if p >= 0 else x for p, x in zip(branch, old))
                failed_shortcut += short not in goal
    assert failed_shortcut > 0
    print("paired conditions", pairs, "pin-only failures", failed_shortcut)


def check_delays():
    # Alternative finite commitments, including an adjacent-only slot.
    proofs = [({0: 0, 4: 0}, {0: 1, 4: 0}), ({6: 1}, {6: 0}),
              ({7: 0, 8: 1}, {7: 1, 8: 0})]
    count = 0
    for signals in product([None, *product(range(6), range(2))], repeat=3):
        stream = {}
        for stage in range(6):
            for e, signal in enumerate(signals):
                if signal is not None and stage == max(e, signal[0]):
                    for slot, value in proofs[e][signal[1]].items():
                        assert slot not in stream
                        stream[slot] = stage, value
        for e, signal in enumerate(signals):
            for slot in proofs[e][0]:
                if signal is None:
                    assert slot not in stream
                    continue
                time, root = stream[slot]
                assert root == proofs[e][signal[1]][slot]
                # Replay the bounded reads at each history time backwards.
                x = root
                for k in reversed(range(7)):
                    y = root if time <= k else F[x]
                    assert y == F[x] == root
                    x = y
        count += 1
    print("signal schedules", count)


def check_reservations():
    # First job waits on 0 and 4. Job 1 tries to reuse the helper 4.
    # Each job has an independent alternative in a later column.
    # Row i can only be touched by jobs 0 through i.
    from itertools import permutations
    jobs = (
        (((0, 0), (1, 4)), ((0, 1),)),
        (((1, 4), (1, 5)), ((1, 6),)),
        (((1, 5),), ((2, 0),)),
    )
    for order in permutations(range(len(jobs))):
        used = set()
        for j in order:
            chosen = next(group for group in jobs[j]
                          if all(i >= j and (i, col) not in used for i, col in group))
            used.update(chosen)
        assert (2, 0) in used
        for i in range(3):
            assert any((i, col) not in used for col in range(8))
    # Dropping the reservation for the helper admits opposite commands.
    first, second = jobs[0][0], jobs[1][0]
    assert first[0] != second[0] and set(first) & set(second)
    commands = [dict.fromkeys(first, 0), dict.fromkeys(second, 1)]
    assert any(commands[0][s] != commands[1][s] for s in set(first) & set(second))
    print("6 reservation orders, shared-slot conflict reproduced")


if __name__ == "__main__":
    check_choices()
    check_delays()
    check_reservations()
