"""Controls for the prescribed slot and two stored fields. Python 3.12."""
from functools import cache
import json

from trace import Machine, app, lam, I, K, OMEGA


@cache
def trees(n):
    if n == 1:
        return (("w", 0),)
    return tuple((app(l, r), max(a + 1, b))
                 for i in range(1, n)
                 for l, a in trees(i)
                 for r, b in trees(n - i))


def program(update, extra, tag):
    """Use F = identity. Neither a tag collision nor finite fixed count is assumed."""
    def gate(node):
        binder = lam("payload" + "".join(f" pad{i}" for i in range(extra)), node)
        return app("h", tag, app("w", binder, OMEGA, *([I] * extra)))

    decorated_f = gate(lam("user", gate("user")))
    half = lam("d h w", gate(app(decorated_f, app("d", "d", "h", update))))
    return app(half, half, K, I)


def pulse_test():
    rows = trees_seen = pulses = 0
    for m in range(2, 6):
        for tree, depth in trees(m):
            trees_seen += 1
            for h, extra in [(0, 0), (0, 3), (2, 0), (2, 2)]:
                args = [I] * h
                mate, run = (Machine(app(program(tree, extra, tag), *args), stop=6)
                             for tag in (K, lam("a b c", "a")))
                assert mate.reading() == run.reading()
                levels = run.sites("w")
                assert len(levels) == 6
                cost = 4
                for j, w in enumerate(levels):
                    # The first use of that activation's w runs the delay at
                    # the outer application F U. No user frame has been popped.
                    use = run.bindings[w].uses[0]
                    assert run.events[use][1] == h + extra + 2
                    start = use - 2
                    push, slot, _, frame = run.events[start]
                    assert push == "push" and slot == h + extra
                    last = frame.pop
                    assert run.bindings[last].name == "payload"
                    assert run.bindings[last].uses == []
                    assert run.opened(last, None, None) == OMEGA
                    assert last - start + 1 == cost + 2
                    assert max(e[1] for e in run.events[start:last+1]) - slot == 2 + j * depth
                    cost = 1 + m * cost
                    pulses += 1
                rows += 1
    return dict(tree_shapes=trees_seen, equal_tag_traces=rows, measured_pulses=pulses)


ZERO = lam("z f", "z")


def succ(t):
    return lam("z f", app("f", t))


def pair_loop(p, q, r, stage=0):
    """One fixed finite term for the entire increasing sequence of rectangles."""
    more = lam("y", app("u", app("u", "y")))
    new = app("d", "d", succ("n"), app("v", I), succ("n"), succ("n"), I)
    row = lam("hp", app("d", "d", "n", "v", "hp", "n", more))
    col = lam("sp", app("d", "d", "n", "v", "h", "sp", more))
    choose = app("s", app("h", new, row), col)
    # user is r, the last parameter. Its pop marks a round boundary.
    d = lam("d n v h s u p q user", app("u", app("v", I), choose, "p", "q", "user"))
    n, v = ZERO, I
    for _ in range(stage):
        n, v = succ(n), app(v, I)
    return app(d, d, n, v, n, n, I, p, q, r)


def round_test():
    indices = [(j, i) for j in range(4) for i in range(min(15, (j + 1)**2))]
    # Count one more boundary than completed rounds.
    a, b = (Machine(pair_loop(p, q, OMEGA), stop=1+len(indices))
            for p, q in [(I, K), (K, I)])
    assert a.reading() == b.reading()
    slots = {0: ("user", OMEGA, OMEGA), 1: ("q", K, I), 2: ("p", I, K)}
    for slot, (name, p, q) in slots.items():
        aa, bb = a.sites(name), b.sites(name)
        assert aa == bb and len(aa) == 1 + len(indices)
        for left, right in zip(aa, bb):
            assert a.events[left][1] == b.events[right][1] == slot+1
            assert a.opened(left, None, None) == p and b.opened(right, None, None) == q
            assert not a.bindings[left].uses and not b.bindings[right].uses
        assert not any(kind == "push" and height == slot and a.bindings[frame.pop].name != name
                       for kind, height, _, frame in a.events)
    cuts = a.sites("user")
    assert len(cuts) == 1 + len(indices)
    set_d = set(a.sites("d"))
    examples = []
    for t, (j, i) in enumerate(indices):
        begin, end = cuts[t], cuts[t+1]
        # Direct readouts of Scott control, delayed calls and peaks.
        delta = a.events[begin+1:end+1]
        assert [ev[0] for ev in delta[:3]] == ["push"] * 3
        assert [ev[1] for ev in delta[:3]] == [0, 1, 2]
        assert sum(k == "pop" and name == "y" for k, _, name, _ in delta) == 2**i - 1
        assert sum(k == "pop" and name == "f" for k, _, name, _ in delta) == (2 if i % (j+1) == j else 1)
        assert sum(k == "use" and key in set_d for k, _, key, _ in delta) == t + 1
        p, q = end - 2, end - 1
        assert a.bindings[p].name == "p" and a.bindings[q].name == "q"
        assert a.bindings[p].frame.push == begin + 3 and a.bindings[q].frame.push == begin + 2
        peak = max(ev[1] for ev in delta)
        assert j + 5 <= peak <= j + 10
        assert 2**i <= len(delta) <= 20 * 2**i + 30 * (t+1) + 60
        if i == min(15, (j + 1)**2) - 1:
            examples.append(dict(stage=j, last_i=i, peak=peak, p_length=end-begin-4,
                                 q_length=end-begin-2))
    # Separate controls start with the inlined stage data, omitting old
    # aliases. They can check large heights without traversing earlier stages.
    peaks = []
    for j in [6, 9, 16, 32, 50]:
        ready = Machine(pair_loop(I, K, OMEGA, stage=j), stop=3)
        height = max(e[1] for e in ready.events)
        assert j + 5 <= height <= j + 10
        peaks.append((j, height))
    return dict(rounds=len(indices), visits=len(a.events), reversed_visit_trace_equal=True,
                samples=examples, separate_inlined_peaks=peaks)


if __name__ == "__main__":
    assert __debug__
    print(json.dumps(dict(pulses=pulse_test(), loop=round_test()), indent=2, sort_keys=True))
