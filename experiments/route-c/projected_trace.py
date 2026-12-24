"""Finite challenges for the projected trace test, including whole records."""
from itertools import product

import beta
import reference
from check import terms
from feedback_rows import apply
from hidden_trace import read
from trace_width import I, K, OMEGA, head


def substitute(t, value, depth=0):
    # Simultaneously replace the unique free name (value can itself be open).
    if isinstance(t, int):
        assert t <= depth
        return beta.lift(value, depth) if t == depth else t
    return tuple(substitute(v, value, depth+beta.lam(t)) for v in t)


def records():
    rows = changed = older = 0
    for size in range(1, 8):
        for t in terms(size, 1):
            # A permanent older argument, a binder and repeats of the name.
            raw = apply(I, (I, t), 0)
            a, end = read(raw, 45)
            b, new_end = read(substitute(raw, (0, K)), 45)
            expected = [(i, j, tuple(substitute(u, (0, K)) for u in r))
                        for i, j, r in a]
            assert expected == b
            if isinstance(end, tuple):
                assert new_end == (0, end[1]+1)
            rows += len(a)
            changed += sum(u != v for u, v in zip(a, b))
            older += sum(u[2][2:] != v[2][2:] for u, v in zip(a, b))
    assert 0 < older <= changed
    print(rows, "records,", changed, "differ,", older, "with changed older operands")


def section(t, bits, fillers):
    for bit, other in reversed(list(zip(bits, fillers))):
        a, b = (other, t) if bit else (t, other)
        t = (apply(0, beta.lift(a, 1), beta.lift(b, 1)),)
    return t


def axes():
    # The same applied head on both axes at I is possible.
    for engine in beta.steps, reference.steps:
        assert head((0, (I, I)), engine) == (0, (I, I))
        assert head((I, (0, I)), engine) == (0, I)
        assert dict(engine(((0, (I, I)),)))[(0, 1)] == ((0, I),)
    # Either choice of projection, even below several mixed pair layers.
    total = 0
    for depth in range(1, 6):
        for bits in product(range(2), repeat=depth):
            fillers = [OMEGA if i % 2 else K for i in range(depth)]
            for base in (I, OMEGA):
                root = section(base, bits, fillers)
                open_section = section(0, bits, fillers)
                assert substitute(open_section, base) == root
                proj = [beta.parse("λa b.b") if bit else K for bit in bits]
                for engine in beta.steps, reference.steps:
                    assert head(apply(open_section, *proj), engine) == 0
                total += 1
    print(total, "sections with two reducers and a false applied-head generalization")


def stable():
    # Two fixed classes. Arrows retain both and transport by a permutation.
    # A nonempty mask labels which local answers have a collision.
    count = 0
    for nxt in product(range(3), repeat=3):
        for flip in product(range(2), repeat=3):
            for mask in product((1, 2, 3), repeat=3):
                def available(start):
                    state, seen, out = (start, 0), set(), set()
                    while state not in seen:
                        seen.add(state)
                        v, f = state
                        out.update(i ^ f for i in (0, 1) if mask[v] & (1 << i))
                        state = nxt[v], f ^ flip[v]
                    return out
                sets = [available(i) for i in range(3)]
                for v, s in enumerate(sets):
                    image = {i ^ flip[v] for i in sets[nxt[v]]}
                    assert image <= s
                    if len(s) == min(map(len, sets)):
                        assert s == image
                count += 1
    print(count, "finite transport tests on three stages")


if __name__ == "__main__":
    records()
    axes()
    stable()
