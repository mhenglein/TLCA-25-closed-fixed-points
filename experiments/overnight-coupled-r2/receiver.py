"""§69, bounded checks for keeping the receiver through a whole round.

Use a constant-print generator with a neutral protected program on
a variable index. Only the local simulation is tested here.
"""
from check import (counts, fields, fst, i, ident, lam, normal, parse,
                   shift, snd, spine, step, sub)
from single_gate import label
from state_calls import ground, probes_of, redexes


def one(t):
    # All parallel reducts for a small receiver only.
    if isinstance(t, int):
        return {t}
    if lam(t):
        return {(v,) for v in one(t[0])}
    left, right = map(one, t)
    answers = {(a, b) for a in left for b in right}
    if lam(t[0]):
        answers.update(sub(a[0], b) for a in left for b in right)
    return answers


def slot(t):
    for _ in range(5):
        if not lam(t):
            return None
        t = t[0]
    head, xs = spine(t)
    if head == 4 and len(xs) == 5 and xs[:3] == [4, 3, 2]:
        return xs[3]
    return None


def track(t):
    path = ()
    depth = 0
    take = []
    while not isinstance(t, int):
        if lam(t):
            assert take
            take.pop()
            depth += 1
        else:
            if slot(t[0]) is not None and slot(t[1]) is not None:
                assert len(take) == 4
                return path, depth, slot(t[1])
            take.append(t[1])
        t = t[0]
        path += (0,)
    raise AssertionError("lost generator pair")


def matches(receiver, d, protected):
    q = shift(receiver, d + 5)
    yield q, protected
    if lam(q):
        yield sub(q[0], protected)


def develop(t, paths, p=()):
    if not paths:
        return t
    out = tuple(develop(x, {q for q in paths if q[:len(p)+1] == p+(j,)}, p+(j,))
                for j, x in enumerate(t))
    if p not in paths:
        return out
    assert lam(t[0])
    return sub(out[0][0], out[1])


def test_stage(start, q, schedule):
    _, _, first = track(start)
    assert first[0] == 5
    e = first[1]
    assert normal(e) and spine(e)[0] == 2  # bound index
    t = sub(start, q)
    states = {q}
    for r in range(6):
        head, _, _ = track(t)
        paths = set()
        for p in redexes(t):
            if p == head:
                if schedule != 1 or r % 2 == 0:
                    paths.add(p)
            elif head[:len(p)] == p:
                if r % 2 == 1 or schedule == 0:
                    paths.add(p)
            elif p[:len(head)] == head:
                if schedule != 2 or p[len(head)] == r % 2:
                    paths.add(p)
        if head in paths and any(p[:len(head)+1] == head+(1,) for p in paths):
            counts["simultaneous handoffs"] += 1
        t = develop(t, paths)
        _, d, target = track(t)
        states = {u for z in states for u in one(z) if target in matches(u, d, e)}
        assert states
        assert all(ground(z) for z in states) or not ground(t)
        counts["rounds checked"] += 1


if __name__ == "__main__":
    f = probes_of(f"λx h.h {label(ident, 'x', fst)} {label(ident, 'x', snd)}")
    for field in fields((f, i)):
        stage = step(field[0])
        for body in ("z", "λw.z", "λw.w z", "λw.w (λa.z a)", "(λu.u) (λv.v z)",
                     "λu.u ((λp.p) z)", "(λu.λv.v) z", "λu.(λa.u) z"):
            q = parse("λz." + body)[0]
            for mode in range(3):
                test_stage(stage, q, mode)

    # A non-neutral payload makes strictness false. With a binder
    # instead of the index head, this receiver can lose the name.
    x = parse("λz a.a z")[0]
    assert not ground(x)
    assert ground(step(step((x, (i,)))))
    counts["binder counterexample"] += 1
    print(dict(counts))
