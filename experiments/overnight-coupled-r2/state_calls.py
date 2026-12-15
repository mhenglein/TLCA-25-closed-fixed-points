"""Changing arguments carried by pending calls, §66. Run with python3 -B.

One contraction per edge, de Bruijn binders, no eta. The small fronts
below are finite checks of the local invariant, not an equality test.
"""
from check import ap, counts, head_path, i, ident, lam, normal, omega, parse, spine, step, sub


def probes_of(source):
    from check import probes
    f = parse(source)
    for name, m in probes(None, f):
        seen = []
        for t in head_path(m, 12):
            # Curry's first contraction changes the spelling of m.
            if any(t == (f, x) for x in seen):
                break
            seen.append(t)
        else:
            raise AssertionError(("no unfolding in finite test", name))
        counts["standard and diagonal probes"] += 1
    return f


def redexes(u, p=()):
    if isinstance(u, int):
        return
    if len(u) == 2 and lam(u[0]):
        yield p
    for j, a in enumerate(u):
        yield from redexes(a, p + (j,))


def move(u, p):
    if not p:
        return sub(u[0][0], u[1])
    v = tuple(move(a, p[1:]) if j == p[0] else a for j, a in enumerate(u))
    return v


def ground(x):
    # In all controls, the only possible external letter is 0.
    def walk(u, d):
        if isinstance(u, int):
            return u < d
        return all(walk(a, d + lam(u)) for a in u)
    return walk(x, 0)


def packets(w, t):
    guard = (i,)
    tag = (ap(0, t),)
    u = ap(tag, guard, w, w, tag)
    path = list(head_path(u, 5))
    assert len(path) == 6 and all(v[-1] == tag for v in path[:-1]) and lam(path[-1])
    return path


def words(t, k=0):
    # Only the closed zero Omega and a spine headed by the outer
    # letter are allowed between the state letter and a pending call.
    return spine(t)[0] == k or (isinstance(t, tuple) and len(t) == 2
                               and t[0] == om and words(t[1], k))


def read(t, stops, d=0):
    if isinstance(t, int):
        assert t != d
        return 0
    if len(t) == 2 and words(t[1], d) and t[0] in stops:
        # The outermost matching cell suffices. Only one path needs
        # to end at a letter. Other arguments may use it freely.
        return 1
    return sum(read(v, stops, d+lam(t)) for v in t)


om = parse(omega)
gate = "(t (λv i.i))"
call = f"({gate} r r t)"
protected = f"({gate} (λz.z z) (λz.z z))"


def trial(source, body):
    f = probes_of(source)
    w = parse("λr t c." + body)
    assert normal(w)
    blocks = [packets(w, v) for v in (i, parse("λx.x x"), om)]
    for a, b in ((0, 1), (1, 2), (0, 2)):
        # Pending prefixes force equality of the tags. The first
        # lambda gives an actual reduct of the whole closed function.
        assert set(blocks[a][:-1]).isdisjoint(blocks[b][:-1])
        counts["distinct pending sets"] += 1

    for seq in blocks:
        u = seq[0]
        target = step((f, u))
        # In two bodies remove ordinary application guards in the
        # second state, without reducing object redexes there.
        first = seq[-1]
        for _ in range(4):
            if first == target:
                break
            choices = [p for p in redexes(first) if p[:5] == (0, 0, 0, 1, 1)]
            if not choices:
                break
            first = move(first, choices[0])
        assert first == target
        counts["unfoldings"] += 1

        # Every prefix here has one state letter. The sixth step
        # duplicates it. Check both fields independently, including
        # the interior of a call under the two outer binders.
        for v in seq:
            assert read((v, 0), seq) == 1
        output = step((first, 0))
        assert not ground(output)
        assert read(output, seq) == 2
        counts["body reads"] += 1

        # Advance one chosen call beyond a pending binder. In every
        # visible body the two arguments are exactly its beta children.
        node = spine(output[0][0])[1][0]
        assert node == (u, (2, 1))
        changed = step((first, node[1]))
        assert read(changed, seq, 2) == 2
        counts["changed arguments"] += 1

    # An unreduced tag can be reduced in either of its initial copies
    # before the other one, including after introduction under a binder.
    t0 = (i, i)
    start = packets(w, t0)[0]
    variants = {start}
    for depth in range(5):
        for q in variants:
            assert q[1] in {(ap(0, t0),), (ap(0, i),)}
            counts["tagged pending stops"] += 1
        variants = {move(q, p) for q in variants for p in redexes(q)}
    # Compare for the direct controller with reductions inside the
    # operator of a pending application before the state is consumed.
    seen = set()
    front = {(start, 0)}
    for _ in range(9):
        nxt = set()
        for q in front:
            assert not ground(q)
            seen.add(q)
            nxt.update(move(q, p) for p in redexes(q))
        front = nxt - seen
    counts["non-ground reducts"] += len(seen)


def limits():
    for source in ("λg c.g c", "λg c.g "+ident, "λg c.g"):
        f = probes_of(source)
        m = step((f, i))
        assert ground(m)
    # A constant body has no call at all. A reset loses the state
    # letter, and exposing it once directly violates the syntax.
    for source, result in (("λg c.c", 0), ("λg c." + ident, i)):
        assert step((step((probes_of(source), i)), 0)) == result
    assert not words(i) and words((om, 0)) and words((0, i))
    assert not words(((i, 0),)) and not words((i, 0))
    assert not ground(0) and ground(i)
    # A second occurrence in an unrelated operand is harmless. A
    # letter outside *all* eligible calls is a real boundary.
    assert read((i, (0, 0)), [i]) == 1
    assert read((i, (0, (i, 0))), [i]) == 1
    try:
        read(((i, 0), 0), [i])
    except AssertionError:
        counts["rejected bare arguments"] += 1
    else:
        raise AssertionError("state outside all calls")
    counts["wire boundary checks"] += 9


if __name__ == "__main__":
    trial("λg c d s.s (g (c d)) (g (("+omega+") c))",
          f"λd s.s ({call} (c d)) ({call} ({protected} c))")
    trial("λg c d s.s (g (c d)) (g (c (g c)))",
          f"λd s.s ({call} (c d)) ({call} (c ({call} c)))")
    trial("λg c d s.s (g (c d)) (g (c c))",
          f"λd s.s ({call} (c d)) ({call} (c c))")
    trial("λg c d s.s (g (c d)) (g (c ((λb.b) c)))",
          f"λd s.s ({call} (c d)) ({call} (c ({gate} (λb.b) c)))")
    limits()
    print(dict(counts))
