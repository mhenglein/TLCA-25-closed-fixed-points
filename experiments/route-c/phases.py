"""Try to break phase tracking by erasure, duplication and early consumption."""
from beta import head, lam, parse, size, steps, subst
from clocks import check_round, dev
from collision import encode as guard
from probe import I, OMEGA
import reference


def machine(n, f, tag):
    q = I
    for _ in range(n+4):
        q = q,

    def program(arg):
        # λi.i (λz.i F^i arg) tag, arg in the scope of i and z.
        return ((0, (((1, guard(f, 1)), arg),)), tag),

    v = program((2, 2)),
    j = 0, q
    for _ in range(n):
        j = j, I
    j = (((j, v), 0), I),
    return (j, j), (program(2), I)


def locations(t, x, p=()):
    if t == x:
        yield p
    elif isinstance(t, tuple):
        for i, child in enumerate(t):
            yield from locations(child, x+lam(t), p+(i,))


def replace_at(t, p, u):
    if not p:
        return u
    i = p[0]
    return t[:i] + (replace_at(t[i], p[1:], u),) + t[i+1:]


def outside(body, phase, position, after):
    # Close the free variable for the independent named reducer. Compute all
    # external steps before filling. Add one internal step per occurrence.
    whole = subst(body, phase)
    expected = {p[1:]: subst(u[0], phase)
                for p, u in reference.steps((body,))}
    for path in locations(body, 0):
        assert path+position not in expected
        expected[path+position] = replace_at(whole, path, after)
    assert expected == dict(reference.steps(whole)) == dict(steps(whole))
    return len(expected)


def contains(t, piece):
    return t == piece or (isinstance(t, tuple) and
                          any(contains(u, piece) for u in t))


def test():
    contexts = [parse(src)[0] for src in (
        "λx.x (λz.z)", "λx y.(λz.z z) (x y)", "λx y.(λz.y) x",
        "λx.(λz.λw.z w x) x", "λx.(λu.u) (x x)")]
    count = edges = checks = comparisons = 0
    for f in (I, OMEGA, (I,), parse("λx.x x"), parse("λx y.y x")):
        for tag in (I, parse("λa b.a")):
            others = []
            for n in (0, 1, 3):
                k, e = machine(n, f, tag)
                slow, _ = machine(40, f, tag)
                assert [p for p, _ in steps(slow)] == [()]
                phase = k
                phases = []
                for _ in range(2*n+8):
                    assert not lam(phase) and contains(phase, k[0])
                    assert contains(phase, tag) and size(phase) < size(slow)
                    assert not contains(slow, phase)
                    for old in others:
                        assert not contains(old, phase) and not contains(phase, old)
                        comparisons += 1
                    phases.append(phase)
                    [(pos, after)] = list(reference.steps(phase))
                    assert after == dev(phase)
                    for body in contexts:
                        edges += outside(body, phase, pos, after)
                    phase = after
                    count += 1
                others.extend(phases)
                assert phase == subst(e, k)
                # Two developments and one ordinary root step, not three
                # developments. The third round might contract F x itself.
                u = check_round(check_round((e,)))
                assert dict(reference.steps(u))[(0,)] == ((f, 0),)
                for body in contexts:
                    u = subst(body, k)
                    for _ in range(2*n+8):
                        u, body = dev(u), dev(body)
                    assert u == subst(subst(body, e), k)
                    checks += 1
    print(count, "phases,", edges, "internal or external steps,",
          checks, "open context identities")
    print(comparisons, "pairs of phases from different clocks checked for overlap")
    # A variable below an erasing head redex is not a root observation.
    erase = parse("λu.(λz.λw.w) (u u)")
    assert head(erase, 0, 100) is None
    assert check_round(erase) == (I,)
    # A reducible tag breaks uniqueness. Constant F can erase ALL phases.
    assert len(list(steps(machine(0, I, OMEGA)[0]))) > 1
    for n in (0, 1, 3):
        t, _ = machine(n, (I,), I)
        for _ in range(2*n+12):
            t = dev(t)
        assert t == I
    print("reducible tags and loss of every mark for constant F checked")


if __name__ == "__main__":
    test()
