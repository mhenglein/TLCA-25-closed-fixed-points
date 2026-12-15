"""Finite controls for the one-redex construction in §§14–15 and §§19–20.

The two rows use one fixed payload per index. No proof search or test
for beta inequivalence is performed. Run from this directory with -B.
"""
from itertools import accumulate, product

from check import (ap, counts, fields, fst, i, ident, k, k2, lam, normal,
                   head_path, omega, pair, parse, probes, snd, spine, step, sub, wh)


zero = "(λx p y q.x)"
ignore = f"(λv p k q.{ident})"


def successor(t, branch):
    return f"(λx p y q.y {t} {ident} {branch} {ident})"


def guard(t, x=ident, y=ident):
    return f"({t} {x} {y} {ignore} {ident})"


def label(q, x, branch, mode="base"):
    advance = successor("t", branch)
    prefix = guard("t")
    alternative = {"base": prefix, "discard": guard("t", y="v"),
                   "used": guard("t", x="v")}[mode]

    def generator(h):
        data = f"({h} {ident} {fst})"
        return (f"(λf g t y z.f f g t (a {data}) "
                f"((f f g {advance} y (g f g {advance})) z))")

    old = generator(prefix)
    new = generator(alternative)
    tail = (f"(λf g t.(f f g {advance} (a ({prefix} {ident} {fst})) "
            f"(g f g {advance})) (g f g t))")
    return (f"(λa.{q} {new} {old} {tail} {zero} (a {x}) "
            f"({q} {tail} {old} {tail} {zero}))")


def half(mode):
    p = "(q r r q)"
    return parse(f"λv r q h.h {label('q', p, fst, mode)} {label('q', p, snd)}")


def root(label_term):
    # One identity gate and one complete stage. Compare every child
    # after evaluating only the new printed argument.
    term = label_term[0]
    for _ in range(6):
        term = step(term)
    head, args = spine(term)
    assert len(args) == 5 and args[3][0] == 0
    args[3] = (0, wh(args[3][1]))
    return ap(head, *args), args[3][1]


def calls():
    f = parse(f"λx h.h {label(ident, 'x', fst)} {label(ident, 'x', snd)}")
    for name, point in probes(None, f):
        out = fields(point)
        assert any(fields(ap(f, term)) == out for term in head_path(point, 24)), name
        counts["standard and diagonal probes"] += 1
    d = step(ap(half("base"), i))
    assert normal(d)
    # Independent extraction of the protected last head and both fields.
    protected = step(ap(d, d))
    assert normal(protected) and lam(protected) and lam(protected[0])
    head, args = spine(protected[0][0])
    assert head == 0 and len(args) == 2
    assert fields(ap(i, d, d, i)) == fields(ap(f, ap(i, d, d, i)))
    assert step(ap(half("discard"), i)) == d
    seen = set()
    for z in (i, k, k2, parse(omega)):
        dz = step(ap(half("discard"), z))
        gz = step(ap(dz, dz))
        assert (gz == protected) == (z == i)
        assert gz not in seen
        seen.add(gz)
        term = ap(i, dz, dz, i)
        first, second = fields(term)
        l0, l1 = fields(ap(f, term))
        assert second == l1
        assert root(first) == root(l0)
        assert root(first)[1] == k
        counts["discarded arguments"] += 1
    # Putting K in the used position breaks this particular literal join.
    bad = step(ap(half("used"), k))
    term = ap(i, bad, bad, i)
    left, right = fields(term), fields(ap(f, term))
    assert left[1] == right[1]
    assert root(left[0])[1] == i and root(right[0])[1] == k
    counts["negative controls"] += 1


def mixed_fillings():
    """Independent closed halves with an erased position under local binders."""
    payload = "(q r r q)"
    first = label("q", payload, fst, "discard")
    second = label("q", payload, snd)
    assert first.count(" v ") == 1
    f = parse(f"λx h.h {label(ident, 'x', fst)} {label(ident, 'x', snd)}")

    def dependent(name):
        varied = first.replace(" v ", f" ({omega} {name}) ")
        return parse(f"λr q h.h {varied} {second}")

    copies = [dependent(n) for n in ("r", "q", "h", "a", "f", "g", "y", "z")]
    assert len(set(copies)) == 8
    for d, e in zip(copies, copies[1:] + copies[:1]):
        # Before the first print, h may still occur in the erased position.
        head, out = spine(wh(ap(i, d, e, i))[0])
        assert head == 0 and len(out) == 2
        # The surviving self-call uses the second half twice.
        expected = fields(ap(f, ap(i, e, e, i)))
        assert root(out[0]) == root(expected[0]) and out[1] == expected[1]
        counts["dependent fillings"] += 1

    # Put four different closed halves into one pending operator.
    gate = step(ap(copies[5], copies[2]))
    used = []

    def replace(t):
        if t == copies[2]:
            used.append(copies[len(used)])
            return used[-1]
        if isinstance(t, int):
            return t
        return tuple(replace(u) for u in t)

    varied = replace(gate)
    assert len(used) == 4
    out = fields(ap(varied, i))
    for j in range(2):
        call = ap(i, used[2*j], used[2*j + 1], i)
        standard = fields(ap(f, call))[j]
        assert root(out[j]) == root(standard)
        counts["independent fields"] += 1


def selector_cycle():
    """An all-paid six-edge example with literal labels, ignoring the prints."""
    left, right = (parse(f"λx.{label(ident, 'x', side)}")[0]
                   for side in (fst, snd))

    def l0(a, b):
        return sub(left, pair(a, b))

    def l1(a, b):
        return sub(right, pair(a, b))

    # V(z) = B B z, x = A A. One round on x, two on V(z).
    b = ((l1(0, ap(1, 1, 0)),),)
    bb = ap(b, b)
    opened = step(bb)

    def v(z):
        return ap(bb, z)

    a = (l0(ap(0, 0), v(ap(0, 0))),)
    x = ap(a, a)
    assert step(x) == l0(x, v(x))
    assert step(step(v(0))) == l1(0, v(0))

    # Site numbers refer to occurrences in a left-to-right traversal.
    # Test the old root before recursing and contract after its children.
    def advance(term, phase, select=()):
        events = []

        def develop(t):
            if t == x:
                if phase == "seed":
                    events.append(t)
                    if len(events) in select:
                        return step(t)
                return t
            if t == b or isinstance(t, int):
                return t
            if phase == "half" and t == bb:
                events.append(t)
                return step(t)
            if phase == "call" and not lam(t) and t[0] == opened:
                events.append(t)
                return step((opened, develop(t[1])))
            return tuple(develop(u) for u in t)

        result = develop(term)
        assert events and (not select or max(select) <= len(events))
        counts["paid rounds"] += 1
        return result

    # From x reach U_n with both copies of the child advanced alike.
    # Also make the actual W_n chain with only the first copy advanced.
    u = [x]
    w = [x]
    vx = v(x)
    for n in range(1, 4):
        u.append(l0(x, l1(u[-1], v(u[-1]))))
        w.append(l0(x, l1(w[-1], vx)))
        p = x
        for j in range(1, n + 1):
            p = advance(p, "seed", (j,))
        p = advance(advance(p, "half"), "call")
        assert p == u[n]
        # W_n reduces to U_n by induction under the two contexts.
        # First use W_{n-1} ->* U_{n-1}, then x ->* U_{n-1}.
        assert w[n] == l0(x, l1(w[n-1], v(x)))
        assert p == l0(x, l1(u[n-1], v(u[n-1])))
        counts["parallel joins"] += 1

    chain = [(x, vx)]
    for j in range(2, -1, -1):
        chain.extend(((x, l1(w[j], vx)), (w[j], vx)))
    assert chain[0] == chain[-1]
    assert l0(*chain[1]) == w[3] and 3 + 2 < len(chain) - 1
    for j in range(1, len(chain) - 1):
        assert chain[j][j % 2] == (l0, l1)[j % 2](*chain[j + 1])
    assert l0(*chain[2]) != w[3]  # skipping a switch fails
    counts["cycle edges"] += len(chain) - 1


def indices():
    terms = [zero, zero]
    for depth in range(5):
        for j, branch in enumerate((fst, snd)):
            s = terms[j]
            assert normal(parse(s))
            assert wh(parse(guard(s))) == i
            terms[j] = successor(s, branch)
            counts["Scott index checks"] += 1
        assert parse(terms[0]) != parse(terms[1]), depth


def rotations():
    for length in range(1, 7):
        for charges in product(range(4), repeat=length):
            if sum(charges) >= length:
                continue
            delta = tuple(n - 1 for n in charges)
            sums = list(accumulate(delta, initial=0))
            offset = max(j for j, s in enumerate(sums) if s == max(sums))
            chosen = delta[offset:] + delta[:offset]
            assert max(accumulate(chosen * 2)) < 0
            counts["cycle rotations"] += 1


if __name__ == "__main__":
    indices()
    calls()
    rotations()
    selector_cycle()
    mixed_fillings()
    print(dict(counts))
