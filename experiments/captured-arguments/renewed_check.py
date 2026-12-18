"""Finite projections of real head traces, elimination and sharp width tests."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json

from directed_check import I, O, F, DUP, ap, lam, raw, sites, advance, head_tail
from speed_check import feedback, example, queue, extra, unshared


def machine(t, n):
    # Raw address, immutable environment, and pending application marks.
    # A marked old redex can only delete an immediate push-pop pair.
    # The target is run separately without being told the retained indices.
    code = dict(raw(t))
    path, env, marks, out = (), (), set(), []
    for layer in range(n):
        stack = []
        for _ in range(20000):
            here = code[path]
            if here[0] == "@":
                stack.append((path, env, marks))
                path += (0,)
                marks = set()
            elif here[0] == "L":
                site, rho, parent = stack.pop()
                rank = max((out[i][3]+1 for i in marks), default=0)
                i = len(out)
                out.append((layer, len(stack)+1, marks, rank, site, path))
                env = ((site+(1,), rho, i),)+env
                path += (0,)
                marks = parent | {i}
            elif isinstance(here[1], int):
                path, env, i = env[here[1]]
                marks = marks | {i}
            else:
                assert here == F and len(stack) == 1
                a, env, _ = stack.pop()
                path, marks = a+(1,), set()
                break
        else:
            raise AssertionError("trace cap")
    return out, (path, env)


def one_step(t, old, n, count):
    u = advance(t, old)[0]
    src, _ = machine(t, n)
    dst, _ = machine(u, n)
    kept = {}
    for i, (level, arity, previous, rank, a, root) in enumerate(src):
        if a in old:
            assert a+(0,) == root and not previous and not rank
            continue
        j = len(kept)
        k, height, parents, score, _, _ = dst[j]
        assert k == level and height == arity
        assert score <= rank <= score+1
        assert {kept[x] for x in previous if x in kept} == parents
        kept[i] = j
    assert len(kept) == len(dst)
    count["parallel"] += 1
    count["survivors"] += len(dst)
    count["deleted"] += len(src)-len(dst)
    count["edges"] += sum(len(e[2]) for e in dst)
    return u, kept


def origin_map(t, state):
    # Ordinary syntax ancestry, not the union of supply tokens.
    # A substituted variable takes its value's origin.
    code = dict(raw(t))
    source = {}

    def read(p, env, k, dest):
        v = code[p]
        if v[0] == "v" and isinstance(v[1], int) and v[1] >= k:
            b, rho, _ = env[v[1]-k]
            read(b, rho, 0, dest)
            return
        assert code[dest][0] == v[0]
        source[dest] = p
        if v[0] != "v":
            for i in range(len(v)-1):
                read(p+(i,), env, k+(v[0] == "L"), dest+(i,))

    read(*state, 0, ())
    assert source.keys() == code.keys()
    return source


def steady(t, state):
    pos = sites(t)
    anc = origin_map(t, state)
    while True:
        # A residual is a copy of a still-pending old application.
        nxt = {p for p in pos if anc[p] in pos}
        if pos == nxt:
            return pos
        pos = nxt


def erase(t, old, a=()):
    if a in old:
        return F
    if t[0] == "v":
        return t
    return (t[0], *(erase(x, old, a+(i,)) for i, x in enumerate(t[1:])))


def prune(t, count):
    # The last optional erasure preserves the schedule, not the beta class.
    layers = 4
    start = len(machine(t, 1)[0])
    while True:
        src, state = machine(t, 1)
        assert head_tail(t, 1)[1] == t
        old = steady(t, state)
        for selection in [old, sites(t)]:
            u, kept = one_step(t, selection, layers, count)
            if selection == old:
                projected, left = u, len([i for i in kept if i < len(src)])
        before = len(src)
        assert head_tail(projected, 1)[1] == projected
        if left == before:
            if old:
                clean = erase(t, old)
                count["dead_positions"] += len(old)
                assert head_tail(clean, 1)[1] == clean
                a, _ = machine(t, layers)
                b, _ = machine(clean, layers)
                assert [e[:4] for e in a] == [e[:4] for e in b]
                assert not steady(clean, machine(clean, 1)[1])
            g = feedback(t, before)
            assert all(any(j == v for _, j in g) for v in range(before))
            count["removed_slots"] += start-left
            count["cores"] += 1
            return
        assert 0 < left < before
        count["passes"] += 1
        t = projected


def guarded(depth):
    # The setup at each level is recurrent. Its inert field contains Ω.
    # Each extra pending identity is already a redex in the copied code.
    body = ap(F, ap("x", "x"))
    for _ in range(depth):
        body = ap(I, body)
    left = lam("x", ap(lam("z", body), O))
    return ap(left, left)


def test_projection():
    c = Counter()
    base = example([1, 1])
    u = ap(DUP, I)
    # A new root at I I is the SECOND event of the original evaluation.
    d = ap(u, base)
    a, k = one_step(d, {(0,)}, 4, c)
    assert a == ap(ap(I, I), base) and k[1] == 0
    # Include alias handoffs, closed diverging code and duplicated subterms.
    terms = [guarded(j) for j in range(5)]
    terms.extend([ap(lam("x", ap("x", "x")), ap(I, lam("z", ap(F, ap("z", "z"))))),
                  ap(lam("x", ap(lam("y", "x"), O)), base), d,
                  ap(I, ap(F, ap(I, base))), queue(3), extra(3)])
    for t in terms:
        s = sorted(sites(t))
        for count in range(len(s)+1):
            for selected in combinations(s, count):
                one_step(t, set(selected), 7, c)
    idle = lam("x z", ap(F, ap("x", "x", O)))
    for t in ([ap(idle, idle, O)]+[guarded(i) for i in range(6)]+[queue(i) for i in range(2, 7)]
              +[extra(j) for j in range(5)]):
        prune(t, c)
    for width in range(1, 4):
        for tau in product(range(1, width+1), repeat=width+1):
            prune(example(tau), c)
    return c


def certificate(t, width, num, den, count):
    # The last slot of layer i supplies the first slot of layer i+den.
    # Here width=num. Check exact direct parents AND all indirect ones.
    m = 4*den+4
    trace, _ = unshared(t, m)
    assert len(trace) == width*m
    closure = []
    for j, e in enumerate(trace):
        prev = e[4]
        closure.append(set(prev).union(*(closure[i] for i in prev)))
    for layer in range(den, 2*den+1):
        stop = layer*width
        starts = [(layer-den+j+1)*width-1 for j in range(den)]
        ends = [(layer+j)*width for j in range(den)]
        for h, row in enumerate(starts):
            assert row < stop <= ends[h] and row in trace[ends[h]][4]
            assert all(row not in closure[v] for v in ends[:h])
            count["diagonal"] += 1
            count["forbidden"] += h
        # Count column supports on the full observed past, including empty.
        support = {tuple(sorted(i for i in e[4] if i < stop))
                   for e in trace[stop:]}
        support.discard(())
        assert len(support) == den
        count["cuts"] += 1
    # The label relation gives the exact price formula in this family.
    for i in range(m):
        price = trace[(i+1)*width-1][5]+1
        assert price == width+(i//den)*num+i % den
        count["prices"] += 1


def spectrum():
    count = Counter()
    for num in range(1, 11):
        for den in range(1, num+1):
            if Fraction(num, den).denominator == den:
                tau = [*range(1, den)]+[num]*(num-den+2)
                certificate(example(tau), num, num, den, count)
                count["fractions"] += 1
    return count


def queue_paths():
    # In the same literal computation the slow C C rays have m disjoint
    # phases even though the controller has a period-one path.
    out = []
    for m in (2, 3, 4, 7, 12):
        t = queue(m)
        steps = len(machine(t, 1)[0])
        ev, _ = unshared(t, 3*m+1)
        slot = m+1
        assert ev[slot][1] == 2
        for k in range(2*m):
            a, b = k*steps+slot, (k+m)*steps+slot
            assert a in ev[b][4] and k*steps in ev[(k+1)*steps][4]
            assert all(a not in ev[j*steps+slot][4] for j in range(k+1, k+m))
        out.append({"period": m, "steps": steps, "slot": slot})
    return out


if __name__ == "__main__":
    print(json.dumps({"projection": test_projection(), "sharp": spectrum(),
                      "queue": queue_paths()}, indent=2, sort_keys=True))
