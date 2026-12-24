"""Compare syntax origins, stack supply and parallel prices on literal returns."""
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from directed_check import (I, O, F, ap, lam, raw, head_tail,
                            full, advance, rotation)


def instantiate(t, env, k=0):
    if t[0] == "v":
        if not isinstance(t[1], int) or t[1] < k:
            return t
        return env[t[1]-k][0]
    return (t[0], *(instantiate(u, env, k+(t[0] == "L")) for u in t[1:]))


def resolve(p, env, terms):
    return instantiate(terms[p], env)


def make_closure(p, env, terms):
    return (resolve(p, env, terms), p, env)


def unshared(t, n):
    # The token on an application is stored with a pushed frame and
    # returned to the result of the pop. A later use of the operand
    # gets the pop token by lookup. No union through the consumed lambda.
    terms = dict(raw(t))
    env, p, marks = (), (), frozenset()
    events, displays = [], []
    for j in range(n):
        stack = []
        for _ in range(5000):
            op = terms[p]
            if op[0] == "@":
                stack.append((make_closure(p+(1,), env, terms), marks))
                p += (0,)
                marks = frozenset()
            elif op[0] == "L":
                index = len(events)
                assert stack
                value, parent = stack.pop()
                events.append((j, len(stack)+1, p, value[0], marks,
                               max((events[i][5]+1 for i in marks), default=0)))
                env = ((value[0], value[1], value[2], index),)+env
                p += (0,)
                marks = parent | {index}
            elif isinstance(op[1], int):
                _, p, env, i = env[op[1]]
                marks = marks | {i}
            else:
                assert op == F and len(stack) == 1
                (value, p, env), _ = stack.pop()
                assert value == t
                displays.append((p, env))
                marks = frozenset()
                break
        else:
            raise AssertionError("visit cap")
    return events, displays


def origin(t, d, env):
    # Follow d^omega until a leaf of S. In the check we only accept
    # the proof's designated free occurrence, not an arbitrary matching
    # argument. Compare it to its actual binder and store.
    code = dict(raw(t))
    u, a = code[d], ()
    while u[0] != "v":
        r = d[len(a) % len(d)]
        u = u[1+r]
        a += (r,)
    assert d and len(a) < len(d) and a == d[:len(a)]
    h = sum(code[(d+a)[:i]][0] == "L" for i in range(len(d), len(d+a)))
    k = u[1]-h
    assert k >= 0
    p = [d[:i] for i in range(len(d)) if code[d[:i]][0] == "L"][-1-k]
    value, _, _, event = env[k]
    assert p[:len(a)] == a and code[a] == value
    return event, p, a


def edges(ev, i, finish):
    hit = {i}
    for j in range(i+1, finish+1):
        if hit & ev[j][4]:
            hit.add(j)
    return hit



def feedback(t, m):
    # Colour each initial node separately using its address.
    # A token is instead the integer slot of the corresponding pop.
    raw_map = dict(raw(t))
    at, env, marks, stack, reads = (), (), set(), [], []

    def output(p, rho, k, dst, add):
        u = raw_map[p]
        ink = add | {p}
        if u[0] == "v" and isinstance(u[1], int) and u[1] >= k:
            pos, prev, index = rho[u[1]-k]
            yield from output(pos, prev, 0, dst, ink | {index})
        else:
            assert raw_map[dst][0] == u[0]
            yield dst, ink
            if u[0] != "v":
                for i in range(len(u)-1):
                    yield from output(p+(i,), rho, k+(u[0] == "L"), dst+(i,), set())

    for _ in range(5000):
        u = raw_map[at]
        marks = marks | {at}
        if u[0] == "@":
            stack.append((at+(1,), env, marks))
            at += (0,)
            marks = set()
        elif u[0] == "L":
            index = len(reads)
            reads.append(marks)
            pos, prev, ink = stack.pop()
            env = ((pos, prev, index),)+env
            at += (0,)
            marks = ink | {index}
        elif isinstance(u[1], int):
            at, env, index = env[u[1]]
            marks = marks | {index}
        else:
            assert u == F and len(stack) == 1 and len(reads) == m
            pos, prev, _ = stack.pop()
            result = dict(output(pos, prev, 0, (), set()))
            assert result.keys() == raw_map.keys()
            break
    else:
        raise AssertionError("feedback cap")

    successors = {}
    listeners = {}
    for dst, colours in result.items():
        for c in colours:
            successors.setdefault(c, set()).add(dst)
    for j, colours in enumerate(reads):
        for c in colours:
            listeners.setdefault(c, set()).add(j)
    graph = {}
    for i in range(m):
        todo, used, delay = {i}, set(), 0
        while todo:
            assert delay <= len(raw_map)
            nexts = set()
            for v in todo:
                for j in listeners.get(v, ()):
                    graph.setdefault((i, j), delay)
                nexts.update(successors.get(v, ()))
            used |= todo
            todo = nexts-used
            delay += 1
    return graph


def verify_graph(t, m, trace, count):
    graph = feedback(t, m)
    incoming = [[] for _ in range(m)]
    for (i, j), d in graph.items():
        assert d > 0 or i < j
        incoming[j].append((i, d))
    seen = {}
    cost = peak = 0
    best = []
    for h, ev in enumerate(trace):
        l, j = divmod(h, m)
        for supplier in ev[4]:
            base, i = divmod(supplier, m)
            if not base:
                seen.setdefault((i, j), l)
        rank = max((best[(l-d)*m+i]+1 for i, d in incoming[j] if d <= l),
                   default=0)
        best.append(rank)
        peak = max(peak, ev[5]+1)
        cost = max(cost, rank+1)
        if j == m-1:
            assert cost == peak
            count["graph_prices"] += 1
    assert seen == {key: d for key, d in graph.items() if d*m < len(trace)}
    count["graph_edges"] += len(graph)
    count["graph_delay"] = max(count["graph_delay"], max(graph.values()))


def test(t, count, shrinking=False, waves=0, blocks=None):
    p, q = head_tail(t, 1)
    assert q == t
    m = len(p)
    layers = 2*m+2
    trace, steps = unshared(t, layers)
    assert len(trace) == layers*m
    verify_graph(t, m, trace, count)
    event, addr, a = origin(t, *steps[0])
    assert trace[event][2] == addr and trace[event][3] == dict(raw(t))[a]
    # A second computation by literal beta on the current redex.
    red = t
    for i, s in enumerate(p):
        r, path = next(iter(s)), ()
        assert r == (0,)*(trace[i][1]-1)
        while r:
            path += (r[0],)
            r = r[1:]
        assert dict(raw(red))[path+(1,)] == trace[i][3]
        red = advance(red, s)[0]
    assert red == ap(F, t)
    z = [e[1] for e in trace[:m]]
    reached = edges(trace, event, m+event)
    loop = m+event in reached
    if shrinking:
        assert z == list(range(m, 0, -1)), (z, blocks)
        assert all(i in trace[i+1][4] for i in range(m-1))
        early = [i for i in range(event+1) if event in trace[m+i][4]]
        assert early and loop
        k = min(early)
        if blocks:
            assert event == blocks[0] and k == blocks[1], (event, k, blocks)
        span = event-k+1
        for idx in range(4):
            assert trace[idx*m+event][5] >= event+idx*span
        actual = rate(trace, m)
        assert actual >= span
        count["shrinking"] += 1
        count["max_jump"] = max(count["max_jump"], span)
    count["returns"] += 1
    count["address_length"] = max(count["address_length"], len(a))
    count["max_events"] = max(count["max_events"], m)
    count["direct"] += int(loop)
    count["pops"] += len(trace)
    count["non_direct"] += int(not loop)
    if waves:
        x = t
        for j in range(waves):
            for k in range(4):
                expected = max(e[5]+1 for e in trace if e[0] <= k)
                v = x
                for _ in range(k+1):
                    if v[0] != "@" or v[1] != F:
                        break
                    v = v[2]
                else:
                    assert j >= expected
                    count["advanced"] += 1
                    continue
                assert j < expected
                count["pending"] += 1
            x = full(x)
    return event, loop, [sorted(e[4]) for e in trace[:2*m]]


def pick(k):
    return (I, O, F, ap(F, F), lam("x", ap("x", F, O)))[k % 5]


def head_prefix(before, width, i, keep):
    # Original operator is the first of a sequence of projections.
    # At i the rebuilt call receives a literal left spine prefix.
    assert 0 <= keep < i <= width
    xs = ["t"+str(j) for j in range(1, width+1)]
    op = lam(" ".join(xs), ap(F, ap(xs[i-1], *xs[keep:])))
    call = front(before, op)
    start = sum(k for k, _ in before)
    first = [pick(j+width) for j in range(keep)]
    prefix = ap(call, *first)
    rest = [pick(j+1) if j != i else prefix for j in range(keep+1, width+1)]
    return ap(prefix, *rest), (start+i-1, start+keep)


def front(blocks, suffix):
    if not blocks:
        return suffix
    tail, op = [], suffix
    for width, pos in reversed(blocks):
        vs = ["v"+str(j) for j in range(width)]
        us = [pick(j) for j in range(width)]
        us[pos] = op
        op = lam(" ".join(vs), vs[pos])
        tail = us+tail
    return ap(op, *tail)


def inner(before, width, i, skip):
    # Use a proper suffix of the closing lambda block. Every skipped
    # parameter is dead. The hole can be under several fresh binders.
    assert 0 <= skip < i <= width
    xs = ["t"+str(j) for j in range(1, width+1)]
    y = lam(" ".join(["w"+str(j) for j in range(skip)]), xs[i-1])
    forged = front(before, y)
    first = [pick(j+2) for j in range(skip)]
    body = ap(F, ap(forged, *first, *xs[skip:]))
    b = lam(" ".join(xs), body)
    supplied = lam(" ".join(xs[skip:]), body)
    rest = [pick(j+1) if j != i else supplied for j in range(skip+1, width+1)]
    start = sum(k for k, _ in before)
    return ap(front(before, b), *first, *rest), (start+i-1, start+skip)


def extra(n):
    # The chosen self-reproduction site alone need not give a chain.
    names = ["u"+str(i) for i in range(n)]
    end = lam("y", ap(F, ap("y", "x")))
    prefix = lam(" ".join(names), ap(end, ap("x", "x")))
    a = lam("z x", ap(prefix, *[I]*n))
    return ap(a, a, a)


def queue(n):
    # The slow ray from open-acceleration section 6.
    xs = ["x"+str(i) for i in range(n)]
    a = lam("t k", ap("k", ap("t", "t")))
    tail = lam("u", ap(F, ap("r", "r", *xs[1:], "u")))
    b = lam(" ".join(["r"]+xs), ap(xs[0], tail))
    return ap(b, b, *([ap(a, a)]*n))


def check():
    count = Counter()
    cases = [[], [(1, 0)], [(4, 0)], [(3, 2)], [(3, 1), (1, 0), (2, 0)]]
    for before in cases:
        for n in (1, 2, 3, 5, 9):
            for i in range(1, n+1):
                for k in range(i):
                    for make in (head_prefix, inner):
                        t, blocks = make(before, n, i, k)
                        wave = 7 if n <= 3 and len(before) <= 1 else 0
                        test(t, count, True, wave, blocks)
    for i in (1, 2, 3, 8, 13, 22):
        test(rotation(i, 1), count, True)
    for i in (2, 3, 4, 10):
        test(queue(i), count, False, 5)
    for i in range(6):
        event, loop, parents = test(extra(i), count, False, 6)
        assert event == i+2 and not loop
        assert 1 in parents[i+3] and i+3 in parents[i+4]
        if not i:
            witness = parents
    return {"cases": count, "extra_parents": witness, "rates": spectrum()}


def rate(trace, a):
    # Direct supplies from layer zero. No delay greater than a
    # can beat the score 1 known for the shrinking-stack case.
    assert len(trace) >= a*(a+1)
    scores = (Fraction(i+1-j % a, j//a)
              for j in range(a, a*(a+1)) for i in trace[j][4] if i < a)
    r = max(scores)
    assert 1 <= r <= a
    p, q = r.numerator, r.denominator
    for j, e in enumerate(trace):
        assert e[0] == j//a
        assert q*e[5] <= p*e[0]+q*(j % a)
        if j % a == a-1:
            price = e[5]+1
            assert q*price >= p*(e[0]+1)
            assert (q*price == p*(e[0]+1)) == (r == a)
    return r


def example(tau):
    names = ["v"+str(i) for i in range(1, len(tau))]
    a = lam(" ".join(names), ap(F, ap(*[names[k-1] for k in tau])))
    return ap(*[a]*len(tau))


def orbit(tau, a, count, desired=None):
    t = example(tau)
    n = 2*a+2
    trace, _ = unshared(t, n)
    assert len(trace) == n*a
    count["traces"] += 1
    count["layers"] += n
    count["pops"] += n*a
    r = rate(trace, a)
    y, seq = 0, [0]
    for _ in range(n-1):
        y = tau[y]
        seq.append(y)
    assert r == max(Fraction(seq[k], k) for k in range(1, n))
    first = [0]
    for l in range(n):
        if l:
            first.append(max(first[l-k]+seq[k] for k in range(1, l+1)))
        if desired:
            p, q = desired
            assert r == Fraction(p, q)
            assert first[l] == (l//q)*p+l % q
            count["price_checks"] += 1
        assert trace[l*a][4] == {(l-k)*a+seq[k]-1 for k in range(1, l+1)}
        for j in range(a):
            assert trace[l*a+j][5] == first[l]+j
            if j:
                assert trace[l*a+j][4] == {l*a+j-1}
    return r


def spectrum():
    count = Counter()
    widths = {}
    for a in (1, 2, 3, 4, 5, 7, 12, 17):
        wanted, found = set(), set()
        for p in range(1, a+1):
            for q in range(1, p+1):
                tau = [*range(1, q)]+[p]*(a-q+2)
                r = orbit(tau, a, count, (p, q))
                wanted.add(r)
                count["realizations"] += 1
        if a <= 4:
            for tau in product(range(1, a+1), repeat=a+1):
                found.add(orbit(tau, a, count))
                count["exhaustive"] += 1
            assert found == wanted
        widths[a] = len(wanted)
    return {"width_sizes": widths, "checks": count}


if __name__ == "__main__":
    print(json.dumps(check(), sort_keys=True, indent=2))
