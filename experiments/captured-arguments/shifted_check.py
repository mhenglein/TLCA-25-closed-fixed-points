"""Bounded comparisons on nested rows. Use literal de Bruijn beta steps."""
from collections import Counter, defaultdict
from functools import cache
from itertools import product
import json

from directed_check import I, DUP, advance, ap, bind, lam, names, raw, sites, step, vr
from forwarded_check import coded


# Sorted grammar. a,u are the two bases of the stream sort.
F = lam("z f", ap("f", "z"))
K = lam("q r", "r")
J = lam("r x", ap("r", "x"))
STOP = lam("r", I)
HALVES = {t: coded(F, a) for t, a in zip("au", [I, DUP])}
CALLS = {t: ap(d, d, K) for t, d in HALVES.items()}
CENTRE = (1, 0, 0, 0, 0, 0)
CP, CQ, PAYLOAD = (0, 0), (0, 1, 0), (0, 0, 0, 0)
PATHS = {"h": [(0,), CENTRE, (1, 1, 0)], "b": [PAYLOAD],
         "c": [CP, CQ], "p": [(0,)], "s": [(0,)], "z": [(0,)]}


def numeral(n, t):
    z = t
    for _ in range(n):
        z = ("z", z)
    return ("s", z)


@cache
def base(t):
    if isinstance(t, str):
        return t
    if t[0] == "z":
        return base(t[1])
    return "j" if t[0] in "bc" else "i"


@cache
def ht(t):
    return 0 if isinstance(t, str) else 1+max(map(ht, t[1:]))


@cache
def clip(t, d):
    if d >= ht(t):
        return t
    if not d:
        return base(t)
    return (t[0], *(clip(c, d-1) for c in t[1:]))


@cache
def make(m, n, t):
    if not m:
        return numeral(n, t)
    a, u = (make(m-1, n, j) for j in "au")
    l = r = "j"
    for d in range(ht(a)+1):
        l = ("c", l, ("b", clip(a, d)))
        r = ("c", ("b", clip(u, d)), r)
    row = ("p", ("h", l, make(m-1, n, t), r))
    assert ht(row) == n+1+4*m
    return row


def b_term(a):
    return bind(bind(ap(a, vr(1), vr(0))))


@cache
def term(t):
    if isinstance(t, str):
        return (CALLS | {"i": I, "j": J})[t]
    op, *args = t
    w = [term(c) for c in args]
    if op == "h":
        l, a, r = w
        return ap(l, ap(b_term(a), ap(r, I)))
    if op == "c":
        return bind(ap(w[0], ap(w[1], vr(0))))
    if op == "b":
        return b_term(w[0])
    return ap(w[0], STOP if op == "s" else I)


def value(t, p):
    for i in p:
        t = t[1+i]
    return t


def set_at(t, p, u):
    if not p:
        return u
    return (t[0], *(set_at(x, p[1:], u) if j == p[0] else x
                    for j, x in enumerate(t[1:])))


def center(m, q):
    # q=0 means innermost row. Position relative to the program applied to y.
    return (0,) + ((0,)+CENTRE)*(m-q-1) + (0,)


def leafpos(m, n, digits):
    # From the outermost row down to the chosen call, recording lost advances.
    p, t = (0,), make(m, n, "a")
    for r in digits:
        p += (0,)
        t = t[1]
        assert t[0] == "h"
        if r:
            p += (0,) + CP*(r-1) + CQ + PAYLOAD
            t = t[1]
            for _ in range(r-1):
                t = t[1]
            t = t[2][1]
        else:
            p += CENTRE
            t = t[2]
    assert t[0] == "s"
    count = ht(t)-1
    return p+(0,)*(count+1), count


def pieces(m, n, q, t):
    # All bottom pieces of the growing ramp and the separate empty end.
    root = center(m, q)
    row = make(q+1, n, t)[1]
    prefix = root + ((0,) if t == "a" else (1, 1, 0))
    rest, cell = (CP, CQ) if t == "a" else (CQ, CP)
    p, wing = prefix, row[1] if t == "a" else row[3]
    selected = defaultdict(list)

    def mark(tree, depth, path):
        if isinstance(tree, str):
            return
        if depth == 1:
            assert ht(tree) == 1
            selected[tree].append(path)
            return
        for a, sub in zip(PATHS[tree[0]], tree[1:]):
            mark(sub, depth-1, path+a)

    for d in range(ht(row[2]), 0, -1):
        child = wing[2] if t == "a" else wing[1]
        mark(child[1], d, p+cell+PAYLOAD)
        p += rest
        wing = wing[1] if t == "a" else wing[2]
    assert wing in [("c", "j", ("b", "i")), ("c", ("b", "i"), "j")]
    selected[wing].append(p)
    rotate = root + ((1, 1) if t == "a" else ())
    return selected, rotate


@cache
def path_to_base(tree):
    a, b = term(tree), term(base(tree))
    path = []
    while a != b:
        assert len(path) < 100 and sites(a)
        x = min(sites(a))
        a = advance(a, {x})[0]
        path.append(x)
    return tuple(path)


def program(m, n, t):
    return ap(term(make(m, n, t)), "end")


def dual(m, n, q, t):
    expr = program(m, n, t)
    params, args, plans = [], [], []
    for side in "au":
        for key, addrs in pieces(m, n, q, side)[0].items():
            tag = "sel" + str(len(args))
            params.append(tag)
            args.append(term(key))
            plans.append(path_to_base(key) if t == side else ())
            for p in addrs:
                assert value(expr, p) == term(key)
                expr = set_at(expr, p, vr(tag))
    fact = ap(lam(" ".join(params), expr), *args)
    raw_steps = [(0,)*j for j in reversed(range(len(args)))]
    paths = [(0,)*(len(args)-j-1)+(1,)+p for j, a in enumerate(plans) for p in a]
    return fact, raw_steps, paths + raw_steps + [pieces(m, n, q, t)[1]]


class Run:
    # All steps of an unshared closure machine. Frames are named by push.
    def __init__(self, a):
        self.addr, self.frame, self.owner = [], {}, {}
        self.pop, self.uses, self.edges, self.rank = {}, defaultdict(list), {}, {}
        self.d, self.heights, self.live = [], [], []
        env, pending, here, pos = (), [], a, ()
        marks = set()
        while True:
            v = len(self.addr)
            assert v < 2000000
            self.addr.append(pos)
            self.heights.append(len(pending))
            self.live.append(tuple(x[0] for x in pending))
            if here[0] == "@":
                pending.append((v, here[2], pos+(1,), env, marks))
                marks = set()
                here, pos = here[1], pos+(0,)
            elif here[0] == "L":
                if here in HALVES.values():
                    self.d.append(v)
                push, arg, at, earlier, up = pending.pop()
                self.frame[v] = push
                self.pop[push] = v
                self.edges[v] = marks
                self.rank[v] = max((self.rank[w]+1 for w, _ in marks), default=0)
                env = ((v, arg, at, earlier),) + env
                marks = up | {(v, "result")}
                here, pos = here[1], pos+(0,)
            elif isinstance(here[1], int):
                b, here, pos, env = env[here[1]]
                self.owner[v] = b
                self.uses[b].append(v)
                marks = marks | {(b, "insert")}
            else:
                assert here[1] in {"end", "target"}
                if here[1] == "end":
                    assert not pending
                break


def verify_view(a, steps, src):
    # The beta steps are carried out independently. Their inverse address
    # words predict every deleted source event in the realized target run.
    w = names(a)
    for p in steps:
        a, w, _ = step(a, w, {p})
    out = Run(a)
    mapping, start, longest = {}, 0, 0
    for v, p in enumerate(out.addr):
        path = w[p]
        assert tuple(src.addr[start:start+len(path)]) == path
        start += len(path)
        mapping[v] = start - 1
        longest = max(longest, len(path)-1)
    assert start == len(src.addr)
    im = set(mapping.values())
    for v, old in mapping.items():
        assert src.heights[old] == out.heights[v]
        assert src.live[old] == tuple(mapping[i] for i in out.live[v])
        if v in out.frame:
            assert src.frame[old] == mapping[out.frame[v]]
            assert src.uses[old] == [mapping[i] for i in out.uses[v]]
            keep = {(i, e) for i, e in src.edges[old] if i in im}
            assert keep == {(mapping[i], e) for i, e in out.edges[v]}
            assert out.rank[v] <= src.rank[old] <= out.rank[v] + len(steps)
    samples = set(out.d) | set(range(0, len(out.addr), max(1, len(out.addr)//60)))
    for v in samples:
        if v in out.owner:
            continue
        source_frames = backtrack(src, mapping[v])
        target_frames = backtrack(out, v)
        assert {i for i in source_frames if i in im} == {mapping[i] for i in target_frames}
    return a, mapping, longest


def verify_direct(m, n, q, t, a, common, projected):
    # Reduce the *raw* copies too. Only disjoint sites share a round here.
    selected, rotate = pieces(m, n, q, t)
    paths = [[p+x for x in path_to_base(key)] for key, addrs in selected.items()
             for p in addrs]
    rounds = [{v[j] for v in paths if j < len(v)} for j in range(max(map(len, paths)))]
    rounds.append({rotate})
    before, words = Run(a), names(a)
    for redexes in rounds:
        a, words, _ = step(a, words, redexes)
    assert a == common
    offset = 0
    for kept, at in zip(projected, Run(common).addr, strict=True):
        path = words[at]
        assert tuple(before.addr[offset:kept+1]) == path
        offset = kept+1
    assert offset == len(before.addr)
    return sum(map(len, rounds))


def armtable(m, n, q):
    answers, shifts, stats, codes = [], [], Counter(), []
    for t in "au":
        a, plain, steps = dual(m, n, q, t)
        src = Run(a)
        raw_expr, plain_map, _ = verify_view(a, plain, src)
        assert raw_expr == program(m, n, t)
        answers.append(raw_expr)
        common, target_map, skip = verify_view(a, steps, src)
        codes.append(common)
        back = {vv: v for v, vv in plain_map.items()}
        assert set(target_map.values()) <= back.keys()
        shifts.append([back[v] for v in target_map.values()])
        raw_cost = verify_direct(m, n, q, t, raw_expr, common, shifts[-1])
        stats["max_raw_steps"] = max(stats["max_raw_steps"], raw_cost)
        stats["augmented_visits"] += len(src.addr)
        stats["common_visits"] += len(target_map)
        stats["largest_deletion"] = max(stats["largest_deletion"], skip)
        stats["max_steps"] = max(stats["max_steps"], len(steps))
        stats["max_parameters"] = max(stats["max_parameters"], len(plain))
    assert codes[0] == codes[1]
    x, y = (Run(z) for z in answers)
    assert x.addr == y.addr and x.live == y.live and x.owner == y.owner
    move = dict(zip(*shifts, strict=True))
    assert list(move) == sorted(move) and list(move.values()) == sorted(set(move.values()))
    for a, b in move.items():
        assert x.heights[a] == y.heights[b]
        assert tuple(move[f] for f in x.live[a]) == y.live[b]
        if a in x.frame:
            assert move[x.frame[a]] == y.frame[b]
            assert [move[u] for u in x.uses[a]] == y.uses[b]
            for d in x.edges[a]:
                if d[0] in move:
                    assert (move[d[0]], d[1]) in y.edges[b]
    return x, move, stats


def backtrack(run, v):
    # Mark the chosen operator at v. When following it backwards through a
    # variable, remember which future pop must put it back in an operand.
    pending, hidden, found = [], None, {}
    for j in reversed(range(v)):
        if hidden is not None:
            if hidden == j:
                hidden = None
            continue
        if j in run.owner:
            pending.append(run.owner[j])
        if j in run.frame and pending and pending[-1] == j:
            pending.pop()
            hidden = run.frame[j]
            found[hidden] = j
    assert hidden is None and not pending
    intervals = sorted(found.items())
    assert all(x < y < v for x, y in intervals)
    assert all(y < u for (_, y), (u, _) in zip(intervals, intervals[1:]))
    return found


@cache
def support(a):
    # Free offsets of this subterm plus a special mark for the free target.
    if a[0] == "v":
        return frozenset({a[1]}) if a[1] != "end" else frozenset()
    if a[0] == "L":
        return frozenset((i-1 if isinstance(i, int) else i) for i in support(a[1]) if i != 0)
    return support(a[1]) | support(a[2])


def forward(expr, run):
    # Independent check by testing free support of every pushed closure.
    # These carriers are linear. They never go to ignored payloads or d.
    pos, rho, held, active, seen = (), (), [], None, {}
    a = expr
    for j, expect in enumerate(run.addr):
        assert pos == expect
        if a[0] == "@":
            marked = any(i == "target" or rho[i][3] for i in support(a[2]))
            if marked:
                assert active is None
                active = j
            held.append((a[2], pos+(1,), rho, marked))
            a, pos = a[1], pos+(0,)
        elif a[0] == "L":
            value_at_push = held.pop()
            if value_at_push[3]:
                assert active == run.frame[j]
                seen[active], active = j, None
            rho = (value_at_push,)+rho
            a, pos = a[1], pos+(0,)
        elif isinstance(a[1], int):
            a, pos, rho, _ = rho[a[1]]
        else:
            assert a == vr("target") and active is None
    return seen


def carrier_test(m, n, i):
    x = program(m, n, "a")
    p, depth = leafpos(m, n, [0]*m)
    assert depth == n and value(x, p) == CALLS["a"]
    y = vr("target")
    for _ in range(i):
        y = ap(F, y)
    x = set_at(x, p, y)
    src = Run(x)
    v = len(src.addr)-1
    marked = forward(x, src)
    assert marked == backtrack(src, v)
    expected = 2*i + sum(1 + 3*(n+2+4*j) for j in range(m))
    assert len(marked) == expected
    assert src.heights[v] == 2*m+n+2-i
    # Follow the actual i-th half on the central leaf of the full program.
    raw_run = Run(program(m, n, "a"))
    chosen = d_call(raw_run, p, i)
    real = backtrack(raw_run, chosen)
    assert raw_run.heights[chosen] == src.heights[v]+2
    assert len(real) == expected + 5*i
    entering = raw_run.addr.index(p)
    assert src.addr[entering] == p
    assert {f: b for f, b in real.items() if f < entering} == {
        f: b for f, b in marked.items() if f < entering}
    return dict(rows=m, identities=n, level=i, carriers=len(marked),
                guarded_carriers=len(real),
                height=src.heights[v], visits=v)


def d_call(run, leaf, i):
    ds = [v for v in run.d if run.addr[v][:len(leaf)] == leaf]
    assert all((x, "insert") in run.edges[y] for x, y in zip(ds, ds[1:]))
    assert all(run.rank[x] == r for r, x in enumerate(ds))
    return ds[i]


def future(run):
    graph = {k: set() for k in run.frame}
    for t, incoming in run.edges.items():
        for s, kind in incoming:
            graph[s].add((kind, t))

    def cone(start):
        todo, reached = [start], {start}
        while todo:
            for _, t in graph[todo.pop()]:
                if t not in reached:
                    reached.add(t)
                    todo.append(t)
        assert run.pop[0] in reached
        return reached

    return graph, cone


def comparisons(m, n):
    maps, total, peak = [], Counter(), Counter()
    for q in range(m):
        src, rel, count = armtable(m, n, q)
        maps.append(rel)
        for k, v in count.items():
            if k.endswith("visits"):
                total[k] += v
            else:
                peak[k] = max(peak[k], v)
    graph, cone = future(src)
    seen = set()
    for i in range(n+1):
        start = d_call(src, leafpos(m, n, [0]*m)[0], i)
        reference = cone(start)
        for steps in product(range(i+2), repeat=m):
            if sum(steps) > i+m or sum(max(0, u-1) for u in steps) > i:
                continue
            event = start
            for q, k in enumerate(steps):
                for _ in range(k):
                    move = maps[q]
                    for s in cone(event):
                        assert {(kind, move[t]) for kind, t in graph[s]} == graph[move[s]]
                    event = move[event]
            addr, depth = leafpos(m, n, steps[::-1])
            # Left shifts enter full copies first, then clipped copies.
            assert depth >= n-i
            assert event == d_call(src, addr, i-(n-depth))
            assert src.heights[event] == src.heights[start]
            assert len(cone(event)) == len(reference)
            assert event not in seen
            seen.add(event)
            total["tested_positions"] += 1
    return dict(rows=m, identities=n, **total, **peak)


def simple_bound():
    # Finite repertoire for every depth, including both base colours.
    cases = [("h", "j", "i", "j"), ("p", "i"), ("c", "j", "j"),
             ("b", "i"), ("s", "a"), ("s", "u"), ("z", "a"), ("z", "u")]
    ends = [("c", "j", ("b", "i")), ("c", ("b", "i"), "j")]
    steps = sum(len(path_to_base(t)) for t in cases)
    return 1 + 2*(len(cases)+1) + steps + max(len(path_to_base(t)) for t in ends)


def main():
    cases = [carrier_test(m, n, i) for m in range(4)
             for n in range(4) for i in range(n+1)]
    checks = [comparisons(m, n) for m, n in ((1, 2), (2, 2), (3, 1))]
    bound = simple_bound()
    assert all(c["max_steps"] <= bound for c in checks)
    print(json.dumps(dict(forward_backward=len(cases),
                          examples=[r for r in cases if r["rows"] == 3 and
                                    r["level"] == r["identities"]],
                          bound_per_arm=bound, comparisons=checks),
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
