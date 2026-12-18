"""Exercise both a labelled join and an independent open-code interpreter."""
from collections import Counter
from itertools import product
import json

from directed_check import I, O, DUP, ap, bind, lam, names, raw, step, vr

J = lam("p q", ap("p", "q"))
K = lam("p q", "p")
K1 = lam("p q", "q")
G = lam("g u", ap("g", "g", "u"))


def pack(*values):
    return lam("s", ap("s", *values))


L = lam("l t i g r", ap("g", "g", pack("l", "t", "i", "g",
                                      ap("l", "l", "t", "i", "g", "r"))))


def seed(c):
    pair = pack(lam("p q", ap("w", "p", "q")), lam("f", ap("b", "f")))
    t = lam("w b", pack(ap(c, pair)))
    f = lam("x", ap(G, G, pack(L, t, I, G, "x")))
    body = ap(L, L, ap("w", ap("b", "i"), "t"), "i", G, ap("t", "w", "b"))
    x = ap(lam("t i w b", body), t, I, J, J)
    return t, f, x


def effective(d, e):
    return (lam("p q", ap(d, "p", "q")),
            lam("f", ap(e, lam("x", ap("f", "x")))))


def target(c, de):
    return ap(L, L, seed(c)[0], I, G, pack(ap(c, pack(*de))))


def at(t, a):
    for i in a:
        t = t[i + 1]
    return t


def head(t):
    p = ()
    while t[0] == "@":
        if t[1][0] == "L":
            return p
        t, p = t[1], p+(0,)
    return None


def wh(t):
    for _ in range(500):
        p = head(t)
        if p is None:
            return t
        t = step(t, names(t), {p})[0]
    raise AssertionError("no weak head within the test budget")


# z is always called at arity one. Both dormant operands use local bindings.
def family(k, d, e):
    xs = "".join(" b%d" % j for j in range(k))
    h = lam("a"+xs+" c", ap("f", "a"))
    v = lam("h u", ap("h", "a", *([I]*k), ap(d, "h", "u")))
    return (lam("z a", ap("z", v)), lam("f v", ap("v", h, ap(e, "f", "v"))))


def law(de):
    d, e = de
    t = wh(ap(d, ap(e, "f"), "a"))
    assert t[0] == "@" and t[1] == vr("f") and wh(t[2]) == vr("a")


def split(t):
    args = []
    while t[0] == "@":
        args.append(t[2])
        t = t[1]
    return t, list(reversed(args))


def requests(de):
    # A closure is source address, OPEN subterm, environment. Each new
    # request learns exactly one open head, never normalizing any argument.
    d, e = de
    seen, path = {}, []
    stack = [(None, vr("a"), []), ("e0", None, [])]
    here = ("d", d, [])
    for _ in range(500):
        p, t, env = here
        if p == "e0":
            stack.append((None, vr("f"), []))
            here = ("e", e, [])
            continue
        if p is None:
            if t == vr("f"):
                assert len(stack) == 1
                here = stack.pop()
                continue
            assert t == vr("a") and not stack
            return seen, path
        h, args = split(wh(t))
        if h[0] == "L":
            assert not args
            reply = ("L",)
            here = (p+"/b", h[1], [stack.pop()]+env)
        else:
            reply = ("v", h[1], len(args))
            for j in reversed(range(len(args))):
                stack.append((p+"/"+str(j), args[j], env))
            here = env[h[1]]
        assert seen.setdefault(p, reply) == reply
        path.append((p, reply))
    raise AssertionError("too many requests")


def complete(seen):
    def fill(p, depth):
        if p not in seen:
            return I
        if seen[p] == ("L",):
            return bind(fill(p+"/b", depth+1))
        _, i, n = seen[p]
        assert 0 <= i < depth
        return ap(vr(i), *(fill(p+"/"+str(j), depth) for j in range(n)))

    return tuple(fill(p, 0) for p in "de")


def interpolate(left, right):
    seen, transcript = requests(left)
    assert requests(right) == (seen, transcript)
    representative = complete(seen)
    law(representative)
    assert requests(effective(*representative)) == (seen, transcript)
    holes = []

    def join(p, t, u):
        if p not in seen:
            holes.append((p, t, u))
            return ap("selector", t, u)
        h, xs = split(wh(t))
        g, ys = split(wh(u))
        if h[0] == "L":
            assert g[0] == "L" and not xs and not ys
            return bind(join(p+"/b", h[1], g[1]))
        assert g == h and len(xs) == len(ys)
        return ap(h, *(join(p+"/"+str(i), a, b)
                       for i, (a, b) in enumerate(zip(xs, ys))))

    de = tuple(join(p, t, u) for p, t, u in zip("de", left, right))
    law(de)  # Even the open equation with a fresh neutral selector.
    assert requests(de) == (seen, transcript)
    for z in (O, DUP, K, K1):
        family_at_z = tuple(ap(lam("selector", t), z) for t in de)
        law(family_at_z)
        assert requests(family_at_z) == (seen, transcript)
    return len(set(p for p, t, u in holes if t != u))


class Origins:
    def __init__(self, x):
        self.vertices = {a for a, s in raw(x) if s[0] != "v"}
        self.groups = {a: {a} for a in self.vertices | {None}}
        self.firings = Counter()
        self.survive = Counter()

    def pair(self, a, b):
        g = self.groups[a] | self.groups[b]
        for k in g:
            self.groups[k] = g


class Path:
    def __init__(self, x, graph, f=None):
        self.t, self.graph, self.steps = x, graph, 0
        if f is None:
            self.ids = names(x)
        else:
            self.t = ap(f, x)
            self.ids = {a: (a[1:] if a[:1] == (1,) else None,)
                        for a, _ in raw(self.t)}

    def fire(self, place):
        p = place+head(at(self.t, place))
        if self.graph is not None:
            a, b = self.ids[p][-1], self.ids[p+(0,)][-1]
            self.graph.pair(a, b)
            self.graph.firings[(a, b)] += 1
        self.t, self.ids, _ = step(self.t, self.ids, {p})
        self.steps += 1

    def run(self, a, n):
        for _ in range(n):
            self.fire(a)


T_SLOT = (0, 0, 0, 1)
PAIR_BODY = (1, 0, 1, 1, 0)
W_SLOT = PAIR_BODY + (0, 1, 0, 0)
B_SLOT = PAIR_BODY + (1, 0)
W_APP = (0, 1, 0, 0)
B_BINDER = (1, 0)


def join(c):
    _, f, x = seed(c)
    g = Origins(x)
    l, r = Path(x, g), Path(x, g, f)
    for p, a in ((l, ()), (r, (1,))):
        p.run(a, 4)
        p.run(a+T_SLOT, 5)
        p.run(a+(1,), 2)
        p.run(a+W_SLOT, 2)
        p.run(a+B_SLOT, 1)
        assert at(p.t, a) == target(c, (J, J))
    l.run((), 5)
    r.run((), 1)
    assert l.t == r.t
    for a, v in raw(l.t):
        if v[0] != "v":
            u, w = l.ids[a][-1], r.ids[a][-1]
            g.pair(u, w)
            g.survive.update([u, w])
    assert g.groups[W_APP] == {W_APP, B_BINDER}
    assert g.firings[W_APP, B_BINDER] == 2
    assert g.survive[W_APP] == g.survive[B_BINDER] == 2
    setup = [{(0,)*j, (0,)*(4+j2)} for j, j2 in enumerate((3, 2, 1, 0))]
    # j=0 is the outermost application, calling the innermost binder.
    for group in setup:
        assert g.groups[next(iter(group))] == group
    assert len(g.groups[None]) == len(g.vertices)+1-10
    return g, setup, dict(sites=len(g.vertices), ground=len(g.groups[None])-1,
                          left=l.steps, right=r.steps)


def translate(t, choices, p=()):
    if t[0] == "v":
        return t
    us = [translate(u, choices, p+(i,)) for i, u in enumerate(t[1:])]
    if p not in choices:
        return (t[0], *us)
    d, e = choices[p]
    return ap(d, *us) if t[0] == "@" else ap(e, bind(us[0]))


def replay(c, groups, palette):
    t, _, x = seed(c)
    choices = {a: de for group, de in zip(groups, palette) for a in group}
    p = Path(translate(x, choices), None)
    for i in range(400):
        if at(p.t, (0, 0, 0, 0)) == ap(L, L):
            break
        p.fire(())
    else:
        raise AssertionError("setup")
    for _ in range(400):
        if at(p.t, T_SLOT) == t:
            break
        p.fire(T_SLOT)
    else:
        raise AssertionError("joint call")
    p.run((1,), 2)
    p.run(W_SLOT, 2)
    p.run(B_SLOT, 1)
    assert p.t == target(c, effective(*palette[-1]))
    return p.steps


def check():
    cases = []
    for k in range(12):
        pair = effective(*family(k, I, K))
        law(pair)
        seen, seq = requests(pair)
        assert seen["d/b/b"] == ("v", 1, 1)
        differences = interpolate(pair, effective(*family(k, O, O)))
        assert differences == 2
        cases.append((len(seen), len(seq), differences))
    assert len(set(requests(family(k, I, K))[0]["d/b/b"] for k in range(12))) == 1
    assert len({tuple(requests(family(k, I, K))[1]) for k in range(12)}) == 12
    assert requests(effective(I, I)) != requests(effective(*family(0, I, I)))
    # One actual operand is used twice, producing repeated requests.
    twice = effective(lam("z a", ap("z", I, "a")),
                      lam("f x b", ap("x", ap("x", ap("f", "b")))))
    seen, path = requests(twice)
    law(twice)
    assert len(path) > len(seen)
    assert requests(effective(*complete(seen))) == (seen, path)
    joins = []
    for c in (I, O, lam("c", ap("c", "c", O))):
        _, setup, stats = join(c)
        joins.append(stats)
    palette = [(I, I), family(0, I, K), family(2, O, O)]
    groups = setup+[{W_APP, B_BINDER}]
    counts = Counter(replay(I, groups, choices)
                     for choices in product(palette, repeat=len(groups)))
    return dict(records_at_arity_one=len(cases), sizes_visits_changed_holes=cases,
                repeated_addresses=len(path)-len(seen), joins=joins,
                translated_replays=sum(counts.values()),
                translated_steps=sorted(counts.items()))


if __name__ == "__main__":
    print(json.dumps(check(), sort_keys=True, indent=2))
