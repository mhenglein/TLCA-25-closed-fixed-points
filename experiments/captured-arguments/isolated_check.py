"""Check the closed calls, synchronized full developments and neutral cuts."""
from collections import Counter
import json

from directed_check import I, O, ap, full, lam, names, raw, sites, step, vr
from encoded_check import (B_BINDER, G, J, Origins, Path, W_APP, at, complete, head,
                           law, pack, requests, split, translate)


def drive(m):
    a = vr("a")
    for _ in range(m):
        a = lam("h", ap("h", a))

    def pass_on(v, i):
        if not i:
            return ap("f", v)
        y = "y%d" % i
        return ap(v, lam(y, pass_on(y, i-1)))

    return lam("z a", ap("z", a)), lam("f v", pass_on("v", m))


def continuation(a, w, b, cut=False):
    op = ap("z", "d") if cut else "d"
    return lam("g d", ap("g", "g", pack(ap(op, a, w, b))))


def give(w, b, cut=False):
    return lam("a", ap("a", continuation("a", w, b, cut)))


def driver(cut=False):
    return lam("r w b", ap("w", ap("b", give("w", "b", cut)), "r"))


D = driver()
R = lam("k", ap("k", G, D))
R1 = lam("k", ap("k", G, driver(True)))
G2 = ap(G, G)
Z = vr("z")


def call(m):
    return ap(D, R, *drive(m))


def layer(t):
    return ap(G2, pack(t))


def power(q, t):
    for _ in range(q):
        t = layer(t)
    return t


F = lam("x", layer("x"))


def one(t, a):
    return step(t, names(t), {a})[0]


def normal(t):
    for _ in range(100):
        if not sites(t):
            return t
        t = full(t)
    raise AssertionError("normalization budget exceeded")


def phases(m):
    w, b = drive(m)
    x = call(m)
    f = give(w, b)
    waves = [x]
    for _ in range(2*m+4):
        waves.append(full(waves[-1]))
    e = ap(f, R)
    if m == 0:
        assert waves[-1] == ap(lam("y", ap(f, "y")), R)
        assert one(waves[-1], (0, 0)) == e
    else:
        assert waves[-1] == e
    for _ in range(4):
        waves.append(full(waves[-1]))
    post = ap(R, continuation(R, w, b))
    assert waves[-4] == post
    assert waves[-3] == ap(continuation(R, w, b), G, D)
    assert waves[-1] == ap(lam("s", ap(G2, "s")), pack(x))
    assert one(waves[-1], ()) == layer(x)
    assert one(waves[-2], ()) == layer(x)
    return waves


def relation():
    x = call(0)
    assert x == ap(D, R, J, J)
    g = Origins(x)
    l = Path(x, g)
    r = Path(x, g, F)
    r.fire(())
    while l.t != layer(x) and l.steps < 100:
        l.fire(())
    assert l.t == r.t
    for a, v in raw(l.t):
        if v[0] != "v":
            u, w = l.ids[a][-1], r.ids[a][-1]
            g.pair(u, w)
            g.survive.update([u, w])
    assert g.groups[W_APP] == {W_APP, B_BINDER}
    assert g.firings[W_APP, B_BINDER] == 1
    assert g.survive[W_APP] == g.survive[B_BINDER] == 2
    sizes = Counter(len(g.groups[a]) for a in g.vertices if a not in g.groups[None])
    return dict(steps=[l.steps, r.steps], ground=len(g.groups[None])-1,
                sites=len(g.vertices), groups=sorted((k,v//k) for k,v in sizes.items()))


def change(t, a):
    if not a:
        return Z
    kids = list(t[1:])
    kids[a[0]] = change(kids[a[0]], a[1:])
    return (t[0], *kids)


def neutral(t):
    return split(t)[0] == Z


def unlayer(t):
    # Classify the first obstruction by a literal finite witness. Stripping
    # a pack at G G is syntactic cancellation, not a head-machine descent.
    seen = {}
    for i in range(400):
        if neutral(t):
            return None, "neutral_head"
        if t[0] == "@" and t[1] == G2:
            right = t[2]
            if neutral(right):
                return None, "neutral_field"
            assert right[0] == "L"
            h, xs = split(right[1])
            if h == Z:
                return None, "neutral_pack_body"
            assert h == vr(0) and len(xs) == 1
            # This closure is independent of the selector.
            assert one(one(ap(right, I), ()), ()) == xs[0]
            return xs[0], None
        if t in seen:
            orbit = list(seen)[seen[t]:]
            assert orbit and all(u[0] == "@" and neutral(u[2]) for u in orbit)
            return None, "loop_with_neutral_operand"
        seen[t] = i
        a = head(t)
        assert a is not None, "unexpected head shape"
        t = one(t, a)
    raise AssertionError("unclassified within the budget")


def depth(t, limit):
    for j in range(limit):
        t, reason = unlayer(t)
        if reason:
            return j, reason
    raise AssertionError("cut past predicted limit")


def all_cuts(t, bound):
    hist = Counter()
    for a, _ in raw(t):
        d, reason = depth(change(t, a), bound)
        hist[(d, reason)] += 1
    return hist


def shifts(m):
    w, b = drive(m)
    steps = 2*m+8
    rs = ap(lam("z", R1), I)
    # Reinsert the identity without modifying other occurrences.
    rs = one(rs, ())
    assert normal(rs) == R
    histogram = Counter()
    for blocks in (0, 1, 2):
        for split_here in (False, True):
            if split_here:
                y = ap(R, continuation(R1, w, b))
                target = ap(R, continuation(R, w, b))
                origin = ap(R, continuation(rs, w, b))
            else:
                y = ap(D, R1, w, b)
                target = call(m)
                origin = ap(D, rs, w, b)
            # Reduce just the one I d in the changed copy.
            modified = sites(origin)-sites(target)
            assert len(modified) == 1
            assert one(origin, modified.pop()) == target
            y = power(blocks, y)
            q = steps*blocks + (steps-3 if split_here else 0)
            estimate = 2+(q+3)//steps
            d, reason = depth(y, estimate+1)
            assert d == estimate and reason == "neutral_head"
            histogram[d] += 1
    return histogram


def stop_counts(m):
    x = call(m)
    t = x
    shape = Counter()
    for _ in range(400):
        if t == layer(x):
            return shape
        h, fields = split(t)
        assert h[0] == "L" and len(fields) in (1, 2, 3)
        if len(fields) == 3:
            assert t == x
        if len(fields) == 2:
            assert not sites(fields[-1]) and fields[-1][0] == "L"
        shape[len(fields)] += 1
        t = one(t, head(t))
    raise AssertionError("no return")


def check():
    out = dict(components=relation())
    all_records, stops, phases_seen, witnesses = set(), Counter(), [], Counter()
    cuts, every = Counter(), Counter()
    for m in range(13):
        w, b = de = drive(m)
        law(de)
        seen, path = requests(de)
        assert complete(seen) == de
        for p, reply in seen.items():
            next_keys = ['b'] if reply == ('L',) else map(str, range(reply[2]))
            assert all(p+'/'+a in seen for a in next_keys)
        all_records.add(tuple(path))
        assert not sites(w) and not sites(b)
        changed = translate(call(0), {W_APP: de, B_BINDER: de})
        assert normal(at(changed, (0, 1))) == w
        assert normal(at(changed, (1,))) == b
        assert at(changed, (0, 0)) == ap(D, R)
        stops.update(stop_counts(m))
        waves = phases(m)
        phases_seen.append(len(waves)-1)
        witnesses.update(shifts(m))
        cuts.update(all_cuts(ap(give(w, b), R), 3))
        if m <= 3:
            for q, t in enumerate(waves):
                bound = 3+(q+3)//(2*m+8)
                d = all_cuts(t, bound)
                assert max(n for (n, _) in d) == bound-1
                every.update(d)
            every.update(all_cuts(power(2, ap(give(w, b), R)), 5))
    assert len(all_records) == 13
    out.update(legal_records=len(all_records), pre_return_arity=sorted(stops.items()),
               phase_lengths=phases_seen, sharp_examples=sorted(witnesses.items()),
               pre_split_cuts=sum(cuts.values()), pre_split=sorted(cuts.items()),
               additional_cuts=sum(every.values()), other_phases=sorted(every.items()))
    return out


if __name__ == "__main__":
    print(json.dumps(check(), sort_keys=True, indent=2))
