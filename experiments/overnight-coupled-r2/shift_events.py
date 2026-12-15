"""Projection of unary f runs over individual reductions, §§61–62. Use -B.

A tick on a redex *application* tracks residuals only. The bit calculations
run separately, marking a *binder* and comparing all later head events.
"""
from check import ap, counts, i, ident, lam, parse, shift, spine, step
from event_paths import checked, drop_f
from head_marks import erase, kind, mark, plug, tick
from power_paths import fixture


def develop(t):
    if kind(t) == 3:
        h, a = t[0]
        assert lam(h)
        return plug(develop(h[0]), develop(a))
    if isinstance(t, int):
        return t
    return tuple(map(develop, t))


def fire(t):
    if kind(t) == 3:
        h, a = t[0]
        assert lam(h)
        return plug(h[0], a), True
    h, a = t
    if lam(h):
        return plug(h[0], a), False
    u, skip = fire(h)
    return (u, a), skip


def project(t, path, depth):
    src, tgt = mark(t, path), develop(mark(t, path))
    events, survivors, layer = [], [], 0
    while layer < depth:
        if len(events) > 180:
            raise AssertionError("UNKNOWN: observation budget exhausted")
        assert develop(src) == tgt
        a = erase(src)
        if spine(a)[0] == 0:
            assert src[0] == tgt[0] == 0
            src, tgt = src[1], tgt[1]
            layer += 1
        else:
            src, skip = fire(src)
            assert erase(src) == step(a)
            if not skip:
                survivors.append((len(events), layer, tgt))
                tgt = step(tgt)
            events.append((layer, a))
    assert develop(src) == tgt
    return events, survivors


def causes(events):
    out = set()
    for j, (layer, term) in enumerate(events):
        h, args = spine(term)
        live, hit = checked(ap(tick(h), *args))
        assert hit
        for k in range(j+1, len(events)):
            while layer < events[k][0]:
                live = drop_f(live)
                layer += 1
            assert erase(live) == events[k][1]
            live, hit = checked(live)
            if hit:
                out.add((j, k))
    return out


def proof(t, paths, depth):
    base, keep = None, None
    for path in paths:
        e, v = project(t, path, depth)
        a, b = causes(e), causes([r[1:] for r in v])
        ix = [r[0] for r in v]
        assert [layer for _, layer, _ in v] == [e[j][0] for j in ix]
        assert all(k in ix for j, k in a)
        assert {(ix[j], ix[k]) for j, k in b} == {
            (j, k) for j, k in a if j in ix}
        counts["projections"] += 1
        counts["causal pairs"] += len(a)
        counts["skips"] += len(e)-len(v)
        if base is None:
            base, keep = e, list(range(len(e)))
        else:
            assert e == previous
        previous = [r[1:] for r in v]
        keep = [keep[j] for j in ix]
        t = develop(mark(t, path))
    if paths:
        return t, base, keep
    raise AssertionError("use a nonempty path list")


def slow(depth):
    d = parse(f"λf r.f (r ({ident} r))")[0]
    t = (d, d)
    u, base, keep = proof(t, [(), (1, 1)], depth)
    assert u == (0, t)
    def shape(term):
        h, args = spine(term)
        return h, len(args)
    assert [(base[k][0], shape(base[k][1])) for k in keep] == [
        (layer+1, shape(term)) for layer, term in base if layer+1 < depth]
    missing = [j for j in range(len(base)) if j not in keep]
    assert [base[j][0] for j in missing] == [0]+list(range(2, depth))
    a = causes(base)
    assert all((j, len(base)-1) in a for j in missing)
    assert (0, 1) in a and base[1][1] != t
    counts["skips reaching last call"] += len(missing)


def vacuous(depth):
    d = parse(f"λf r.(λz.f (r r)) {ident}")[0]
    t = (d, d)
    paths = [(0, 0), (1, 0)]
    u, a, keep = proof(t, paths+[()], depth)
    v, b, rest = proof((0, t), [(1,)+p for p in paths], depth)
    assert u == v
    assert b == [(j+1, term) for j, term in a if j+1 < depth]
    assert len(keep) == len(rest) == depth-1
    assert keep == list(range(2, len(a), 2))
    assert rest == list(range(0, len(b), 2))
    assert causes(a) == {(j, k) for j in range(0, len(a), 2)
                          for k in range(j+2, len(a), 2)}
    counts["vacuous skipped copies"] += depth + depth-1


def tracked(t, paths, depth):
    """Map original indices by actual surviving contractions."""
    kept, stages = None, []
    for path in paths:
        e, v = project(t, path, depth)
        if kept is None:
            first, kept = e, list(range(len(e)))
        else:
            assert e == previous
        ix = [r[0] for r in v]
        stages.append([kept[j] for j in range(len(e)) if j not in ix])
        kept = [kept[j] for j in ix]
        previous = [r[1:] for r in v]
        t = develop(mark(t, path))
    return t, first, kept, stages


def discarded(m, hold=False):
    # At E(x), K receives p(f^j x). Q precomposes p by f.
    # Right association means all pending entries together reduce to I.
    n = 2*m
    c = parse(f"λw.{ident}")
    h = parse(f"λf r t.f (t {ident} r r (λp.t (λa.p (f a))))")[0]

    def tail(z, lo, hi):
        u = i
        for j in reversed(range(lo, hi+1)):
            a = z
            for _ in range(j):
                a = (1, a)
            b = (0, a)
            item = (((0, shift(b, 1)),), c) if hold else (c, b)
            u = item, u
        return (u,)

    def inp(z):
        return ap(h, h, tail(z, 0, n))

    def drop(prefix):
        return [prefix+(0,)] * (2 if hold else 1) + [prefix]

    left = [(0,), ()]
    # Reduce the entire E(f x) I H at the head of the first remainder.
    left += [(1, 0, 0, 0)] + drop((1, 0, 0, 0))*(n+1)
    left += [(1, 0, 0)]
    prefix = (1, 1, 0)
    site = (0, 0, 0, 1) if hold else (0, 1)
    left += [prefix] + [prefix + (1,)*j + site for j in range(n+1)]
    point = len(left)
    left += drop(prefix+(1,)*n) + drop(prefix+(1,)*(n-1))
    right = drop(prefix)*2
    depth = m+4
    u, a, ks, ds = tracked(inp((1, 2)), left, depth)
    v, b, kr, _ = tracked((0, inp(2)), right, depth)
    assert u == v == (0, ap(h, h, tail(2, 2, n)))
    assert len(ks) == len(kr)

    def sites(events):
        index, where = {}, {}
        for j, (layer, t) in enumerate(events):
            fn, args = spine(t)
            if not (args[0] == c if hold else fn == c):
                continue
            slot = (layer, index.get(layer, 0))
            where[slot] = j
            index[layer] = slot[1]+1
        assert all(z == n+1 for z in index.values())
        return where

    l, r = sites(a), sites(b)
    assert ds[point] == [l[depth0, n] for depth0 in range(2, depth)]
    mapping = dict(zip(kr, ks))
    assert {j for j in kr if j in r.values()} == {
        j for (d, k), j in r.items() if k >= 2}
    for (layer, j), event in r.items():
        if j >= 2:
            assert mapping[event] == l[layer, j-2]
            counts["register matches"] += 1
    for layer in range(2, depth):
        fn, args = spine(a[l[layer, n]][1])
        assert args[0] == c if hold else fn == c
        raw = spine(step(ap(fn, *args)))[1][0] if hold else args[0]
        for _ in range(layer):
            raw = step(raw)
        for _ in range(n+layer):
            assert raw[0] == 0
            raw = raw[1]
        assert raw == 1
        live = ap(tick(fn), *args)
        hit_h = False
        for _ in range(8):
            prev = spine(erase(live))[0]
            live, hit = checked(live)
            if prev == c and hold:
                assert hit
                counts["retained second steps"] += 1
            if prev == h:
                hit_h = hit
                break
        assert hit_h
        counts["register launches"] += 1
    for gap in range(m):
        assert mapping[r[3+gap, n-2*gap]] == l[3+gap, n-2*gap-2]
    counts["full register shifts"] += m


if __name__ == "__main__":
    fixture()
    slow(8)
    vacuous(8)
    for length in (1, 2, 3):
        discarded(length)
        discarded(length, True)
    print(dict(counts))
