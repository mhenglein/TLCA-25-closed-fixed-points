"""Projection of unary f runs over individual reductions, §61. Use -B.

A tick on a redex *application* tracks residuals only. The bit calculations
run separately, marking a *binder* and comparing all later head events.
"""
from check import ap, counts, ident, lam, parse, spine, step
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
        if len(events) > 100:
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


if __name__ == "__main__":
    fixture()
    slow(8)
    vacuous(8)
    print(dict(counts))
