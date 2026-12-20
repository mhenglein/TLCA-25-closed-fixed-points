"""Falsify the split lemma on complete small cones. No infinite verdict by search."""
from functools import lru_cache
from beta import cone, lam, parse, steps, subst
from check import terms
from orbits import apply, delta, omega, reduce_at, contains
from payloads import q, identity
from patterns import tree


@lru_cache(None)
def normal(t):
    c = cone(t, 60, 90)
    if not c.complete:
        return None
    nf = [u for u in c.parents if not any(steps(u))]
    assert len(nf) <= 1
    return nf[0] if nf else None


def put(t, a, b):
    # index 0 is x, 1 is y. Preserve both names when left open.
    # Instantiate y first with a closed term or with the future index 1.
    return subst(subst(t, b, 1), a)


def paths(t, depth=0, p=()):
    # Normal forms have exactly their own stable splits.
    if isinstance(t, int):
        return {} if t in (depth, depth+1) else {p: t}
    out = {}
    for i, v in enumerate(t):
        out.update(paths(v, depth + lam(t), p + (("B" if lam(t) else "LR"[i]),)))
    if len(out) == sum(nodes(u) for u in t):
        out[p] = t
    return out


def nodes(t):
    return 1 if isinstance(t, int) else 1 + sum(map(nodes, t))


def stable(t, a, b, path):
    d = 0
    for s in path:
        if s == "B":
            d += 1
            t = t[0]
        else:
            op = subst(subst(t[0], b, d+1), a, d)
            v = normal(op)
            if v is None:
                return None
            if lam(v):
                return False
            t = t[int(s == "R")]
    return True


def axes():
    active = dropped = skipped_terms = skipped_pairs = skipped_paths = 0
    for n in range(3, 8):
        for t in terms(n, 2):
            u = normal(t)
            if u is None:
                skipped_terms += 1
                continue
            base = paths(u)
            for a, b in [(identity, identity), (delta, identity),
                         (parse("λa b.b"), delta)]:
                ax = normal(put(t, a, 1))
                ay = normal(put(t, 0, b))
                if ax is None or ay is None:
                    skipped_pairs += 1
                    continue
                left, right = paths(ax), paths(ay)
                for p in left.keys() & right.keys():
                    if left[p] != right[p]:
                        continue
                    safe = stable(ax, a, b, p), stable(ay, a, b, p)
                    if None in safe:
                        skipped_paths += 1
                    elif all(safe):
                        assert base.get(p) == left[p], (t, a, b, p)
                        assert stable(u, a, b, p) is True
                        active += 1
                    else:
                        dropped += 1
    assert active and dropped
    print(active, "stable path checks,", dropped, "split losses")
    print("UNKNOWN:", skipped_terms, "terms,", skipped_pairs, "pairs,",
          skipped_paths, "paths")


def check():
    # Both axes display a permanent final I, the double filling does not.
    t = apply(0, 1, identity)
    for ax in (put(t, identity, 1), put(t, 0, identity)):
        assert normal(ax) == (1, identity) or normal(ax) == ((0, identity), identity)
        assert not stable(normal(ax), identity, identity, "R")
    assert normal(put(t, identity, identity)) == identity
    axes()
    large = parse("λa b c d e f g h i j k.k")
    for tag in (identity, delta):
        recur = apply(3, 3, 2, 1, tag)
        field = (1, identity)
        body = apply(2, 2, field, apply(2, 2, recur, field))
        d = ((((body,),),),)
        seed = apply(d, d, delta, q, tag)
        term = seed
        for n in range(6):
            for k in (4, 3, 2, 1):
                term = reduce_at(term, (0,)*(k-1))
            for prefix in ((0, 1), (1, 1)):
                term = reduce_at(term, prefix, prefix+(0,))
            assert term == apply(omega, tree(), apply(omega, seed, tree()))
            term = term[1][0][1]
            assert term == seed and not contains(term, large)
    print("12 branch openings checked with two reducers")


if __name__ == "__main__":
    check()
