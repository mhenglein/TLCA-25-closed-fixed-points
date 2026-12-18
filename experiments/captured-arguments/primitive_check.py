"""Finite de Bruijn tests for marker boundaries and normal stream stages."""
from collections import Counter
from itertools import product
import json

from background_check import (I, OMEGA, DELTA, ap, complete, head, inst,
                              isapp, islam, lam, steps)
from origins_check import K, driver, stages
from sites_check import free, insert, normal_or_binder, parallel


def parts(t, p=()):
    yield p, t
    if isinstance(t, tuple):
        for i, s in enumerate(t):
            yield from parts(s, p+(i,))


def at(t, p):
    for i in p:
        t = t[i]
    return t


def change(t, p, u):
    if not p:
        return u
    children = list(t)
    children[p[0]] = change(children[p[0]], p[1:], u)
    return tuple(children)


def below(p, q):
    return p[:len(q)] == q


def forms(q):
    for i, t in enumerate(stages(0, "tag", q)[:-1]):
        [p] = [r for r, u in parts(t) if u == "tag"]
        yield i, p, t


def recognize(t, q):
    matches = []
    for i, p, form in forms(q):
        try:
            tag = at(t, p)
        except (TypeError, IndexError):
            continue
        if isapp(tag) and not free(tag) and t == insert(form, {"tag": tag}):
            matches.append((i, p, tag))
    assert len(matches) <= 1
    return matches


def find(t, q):
    for p, w in parts(t):
        for i, r, tag in recognize(w, q):
            yield p, i, p+r+(0,), p+r+(1,), tag


def countdown(q):
    c = Counter()
    for a, v in product((OMEGA, ap(OMEGA, ap(I, I))),
                        (I, OMEGA, ap(DELTA, I), ap(K, DELTA, OMEGA))):
        rows = stages(0, ap(a, v), q)
        for i, source in enumerate(rows[:-1]):
            [(p, j, op, payload, tag)] = find(source, q)
            assert not p and i == j and tag == ap(a, v)
            assert at(source, op) == a and at(source, payload) == v
            targets = {stages(0, ap(a1, v1), q)[h]
                       for a1 in parallel(a) for v1 in parallel(v) for h in (i, i+1)}
            assert targets == parallel(source)
            c["pending"] += 1
            c["parallel_targets"] += len(targets)
    return c


def contacts(q):
    c = Counter()
    f = ap(I, q, I)
    z = ap(f, ap(f, "z"))
    for i, j in product(range(4), repeat=2):
        a = ap(OMEGA, I)
        inner = stages(0, ap(a, K), q)[j]
        t = lam("x", ap("x", inner))
        outer = stages(0, ap(a, t), q)[i]
        [(_, _, op, p, _), (u, phase, v, _, _)] = find(outer, q)
        assert phase == j and below(u, p) and not below(v, op)
        new = change(outer, u, z)
        b = lam("x", ap("x", z))
        raw = driver(0, ap(a, b), q)
        assert new == stages(0, ap(a, b), q)[i]
        for _ in range(4-i):
            new = head(new)
        assert new == ap(f, raw)
        c["payload_changes"] += 1

        # A real nested contact exposed *inside* a closed zero. The
        # cleanup sequence is inside the operator, never its outer tag.
        recursive = stages(0, ap(ap("l", "l"), K), q)[j]
        l = lam("l", ap(OMEGA, ap(K, I, recursive)))
        self = ap(l, l)
        after = head(self)
        src = stages(0, ap(self, I), q)[i]
        [(_, _, pos, _, _)] = [w for w in find(src, q) if w[0] == ()]
        marked = change(src, pos, after)
        assert marked in steps(src)
        opposite = stages(0, ap(self, K), q)[j]
        occ = pos+(1, 1)
        assert at(marked, occ) == opposite
        assert any(p == occ and below(inside, pos) for p, _, inside, _, _ in find(marked, q))
        for _ in range(2):
            right = pos+(1,)
            nxt = change(marked, right, head(at(marked, right)))
            assert nxt in steps(marked)
            marked = nxt
        assert marked == stages(0, ap(a, I), q)[i]
        [(_, phase, _, _, tag)] = find(marked, q)
        assert phase == i and tag == ap(a, I)
        c["operator_cleanups"] += 1
    return c


def nat(n):
    t = "z"
    for _ in range(n):
        t = ap("s", t)
    return lam("s z", t)


def normalize(t):
    # Use only on the indicated normalizing numeral and selector pieces.
    for _ in range(128):
        if not steps(t):
            return t
        t = steps(t)[0]
    raise AssertionError("local normalization bound")


def streams(q):
    c = Counter()
    guard = ap("n", I, I)
    succ = lam("s z", ap("s", ap("n", "s", "z")))
    l = lam("l d n", ap(guard, DELTA, DELTA,
                         ap("n", lam("r", "d"), I),
                         ap(guard, "l", "l", "d", succ)))
    assert not free(l) and not steps(l)
    for data in (I, DELTA):
        cursor = ap(l, l, data, nat(0))
        chain = cursor
        for i in range(6):
            for u in (l, ap(l, l), ap(l, l, data)):
                normal_or_binder(u, 16)
            assert not list(find(chain, q))
            assert complete(cursor) == head(cursor)
            new = head(head(complete(cursor)))
            prefix = ap(nat(i), I, I)
            # Remove both guards, keeping the new L L syntax untouched.
            for p in ((0, 0, 0, 0), (1, 0, 0, 0, 0)):
                assert at(new, p) == prefix and normalize(prefix) == I
                new = change(new, p, I)
                assert at(new, p[:-1]) == ap(I, at(new, p[:-1]+(1,)))
                new = change(new, p[:-1], head(at(new, p[:-1])))
            for p in ((0, 1), (1, 1)):
                new = change(new, p, normalize(at(new, p)))
            out = I if i == 0 else data
            cursor = ap(l, l, data, nat(i+1))
            assert new == ap(OMEGA, out, cursor)
            chain = change(chain, (1,)*i, new)
            assert complete(chain) == change(chain, (1,)*(i+1), head(cursor))
            c["cursor_steps"] += 1
            c["body_positions"] += sum(1 for _ in parts(chain))
    return c


if __name__ == "__main__":
    result = Counter()
    for decoder in (I, lam("u x", ap("u", DELTA, DELTA, "x")),
                    lam("u x", ap("u", K, "x", "x"))):
        result.update(countdown(decoder))
        result.update(contacts(decoder))
        result.update(streams(decoder))
    print(json.dumps(dict(result), indent=2, sort_keys=True))
