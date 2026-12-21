"""Controls for the word cut and two nested guards, §§170–175.

All loops here are finite. They cannot decide nontermination, β equality or
the absence of a common decoder. An exhausted bound would be UNKNOWN.
"""
from collections import Counter

from caps import rounds
from cuts import D, I, O, app, lam
from one_state import cells, early, head
from omega_row import LIT, tag as outer_tag
from recurrent import count, fire, pack, pi
from replay import shift
from self_row import A, send, ski, tag
from stage_control import counts as activations, op, scan, stage
from state_calls import Calls, code, leaf

checks = Counter()
K, R = pi(2, 0), pi(2, 1)


def block(t, n):
    return cells([LIT]*n, t)


def protect(t, n, depth=0):
    if isinstance(t, int):
        assert t != depth or n == 0, "tail exposed"
        return int(t == depth)
    if n and t == block(depth, n):
        return 1
    return sum(protect(x, n, depth+(len(t) == 1)) for x in t)


def cuts():
    # 0 names the free terminal, including where pairs are copied under binders.
    for n in range(1, 5):
        t = block(0, n)
        for initial in (app(t, *([R]*n)), (t, K), (D, t), (K, t),
                        (lam(1, pack(0, 0)), t), (lam(1, (0, R)), t)):
            layer = {initial}
            for i in range(n):
                more = set()
                for v in layer:
                    for u, path in rounds(v):
                        actual = v
                        for p in path:
                            actual = fire(actual, p)
                        assert actual == u
                        kept = protect(u, n-i-1)
                        checks["parallel"] += 1
                        checks["erased"] += int(kept == 0)
                        checks["many"] += int(kept > 1)
                        more.add(u)
                layer = more
        assert head(app(t, *([R]*n)), (), 3*n) == 0
        # A binder at the root alone does not remove a tail. Both tails
        # can be recovered underneath, after feeding the binder once.
        for terminal in (K, I):
            under = fire(((shift(t, 1),), I), ())
            assert under == t
            filled = fire(((under,), terminal), ())
            assert head(app(filled, *([R]*n)), (), 3*n) == terminal
            checks["under"] += 1
    assert checks["erased"] and checks["many"]


def word(label, k):
    # The labelled half of Splitting heads §6.
    h = (0, I)
    for _ in range(k):
        h = h, R
    d = (cells([app(h, (LIT,), label)]+[LIT]*(k-1), (0, 0)),)
    w = d, d
    u = fire(w, ())
    u = head(u, (0, 0, 1), 3*k+4)
    assert u == block(w, k)
    return w


def periods():
    for m in range(1, 6):
        for label in (D, I, O):
            k = 2*m
            w = word(label, k)
            phases = []
            for j in range(m):
                s = block(w, 2*j)
                hit = early(s, k, 2*j)
                assert hit == 2*j
                phases.append(hit % k)
                # The actual feedback uses the last projected field of that word.
                assert head(app(s, *([R]*(k-1)), K), (), 3*k+1) == LIT
                checks["phases"] += 1
            assert len(set(phases)) == m
            checks["cycles"] += 1


def inner(p, t):
    b = lam(2, (shift(p, 2), app(0, (1, 1), 0)))
    return app(b, t, b)


def masks():
    # A two-continuation prefix forces every original site. A shorter
    # prefix permits omissions, even in a stage which takes a continuation.
    for j in (0, 1, 2):
        before = activations["unused"]
        scan(2, j, (I,), each=(j == 0))
        missing = activations["unused"] - before
        if not j:
            assert not missing
            checks["required"] = activations["single"]
        else:
            assert missing
            checks["unused"+str(j)] = missing
    assert checks["unused1"] == 1


def layers():
    # A gate that actually stops must erase all data at (507).
    stop = stage(code(ski(op(2, (I,)))), 0)
    for x in (D, I, O, K):
        for r in ("I", ("K", "I")):
            t = send(tag(r), x)
            assert Calls().reify(leaf(inner(stop, t))) == I
            checks["stopped"] += 1
    # Open guards and payloads. At the first call, isolate the two
    # operands of the next call without normalizing the waiting guard.
    for x in (I, K, D, 1):
        p = 0
        c = send(tag("I"), x)
        t = inner(p, c)
        b = t[1]
        assert head(t, (), 2) == (p, app(b, (c, c), b))
        checks["opened"] += 1
    for p in (I, K, D, (I,)):
        # Observe both state coordinates after the real outer update.
        # The guard is exposed before asking it to evaluate its payload.
        c = send(outer_tag(ski(p)), pack(-8, -9))
        m = Calls()
        root, args = m.wh(leaf(app(c, c, -7)), [leaf(-6)])
        assert root == -6 and len(args) == 3
        assert m.reify(args[0]) == A and m.reify(args[1]) == outer_tag(ski(p))
        root, fields = m.wh(args[2], [leaf(-5)])
        assert root == -5 and len(fields) == 2
        assert m.reify(fields[1]) == m.reify(leaf((p, -9)))
        root, fst = m.wh(fields[0], [leaf(-4)])
        root2, snd = m.wh(fst[1], [leaf(-3)])
        assert root == -4 and root2 == -3
        assert [m.reify(v) for v in snd] == [-7, -8]
        checks["outer"] += 1


if __name__ == "__main__":
    cuts()
    periods()
    layers()
    masks()
    print(dict(sorted(checks.items())), count["named"])
