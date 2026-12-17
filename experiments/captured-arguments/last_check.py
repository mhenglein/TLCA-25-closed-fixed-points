"""Check synchronization on finite graphs and sample the two growing examples."""
from functools import lru_cache
from itertools import product
import json

from background_check import (ap, lam, head, isapp, swap, complete, walk, steps, reach, I,
                              OMEGA as O, DELTA as D, paths)
from sites_check import insert

K = lam("x y", "x")
S = lam("x y", "y")
E = lam("e", ap("e", "e", ap("e", "e")))
B = ap(E, E)


@lru_cache(maxsize=40000)
def cone(t):
    return frozenset(walk(t, lambda _: None, cap=2000)[0])


@lru_cache(maxsize=40000)
def bottom(t):
    # Common descendants of *all* reducts, on exhausted finite graphs.
    reached = cone(t)
    c = set(reached)
    for u in reached:
        c.intersection_update(cone(u))
    assert c
    return frozenset(c)


def view(t):
    assert isapp(t)
    return bottom(t[0]), bottom(t[1])


def alignment():
    # Six closed simultaneous substitutions at each source. No reduction
    # of a filled term is used to generate an open edge.
    substitutions = [dict(x=x, y=y) for x, y in [
        (I, K), (K, S), (S, I), (lam("z", O), K), (lam("z", ap("z", I)), S),
        (lam("z", ap("z", "z")), I)]]
    payloads = [I, "x", O, ap("x", I), ap("x", ap("y", I), D), ap("y", "x", I),
                ap(lam("w", ap("x", "w", ap("y", "w"))), I),
                lam("w", ap("y", ap("x", "w"), "w")),
                ap(lam("h", ap("h", ap("x", I))), "y")]
    total = cases = open_states = filled_states = mismatch = common = 0
    for q in payloads:
        for t in [ap(O, q), ap(O, q, ap("y", I)), swap(q, I),
                  ap(lam("z", ap(O, ap("z", I))), q), ap(lam("h", ap("h", q, I)), O),
                  ap(lam("u", ap(O, lam("v", ap("u", "v")))), q)]:
            raw = cone(t)
            assert all(head(u) is not None for u in raw)
            open_states += len(raw)
            pinned = bottom(t)
            for env in substitutions:
                filled = insert(t, env)
                at_end = bottom(filled)
                # Every filled target reaches any chosen element of at_end.
                # Check the classes of both children at the *same* endpoint.
                actual = {view(a) for a in at_end}
                for w in pinned:
                    b = insert(w, env)
                    assert view(b) in actual
                    mismatch += b not in at_end
                    common += 1
                filled_states += len(cone(filled))
                cases += 1
            total += 1
    assert 0 < mismatch < common
    return dict(starts=total, filled_trials=cases, open_reducts_by_start=open_states,
                filled_reducts_by_trial=filled_states, common_end_comparisons=common,
                failing_literal_memberships=mismatch, class_pair_mismatches=0)


def mixed():
    q = lam("v", ap("v", "v"))
    l = lam("a b c d e f", ap("b", I))
    def half(tag):
        return lam("x", ap("x", l, q, tag, ap("x", "x")))
    w = ap(half(I), half(I))
    tags = [I, O, B, w, ap(w, O), lam("k", ap("k", w, "k"))]
    lengths = []
    for x, y in product(tags, repeat=2):
        yy = ap(half(y), half(y))
        assert head(ap(half(x), half(y))) == ap(half(y), l, q, x, yy)
        for a in [yy, O, B]:
            # The last a need not be the literal successor.
            lengths.append(reach(ap(half(y), l, q, x, a), ap(q, I, a), 8))
    assert set(lengths) == {7}
    return dict(tag_pairs=len(tags)**2, cut_trials=len(lengths), setup_steps=7)


def deep():
    # Internal contractions under a partial lambda can get ahead of the head.
    d = lam("h v", ap("h", "h", ap(O, "v")))
    t = ap(d, d, "z")
    right = "z"
    largest = extra = 0
    for i in range(31):
        for _ in range(2):
            assert t[1] == right
            assert paths(t, "z") == ["R"*(i+1)]
            largest = max(largest, i+1)
            nxt = head(t)
            assert nxt is not None and nxt != t
            targets = set(steps(t))
            assert {t, nxt} <= targets
            assert all(paths(u, "z") == ["R"*(i+1)] for u in targets-{nxt})
            extra += len(targets-{t, nxt})
            t = nxt
        right = ap(O, right)
    return dict(head_stops=62, deepest_unique_input=largest,
                extra_immediate_targets=extra)


def grow():
    nxt = ap("s", "b", "b")
    succ = lam("r t", ap("r", ap("n", "r", "t")))
    h = lam("h b s n v", ap("h", "h", "b", nxt, succ, ap("n", D, ap("b", nxt))))
    assert not steps(h)
    # Use an inert name e for delta under iteration. Perform the
    # independent finite numeral test before specializing it to delta.
    one = lam("r t", ap("r", "t"))
    total = numerals = erased = 0
    for b, s in [("z", "a"), (lam("x", O), K), (O, I), (I, O), (lam("x", B), B)]:
        n, last = one, ap(b, s)
        t = ap(h, h, b, s, n, last)
        for k in range(12):
            assert t == ap(h, h, b, s, n, last)
            goal = "v"
            for _ in range(k+1):
                goal = ap("e", goal)
            test = ap(n, "e", "v")
            for _ in range(2*(k+1)+2):
                if test == goal:
                    break
                test = complete(test)
                numerals += 1
            assert test == goal
            changed = ap(h, h, b, s, n, "discard")
            for _ in range(5):
                assert t[1] == last and changed[1] == "discard"
                t, changed = head(t), head(changed)
                total += 1
            assert t == changed
            erased += 1
            s = ap(s, b, b)
            last = ap(n, D, ap(b, s))
            n = insert(succ, {"n": n})
    return dict(head_stops=total, erased_last_inputs=erased, advancing_calls=erased,
                finite_numeral_developments=numerals, stacks=5, blocks_per_stack=12)


def one_stack():
    # All four functions return zeros on *every* input. But the unchanged
    # function need not preserve the bit if its argument changes.
    x = lam("s", ap(O, "s"))
    y = lam("s", B)
    q = lam("s", O)
    t = ap("x", ap("y", I))
    old, left, right = [insert(t, e) for e in
                        [dict(x=x, y=y), dict(x=q, y=y), dict(x=x, y=q)]]
    assert head(old) == ap(O, ap(y, I))
    assert ap(O, B) in steps(head(old))
    assert head(left) == O
    assert ap(O, O) in steps(head(right))
    assert head(ap(y, I)) == B and head(ap(q, I)) == O
    assert head(B) == ap(B, B) and steps(O) == (O,)
    return dict(unchanged="Omega Delta", left="Omega", right="Omega Omega",
                status="Failed local rule at the original stack only. See proof for the bits.")


if __name__ == "__main__":
    print(json.dumps(dict(alignment=alignment(), mixed=mixed(), depth=deep(),
                          changing=grow(), single_stack=one_stack()), sort_keys=True, indent=2))
