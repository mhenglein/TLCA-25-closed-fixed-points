"""Small exhaustive controls for active arguments, erasure and observations."""
from functools import lru_cache
from itertools import product
import json

from background_check import (I, OMEGA, ap, head, isapp, islam, lam, paths,
                              reach, steps, walk)
from sites_check import insert, paint, parallel, phases

K = lam("p q", "p")
S = lam("p q", "q")
C = lam("w", I)
IGN = lam("p", ap("p", I))
FN = (I, K, S, C, IGN, OMEGA)
VAR = "z"


@lru_cache(maxsize=4096)
def reducts(t):
    return frozenset(walk(t, lambda u: None, cap=2000)[0])


def has(t, i):
    return bool(paths(t, i))


def needs(t, i):
    return all(has(u, i) for u in reducts(t))


def applied(t, i):
    if not isinstance(t, tuple):
        return False
    return (isapp(t) and t[0] == i) or any(applied(u, i) for u in t)


def sites(t):
    names = []
    return paint(t, names), names


def live(t):
    u, names = sites(t)
    essential = tuple(i for i in names if needs(u, i))
    return u, names, essential


def marked_steps():
    # Ordered left, right and erased uses, movement under new binders,
    # nested operand cuts and driver function input restoring an eraser.
    z = VAR
    q = lam("b", ap("b", z, z))
    contexts = [
        ap(K, z, ap(z, I)), ap(S, ap(z, q), z),
        ap(lam("a", ap("p", "a", "a")), z),
        lam("w", ap(lam("a", ap("w", "a", ap("w", "a"))), z)),
        lam("b", ap(lam("a", ap(K, ap("b", "a"), ap("a", "b"))), z)),
        ap(K, ap("p", z, ap(K, z, ap(z, "p"))), ap(z, I)),
        ap(lam("a", ap("p", "a", ap(C, ap("a", I)))), z),
        ap(lam("a", ap("p", "a", ap(K, "a", ap("a", "a")))), z),
        ap(OMEGA, lam("s", ap("s", z)), ap(C, ap(z, z))),
        lam("b", ap("b", ap(lam("u", ap(K, z, ap(z, "b"))), "b"), z)),
        ap(lam("a", ap("p", "a", ap("p", "a", ap(K, "a", ap("a", I))))), z),
        ap("r", ap(C, ap(z, ap(z, z))), ap(K, z, z)),
    ]
    seen = set().union(*(reducts(t) for t in contexts))
    charged = both = bad = crosses = offspring = dead = live_total = 0
    dead_sets = 0
    for t in seen:
        u, names, keep = live(t)
        assert keep and all(not applied(u, i) for i in keep)
        remove = [i for i in names if i not in keep]
        dead += len(remove)
        live_total += len(keep)
        if remove:
            dead_sets += 1
            assert any(all(not has(v, i) for i in remove) for v in reducts(u))
        bad += sum(applied(u, i) for i in remove)
        # Follow individual labels through an actual single step. For each
        # old live label at least one individual residual must be live.
        for v in steps(u):
            for i in names:
                recoloured = insert(v, {j: z if j == i else "other" for j in names})
                surviving = live(recoloured)[2]
                assert bool(surviving) == (i in keep)
                offspring += len(surviving)
        for w in FN:
            pruned = insert(u, {i: w for i in remove})
            assert all(needs(pruned, i) for i in keep)
            # A real lambda can occur in the marked positions. No crossing
            # in this round after pruning. Compute both target sets directly.
            env = {i: w for i in keep}
            actual = parallel(insert(pruned, env))
            expected = {insert(v, dict(zip(keep, labels))) for v in parallel(pruned)
                        for labels in product(parallel(w), repeat=len(keep))}
            # For Omega one parallel step is a stutter. All other trial
            # fillings are normal. No extra synchronization assumption.
            assert actual == expected
            charged += 1
            both += len(actual)
            if remove:
                all_env = {i: w for i in names}
                naive = {insert(v, all_env) for v in parallel(u)}
                assert naive.issubset(actual)
                crosses += int(naive != actual)
    assert bad and crosses and offspring
    return dict(inputs=len(contexts), all_states=len(seen), dead_sites=dead,
                live_sites=live_total, live_descendants=offspring, mixed=dead_sets,
                applied_dead=bad, first_rounds=charged, targets_summed=both,
                failures_without_pruning=crosses)


def joint():
    # Compute actual reachability on separately and jointly opened terms.
    # The holes may be under an extra binder. In the last two contexts the
    # other fillings can use that binder (0 in the local nameless syntax).
    x, y, w = "x", "y", "w"
    pats = [ap(x, y), ap(y, x), ap(C, ap(x, y)),
            ap(K, ap(x, I), y), ap(S, x, ap(y, I)),
            ap(x, ap(y, I)), ap("r", ap(C, x), ap(C, y)),
            ap(lam("a", ap("a", "a")), ap(C, ap(x, y))),
            ap(K, ap(C, ap(x, y)), w), ap(x, y, w),
            ap("r", ap(K, I, ap(x, y)), ap(C, w)),
            lam("h", ap("h", ap(C, ap(x, y)))),
            lam("h", ap(x, y, "h"))]
    count = all_dead = failures = local = 0
    for p in pats:
        names = [i for i in (x, y, w) if has(p, i)]
        eq = any(all(not has(u, i) for i in names) for u in reducts(p))
        vals = (K, S, I, C, 0) if islam(p) else (K, S, I, C)
        for row in product(vals, repeat=len(names)):
            count += 1
            local += int(0 in row)
            env = dict(zip(names, row))
            indiv = [not needs(insert(p, {j: v for j, v in env.items() if j != i}), i)
                     for i in names]
            assert all(indiv) == eq
            all_dead += int(eq)
            failures += int(any(indiv) and not eq)
    assert failures and all_dead and local
    return dict(patterns=len(pats), assignments=count, simultaneous=all_dead,
                some_but_not_all=failures, uses_local_binder=local)


def moving():
    d = lam("d x y t", ap("d", "d", "x", "y", ap("x", ap("y", "t"))))
    rows = []
    for x, y in (("x", "y"), ("x", C), (C, "y")):
        last = "t"
        for n in range(1, 11):
            t = ap(d, d, x, y, last)
            last = ap(x, ap(y, last))
            dest = ap(d, d, x, y, last)
            assert reach(t, dest, 4) == 4
            if y == C:
                assert head(last[1]) == I
            if x == C:
                assert head(last) == I
        rows.append([len(paths(last, "x")), len(paths(last, "y")),
                     len(paths(last, "t")[0])])
    return rows


def pending():
    tests = [[], [I], [K, S], [lam("k", ap("k", "k")), "q"], ["q", "q", I]]
    count = proper = 0
    for k in (0, 1, 5, 17):
        seq = phases(k, lam("i u w", ap("w", "u")))
        for curr, nxt in zip(seq, seq[1:]):
            # Every proper prefix of the core reaches a literal normal form.
            t = curr[0]
            while isapp(t):
                p = t
                for _ in range(k+5):
                    if not steps(p):
                        break
                    p = head(p)
                    assert p is not None
                assert not steps(p)
                proper += 1
                t = t[0]
            for stack, m in product(tests, (0, 1, 4)):
                names = " ".join("u"+str(i) for i in range(m))
                u = lam(names, ap(curr, *stack))
                v = lam(names, ap(nxt, *stack))
                assert parallel(u) == {u, v}
                count += 1
    return dict(shifted_ticks=count, proper_spines=proper)


def calls():
    d = lam("d x", ap("d", "d", "x"))
    h = ap(d, d)
    f = lam("z s", ap("s", ap(h, ap("z", S, "z", ap("z", I))), K))
    # Arbitrary input control with an actual two-argument response.
    a = lam("s", ap("s", ap(OMEGA, I), K))
    assert reach(ap(a, S), K, 3) == 3
    assert reach(ap(a, S, "x", ap("x", I)), "x", 5) == 5
    assert reach(ap(f, "z"), lam("s", ap("s", ap(h, ap("z", S, "z", ap("z", I))), K)), 1) == 1
    # The head states of the rigid part cycle and are invisible below it.
    r = ap(h, "x")
    assert paths(r, "x") == paths(head(r), "x") == ["R"]
    assert head(head(r)) == r
    # Two alternating observations, neither consisting of an empty stack.
    pair = lam("z s", ap("s", ap(h, ap("z", S)), ap(h, ap("z", K))))
    for a, b in ((K, S), (S, K)):
        assert reach(ap(pair, "z", a), ap(h, ap("z", b)), 4) == 4
    return dict(chooser_cost=3, branch_cost=5, two_state_costs=[4, 4])


if __name__ == "__main__":
    print(json.dumps(dict(openings=marked_steps(), erasure=joint(),
                          iteration=moving(), observation=pending(), calls=calls()),
                     indent=2, sort_keys=True))
