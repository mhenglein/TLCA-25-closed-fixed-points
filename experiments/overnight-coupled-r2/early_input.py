"""Finite lambda and table controls for §§30–31. Use python3 -B.

The labels use the small constant print K. We test exact syntax, not
the general predicate D or the actual proof enumerator.
"""
from itertools import product

from check import (ap, counts, fields, fst, i, ident, k, k2, lam, normal, parse,
                   snd, spine, step, wh)
from shared_gate import enter, generators, label, variant, verify


def wraps(t):
    # Get the stage name and the (unevaluated) printed argument.
    for _ in range(5):
        assert lam(t)
        t = t[0]
    op, args = spine(t)
    assert op == 4 and len(args) == 5
    return args[3]


def stage_checks():
    d = step(ap(variant(), i))
    charged = ap(step(ap(d, d)), i)
    later = step(charged)
    assert lam(later) and not lam(charged)
    normal_gens = []
    for side in (fst, snd):
        left = parse(f"λx.{label(ident, 'x', side)}")
        lab = step(ap(left, charged))
        body = step(lab[0])
        f, parts = spine(body)
        assert len(parts) == 5 and parts[3] == (0, charged)
        assert f == parts[0] and normal(f)
        normal_gens.append(f)

        # The first generator can duplicate its fourth argument before
        # it becomes the wrapper of the child stage. The extra copy dies.
        template, _ = generators(side)
        assert template.count(" y (g") == 1
        changed = template.replace(" y (g", " ((λb.y) (y y)) (g")
        first = parse(f"λa.{changed}")[0]
        fake = ap(first, *parts)
        small = enter(body, 5)
        large = enter(fake, 5)
        assert small != large
        for endpoint in (small, large):
            child, old = spine(endpoint)[1][-1]
            assert old == parts[-1]
            prefix, children = spine(child)
            assert prefix == f
            wrapper = children[3]
            if endpoint == large:
                assert wrapper[1] == ap(parts[3], parts[3])
                wrapper = step(wrapper)
            assert wrapper == parts[3] and wrapper[1] == charged
            # Doing work before the stage comparison can lose D_0.
            assert (0, step(wrapper[1])) == (0, later)
            counts["early wrappers"] += 1
        # A separate test of the old tail. Changing the front of a
        # second stage must not change the live item in its old suffix.
        item = spine(small)[1][-1][0]
        for x in (i, k2):
            start = ap(f, *parts[:3], ap(0, x), ap(item, parts[-1]))
            after = enter(start, 5)
            assert after[1][1] == start[1]
            assert spine(after[1][1][0])[1][3] == (0, charged)
            counts["old suffixes"] += 1

        # A receiver forwarding its input works even without eta.
        forwarded = parse("λa z.a z")[0]
        wrong = parse(f"λa z.a {fst}")[0]
        assert forwarded != 0
        for q in (0, forwarded, wrong):
            exposed = enter(ap(lab, q), 2)
            supplied, args = spine(exposed)
            assert supplied == args[0]
            wrapper = wraps(supplied)
            if q != 0:
                wrapper = step(wrapper)
            assert (wrapper == wraps(f)) == (q != wrong)
            assert (wrapper[1] == k) == (q == wrong)
            assert (args[3] if q == 0 else step(args[3])) == (
                0, k if q == wrong else charged)
            counts["receiver cases"] += 1
        # The constant receiver fools a test only at an actual print.
        t = wraps(f)[1]
        assert normal(t) and spine(t)[0] == 2
        assert t != k and wh(spine(enter(body, 5))[1][3][1]) == k
        counts["false closed tests"] += 1
    assert normal_gens[0] != normal_gens[1]


def table_checks():
    # 0 = S, 1 = P. Only test the implications used by the path proof.
    for m in (1, 2, 3):
        xs = list(product((0, 1), repeat=m))
        partial, total = set(), set()
        for ys in product((0, 1), repeat=len(xs)):
            if len(set(ys)) == 1:
                partial.add(ys)
                total.add(ys)
                continue
            table = dict(zip(xs, ys))
            for j in range(m):
                # A path from one tuple fixes this entire face.
                if any(x[j] and not table[x] for x in xs):
                    continue
                partial.add(ys)
                # If a 1 also occurs on the opposite face, a sibling
                # would need to drop from 1 to 0 on raising just j.
                if not any(not x[j] and table[x] for x in xs):
                    total.add(ys)
            counts["nonconstant tables"] += 1
        expected = {tuple(x[j] for x in xs) for j in range(m)}
        expected.update({(c,) * len(xs) for c in (0, 1)})
        assert total == expected
        counts["surviving tables"] += len(total)
        if m == 2:
            disjunction = (0, 1, 1, 1)
            assert disjunction in partial - total
            counts["switch controls"] += 1


if __name__ == "__main__":
    verify()
    stage_checks()
    table_checks()
    print("PASS", dict(sorted(counts.items())))
