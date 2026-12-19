"""Cross-check positive loss and try to refute the proposed last cases."""
import argparse
from collections import Counter
from pathlib import Path

from baseline14 import table
from controls14 import reject
from final14 import checked_power
from last14 import C, R, census, check, decode, forward, other, pending, scheme, tag, unit, ONCE, TWICE
from normal14 import PARTS, develop
from powers14 import loss


def arity_one(f):
    """On closed normal F with two initial binders, check the three shapes."""
    if not R.is_lam(f) or not R.is_lam(f[0]) or R.E.frees(f) or not R.E.normal(f):
        return False

    def go(t):
        if isinstance(t, int):
            return True
        if R.is_app(t):
            return go(t[0]) and go(t[1])
        b, = t
        if not R.is_lam(b) and 0 in R.E.frees(b):
            head, args = R.spine(b)
            if head != 0 or len(args) > 1:
                return False
        return go(b)
    return go(f)


def controls():
    check(arity_one(R.parse('λx y.y (x x)')), 'unary')
    check(not arity_one(R.parse('λx y.y y y')), 'binary')
    check(not arity_one(R.parse('λx y.x y')), 'wrong head')
    check(not arity_one(R.parse('λx.x')), 'no second binder')
    constant = R.parse('λx y.y')
    check(arity_one(constant) and scheme(constant) == '-' and loss(census(constant)) == 1,
          'shape without need')
    check(scheme(R.parse('λx.x')) != '-', 'identity')
    check(forward(0, 1) is None, 'distinct free variables')
    check(forward((((1,),), 0), (1,)) == 1, 'capture avoidance')
    check(forward((((1,),), 0), (0,)) is None, 'captured input')
    reject(lambda: checked_power('L0', 'INF', ('L0', 'INF', '1', 'leftmost')), 'loss on INF')
    reject(lambda: checked_power('LL0', 'ONE', ('LL0', 'ONE', '0', 'limit')), 'miss on ONE')
    reject(lambda: checked_power('LL0', 'ONE', ('L0', 'ONE', '1', 'leftmost')), 'wrong input')


def constant_variant(f):
    """Replace all occurrences of outer x by the second binder y."""
    x, = f
    y, = x

    def change(t, depth):
        if isinstance(t, int):
            return depth if t == depth+1 else t
        return tuple(change(a, depth + (len(t) == 1)) for a in t)
    return ((change(y, 0),),)


def last_checks(results):
    counts = Counter()
    for i, c, f in pending(results):
        g = constant_variant(f)
        check(g != f and R.E.frees(g) == set() and loss(census(g)) == 1, c)
        check(scheme(g) == '-', f'accepted constant {i}')
        if scheme(f) == '-':
            test = unit if i in ONCE or i in TWICE else other
            reject(lambda: test(i, g), f'constant with the old reduction target {i}')
        counts['constant variants rejected'] += 1
        op = census(f)
        seen = tag.bfs(tag.ddp(op), limit=400, cap=220)
        check(all(C.free_in(t, 0) for t in seen), f'lost p {i}')
        counts['D D p reducts'] += len(seen)
        if i in (18, 24, 42):
            check(arity_one(f), i)
            for t in seen:
                for lam in tag.subterms(t):
                    if lam[0] == 'l':
                        h, args = R.spine(tag.to_check(lam[1]))
                        check(h != 0 or len(args) <= 1, f'arity {i}')
            counts['arity'] += 1
        else:
            check(not any(tag.omega_operator(t) for t in seen), f'Omega in flow success {i}')
        t = tag.P
        for n in range(1, 6):
            t = ('a', op, t)
            seen = tag.bfs(t, limit=120, cap=180)
            check(all(C.free_in(s, 0) for s in seen), f'lost w {i} {n}')
            counts['iterate reducts'] += len(seen)
    print('last cases', sorted(counts.items()), flush=True)


def second_loss(f, method):
    """Spine reducer, direct substitution and a free variable set by positions."""
    if method == 'development':
        t = f, 0
        for _ in range(3):
            t = develop.dev(t, cap=4000)[0]
            if not R.E.frees(t):
                return 1
        return
    t = 0
    for k in range(1, 6):
        t = f, t
        for _ in range(400):
            if not R.E.frees(t):
                return k
            s = R.nf_step(t)
            if s is None:
                break
            if develop.size(s) > 4000:
                return
            t = s
        else:
            return


def losses(out):
    names = ['targets'] + [f'{name}-{i:02d}' for name in ('normal', 'direct') for i in range(PARTS)]
    hist = Counter()
    for name in names:
        for c, v, k, method in table(out / f'power-{name}.tsv'):
            if v == 'ONE':
                check(second_loss(decode(c), method) == int(k), f'least power mismatch {c}')
                hist[name.split('-')[0], method] += 1
    print('second loss checks', sorted(hist.items()))


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('out', type=Path)
    ap.add_argument('results', type=Path)
    args = ap.parse_args()
    controls()
    last_checks(args.results)
    losses(args.out)
    print('PASS')
