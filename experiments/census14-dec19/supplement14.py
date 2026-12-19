"""Check the transfers in the auxiliary pipeline and 57 alternative proofs."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path

from baseline14 import R, table
from extra14 import C, D, SELF, paths14
from last14 import forward, parse
from normal14 import PARTS, L, census, check, decode, key, tag
from stress14 import arity_one


def w_test(f):
    """Assume g maps inert inputs to inert, needed outputs and K I to I."""
    if not R.is_lam(f) or not R.is_lam(f[0]):
        return False
    body = f[0][0]
    if not R.is_app(body) or R.spine(body)[0] != 0:
        return False

    def flags(t, d=0):
        # Each True proves I, I and N, or K applied to an inert term.
        if isinstance(t, int):
            return t == d, False, False
        if R.is_lam(t):
            wrapped = 0 not in R.E.frees(t[0]) and flags(t[0], d+1)[0]
            return False, False, wrapped
        ai, an, aw = flags(t[1], d)
        if t[0] == d+1:  # g
            return ai or aw, ai, False
        fi, fn, fw = flags(t[0], d)
        return fi or fw, fn or (fi and an), False

    return flags(body)[1]


def equality(a, b):
    """Positive open beta equality. Compare two reducers on both sides."""
    n = R.normalize(a, 80, 500)
    if n is None or R.normalize(b, 80, 500) != n:
        return False
    return all(C.normalize(census(t), 80, 500) == census(n) for t in (a, b))


def rotation(f, g, p, b):
    return (all(not R.E.frees(t) for t in (f, g, p, b))
            and equality((f, 0), (b, (p, 0)))
            and equality((g, 0), (p, (b, 0))))


def finish(f):
    if not R.is_lam(f) or R.E.frees(f) or not R.E.normal(f):
        return
    kind = R.E.basic(f)
    if kind == 'head':
        d, h, _ = C.spine(census(f))
        check(h == ('v', d-1), key(f))
        return ['head']
    if kind == 'safe':
        t = census(f[0])
        check(C.free_in(t, 0) and C.guard_safe(t, 0), key(f))
        return ['safe']


def chain(f):
    # At most one constant embedding, then at most one rotation.
    prefix = []
    u = R.normalize((f, (1,)), 80, 500)
    if u is not None and R.is_lam(u) and R.E.frees(u[0]) == {1}:
        g = (L.shift(u[0], -1),)
        check(not R.E.frees(g) and equality((f, (1,)), ((g, 1),)), 'K law')
        prefix = [f'K={key(g)}']
        f = g
        if rest := finish(f):
            return prefix + rest
    for _, g, p, b2 in R.E.split(f):
        if 0 in R.E.frees(b2[0][0]):
            continue
        b = (L.shift(b2[0][0], -1),)
        if rotation(f, g, p, b) and (rest := finish(g)):
            return prefix + [f'rotate({key(p)},{key(b)})={key(g)}'] + rest


def template_alternative(f):
    op = census(f)
    if w_test(f):
        check(not tag.flow_check(tag.ddp(op))[0], 'flow')
        return ['W', 'flow']
    check(f == R.parse('λx y.y (x (λz.y) (y (x x)))') and arity_one(f), 'other template')
    g = f, 0
    h = parse('λy.y (y (y A))', A=(g, g))
    check(forward((f, g), h) is not None, 'H')
    a = f, 2
    base = C.head_normalize(census((a, a)), 80, 500)
    check(base is not None and base != C.LOOP and C.spine(base)[:2] == (0, ('v', 2)), 'base')
    return ['triple', 'arity-one']


def self_rotation(f, g):
    """Find a closed P directly among the calls, then check both laws."""
    if not R.is_lam(g) or not R.is_app(g[0]) or R.E.frees(g):
        return False
    b = (g[0][0],)
    for _, s, d in R.E.positions(f[0]):
        if R.is_app(s) and s[0] == d and R.E.frees(s) == {d}:
            p = (L.shift(s, -d),)
            if (not R.E.frees(p) and not R.E.frees(b)
                    and forward((b, (p, 0)), f[0]) is not None
                    and forward((p, (b, 0)), g[0]) is not None):
                return True
    return False


def settled(t):
    h, args = R.spine(t)
    out = []
    for a in args:
        n = R.normalize(a, 200, 300)
        out.append(a if n is None else n)
    return R.rebuild(h, out)


def verify_loop(t):
    """Require both positive paths to the exact prefixes, including operands."""
    witness = D.S.zero_form(census(t), SELF)
    if witness is None:
        return
    h, ys, args, n = witness
    h, ys, args = tag.to_check(h), list(map(tag.to_check, ys)), list(map(tag.to_check, args))
    u = settled(t)
    for _ in range(n):
        u = settled(R.wh_step(u))
    check(u == R.rebuild(h, args), 'bad prefix')
    u = h
    for _ in range(40):
        u = settled(R.wh_step(u))
        if u == R.rebuild(h, ys):
            return ys + args
    raise ValueError('loop mismatch')


def reading(t, d=0, moves=4):
    # Free indices below d are names opened earlier. Index d is the input.
    if verify_loop(L.inst(t, R.OMEGA, d)) is not None:
        w = R.wh_run(L.inst(t, (((0,),),), d), 400, 2000)
        if w[0] == 'whnf' and R.is_lam(w[1]):
            return True
    if not moves:
        return False
    w = R.wh_run(t, 400, 2000)
    if w[0] != 'whnf':
        return False
    if R.is_lam(w[1]):
        return reading(w[1][0], d+1, moves-1)
    h, args = R.spine(w[1])
    return h < d and any(reading(a, d, moves-1) for a in args)


def cycle(body):
    witness = D.V.RT.find(body)
    if witness is None:
        return False
    start, period = witness
    t = tag.to_check(body)
    for _ in range(start):
        t = L.dev(t)
    check(period > 0 and not R.is_lam(t) and R.E.frees(t) == {0}, 'bad cycle start')
    u = t
    for _ in range(period):
        u = L.dev(u)
    check(u == t, 'cycle mismatch')
    return True


def terminal(g, kind):
    check(g[0] == 'l' and not R.E.frees(tag.to_check(g)), 'closed abstraction required')
    if kind == 'INJ':
        return D.V.flow(g) is None
    if kind == 'WIT':
        return D.W.wit(g) is None
    if kind == 'BT':
        return D.B.bt(g) is None
    if kind == 'NEED':
        if not R.E.normal(tag.to_check(g)) or D.B.bt(g, assume_need=True) is not None:
            return False
        proof = paths14.search(D, g)
        return proof is not None and paths14.replay(D, g, proof)
    if kind == 'CYCLE':
        return cycle(g[1])
    check(kind in ('C002', 'ZERO'), kind)
    if D.S.certify_target(g, SELF)[0] != kind:
        return False
    if kind == 'C002':
        _, h = R.head_run(tag.to_check(g), 400, 600)
        return h is not None and R.is_lam(h) and R.E.basic(h) == 'head'
    reads = verify_loop(tag.to_check(g[1]))
    return bool(reads and any(reading(r) for r in reads))


def pipeline(f, kind):
    op = census(f)
    if kind in ('INJ', 'WIT', 'BT', 'NEED') and terminal(op, kind):
        return 'source'
    for g in D.S.targets(op):
        if not self_rotation(f, tag.to_check(g)):
            continue
        for d in range(SELF.vac_depth+1):
            if terminal(g, kind):
                return f'rotate+{d}K'
            if d == SELF.vac_depth:
                break
            nxt = D.V.vac_target(g, SELF)
            if nxt is None:
                break
            # G (K x) ->* K (H.body[x]), with H = nxt.
            goal = (L.shift(tag.to_check(nxt[1]), 1),)
            if forward((tag.to_check(g), (1,)), goal) is None:
                break
            g = nxt
    raise ValueError(f'unchecked transfer on {key(f)} {kind}')


def run(out, dest):
    check(not w_test(R.parse('λx y.y (x (λz.y))')), 'K may erase')
    check(not equality(0, 1), 'free variables')
    identity, constant = R.parse('λx.x'), R.parse('λx y.y')
    check(rotation(identity, identity, identity, identity), 'positive rotation')
    check(not rotation(constant, identity, identity, identity), 'first equation')
    check(not rotation(identity, constant, identity, identity), 'second equation')
    check(not rotation(identity, identity, identity, 1), 'open B')
    check(not equality((constant, (1,)), ((identity, 1),)), 'bad K')
    check(reading(0) and not reading(0, d=1), 'input vs opened name')
    check(verify_loop(R.OMEGA) == [] and verify_loop(identity) is None, 'zero controls')
    check(not cycle(census(R.OMEGA)), 'closed cycle')
    coverage, routes = Counter(), Counter()
    report = []
    for part in range(PARTS):
        for c, v, k, method in table(out / f'power-normal-{part:02d}.tsv'):
            if v == 'ONE':
                check(not w_test(decode(c)), f'W on ONE {c}')
                coverage['ONE controls'] += 1
        for c, v, _, why, temp, replay, other, _ in table(out / f'extra-{part:02d}.tsv'):
            if v != 'INF':
                continue
            if other != '-':
                routes[other, pipeline(decode(c), other)] += 1
                continue
            if temp == 'CERT' and replay == 'PASS-4':
                coverage['template with full replay'] += 1
                continue
            if temp == 'CERT':
                path = template_alternative(decode(c))
            else:
                check(why in ('VCALL', 'K-INCL'), c)
                path = chain(decode(c))
            check(path, c)
            report.append((c, ' '.join(path)))
            coverage[' / '.join(x.split('=')[0].split('(')[0] for x in path)] += 1
        for c, v, reason, _ in table(out / f'direct-{part:02d}.tsv'):
            if reason in ('INJ', 'WIT'):
                f = decode(c)
                check(v == 'INF' and R.is_lam(f) and D.W.wit(census(f)) is None, c)
                coverage['direct WIT on source'] += 1
    check(len(report) == 57 and sum(routes.values()) == 1317, 'unexpected supplement size')
    with dest.open('w') as dst:
        print('prefix', 'steps', sep='\t', file=dst)
        for c, route in sorted(report):
            print(c, route, sep='\t', file=dst)
    print('pipeline', sorted(routes.items()))
    print('supplement', sorted(coverage.items()))


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('out', type=Path)
    ap.add_argument('dest', type=Path)
    args = ap.parse_args()
    run(args.out, args.dest)
