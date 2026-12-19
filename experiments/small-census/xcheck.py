"""Compare census verdicts with the independent generator and simple tests of
experiments/operator-audit/check.py: constant, first head, Guard.Safe, active
arguments and erasure at powers 1 to 3 (notes/small-census.md §7).

Usage: python3 experiments/small-census/xcheck.py VERDICTS.tsv ...
Each file comes from census.py --verdicts. Exit status 1 on any disagreement.

       python3 experiments/small-census/xcheck.py --frontier N
prints the operators of size N that those tests leave open, with the census
certificate of each (frontier-11.txt is the output for N = 11).
"""
import importlib.util
import pathlib
import sys
from collections import Counter, defaultdict

HERE = pathlib.Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location(
    'operator_audit', HERE.parent / 'operator-audit' / 'check.py')
audit = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(audit)

NAMES = 'xyzuvwabcdefghijklmnopqrst'  # binder names used by census.py show()


def show(t, depth=0):
    """Print an audit term (binders, head level, arguments) as census.py does."""
    lams, head, args = t
    n = depth + lams
    pre = ('λ' + ' '.join(NAMES[i] for i in range(depth, n)) + '.') if lams else ''

    def arg(a):
        s = show(a, n)
        return '(' + s + ')' if a[0] or a[2] else s
    return pre + ' '.join([NAMES[head], *map(arg, args)])


def audit_verdict(t):
    tag = audit.simple(t)
    if tag != '?':
        return ('ONE' if tag == 'constant' else 'INF'), tag
    f = audit.as_indices(t)
    u, v = 0, (0,)
    for k in range(1, 4):
        u, v = (f, u), (f, v)
        if audit.meet(u, v):
            return 'ONE', f'erase{k}'
    return None, '?'


HAND = {
    'λx y.y (x (λz u.y z))': 'hand: notes/small-census.md §4, nf(Fⁿ z) contains z for every n',
    'λx y.y (x (λz.y (λu.z)))': 'hand: notes/small-census.md §4, nf(Fⁿ z) contains z for every n',
}


def frontier(n):
    import argparse
    sys.path.insert(0, str(HERE))
    import census
    cfg = argparse.Namespace(proposed=True, iters=6, fuel=400, cap=400, hfuel=400, depth=3)
    candidates = [X for m in range(1, 9) for X in census.normals(m, 0)]
    ops = {census.show(F): F for F in census.normals(n, 0)}
    print('# Closed normal operators of size %d that the simple tests of reviews/operator-audit.md' % n)
    print('# (constant, first head, Guard.Safe, active arguments, erasure by F, F^2 or F^3) leave open.')
    print('# Columns: operator, count (INF = infinitely many fixed classes), certificate.')
    print('# Certificates are defined in notes/small-census.md; the bracket names the certificate of the')
    print('# target operator. Regenerate with experiments/small-census/xcheck.py --frontier %d.' % n)
    for t in audit.normal(n, 0):
        if audit_verdict(t)[0] is not None:
            continue
        s = show(t)
        status, certs, _, _ = census.certify(ops[s], candidates, cfg)
        if status == 'UNSETTLED' and s in HAND:
            status, why = 'INF', HAND[s]
        else:
            why = certs[0][1] if certs else '-'
        print(f'{s}\t{status}\t{why}')
    return 0


def main(paths):
    census = defaultdict(dict)
    for p in paths:
        with open(p, encoding='utf-8') as fh:
            for line in fh:
                n, status, cert, term = line.rstrip('\n').split('\t')
                census[int(n)][term] = (status, cert)
    disagreements = 0
    for n in sorted(census):
        ops = audit.normal(n, 0)
        if len(ops) != len(census[n]):
            raise SystemExit(f'size {n}: {len(ops)} operators but {len(census[n])} verdicts')
        agree, left = Counter(), Counter()
        for t in ops:
            status, cert = census[n][show(t)]
            verdict, tag = audit_verdict(t)
            if verdict is None:
                left[f'{status} {cert}'] += 1
            elif verdict == status:
                agree[verdict] += 1
            else:
                disagreements += 1
                print('DISAGREE', n, show(t), status, cert, tag)
        print(f'size {n}: {len(ops)} operators, agree {dict(agree)}, '
              f'open in the audit tests {dict(sorted(left.items()))}')
    print('PASS' if not disagreements else f'FAIL {disagreements} disagreements')
    return 1 if disagreements else 0


if __name__ == '__main__':
    if sys.argv[1:2] == ['--frontier']:
        sys.exit(frontier(int(sys.argv[2])))
    sys.exit(main(sys.argv[1:]))
