"""Try a closed factorization F = A after B and rotate to B after A."""
from itertools import permutations
from pathlib import Path
import csv
import runpy

rows = list(csv.reader(Path('results/size15-transfer/two-calls.tsv').read_text().splitlines(), delimiter='\t'))[1:]


def parse(s):
    it = iter(s)
    def term():
        op = next(it)
        if op == 'A':
            return (term(), term())
        if op == 'L':
            return (term(),)
        return int(op, 16)
    t = term()
    assert next(it, None) is None
    return t


def uses(t, i=0):
    if type(t) is int:
        return int(t == i)
    return sum(uses(a, i + (len(t) == 1)) for a in t)


def safe(t, i=0):
    if type(t) is int:
        return True
    if len(t) == 1:
        return (uses(t[0]) or uses(t[0], i+1)) and safe(t[0], i+1)
    return all(safe(a, i) for a in t)


def head(t, i=0):
    if type(t) is int:
        return '.base' if t == i else None
    proof = head(t[0], i + (len(t) == 1))
    if proof:
        return '(.%s %s)' % ('lam' if len(t) == 1 else 'app', proof)


def map_vars(t, transform, d=0):
    if type(t) is int:
        return t if t < d else transform(t - d, d)
    return tuple(map_vars(a, transform, d + (len(t) == 1)) for a in t)


def dev(t):
    if type(t) is int:
        return t
    if len(t) == 1:
        return (dev(t[0]),)
    f, a = t
    if type(f) is tuple and len(f) == 1:
        v = dev(a)
        def plug(i, d):
            if i:
                return i - 1 + d
            return map_vars(v, lambda j, k: j + k + d)
        return map_vars(dev(f[0]), plug)
    return dev(f), dev(a)


def cuts(t, n, k=0):
    """Choose one subtree containing all n calls. Abstract selected local names."""
    if type(t) is int or uses(t, k) != n:
        return
    for i, sub in enumerate(t):
        for a, b in cuts(sub, n, k + (len(t) == 1)):
            yield t[:i] + (a,) + t[i+1:], b
    if k > 3:
        return
    for width in range(k+1):
        for order in permutations(range(k), width):
            if any(uses(t, i) and i not in order for i in range(k)):
                continue
            def abstract(i, d):
                return d + (width if i == k else order.index(i))
            b = map_vars(t, abstract)
            a = k
            for i in reversed(order):
                a = (a, i)
                b = (b,)
            if a != 0:
                yield a, b


def size(t):
    return 1 if type(t) is int else 1 + sum(size(a) for a in t)


def trace(t):
    for i in range(16):
        yield i, t
        u = dev(t)
        if u == t or size(u) > 256:
            break
        t = u


def options(t):
    for a, b in cuts(t[0], uses(t[0])):
        x = ((a,), b),
        m = next((i for i, r in trace(x) if r == t), None)
        if m is None:
            continue
        for n, g in trace((((b,), a),)):
            yield ((a,), (b,), g, m, n)


def supply(g):
    if head(g[0]):
        return 'head'
    if uses(g[0]) and safe(g[0]):
        return 'safe'


def search(t):
    good = [o for o in options(t) if supply(o[2])]
    if good:
        return min(good, key=lambda o: size(o[2]) + o[3] + o[4])


def lean(t):
    if type(t) is int:
        return '(var ' + '(some ' * t + 'none' + ')' * t + ')'
    if len(t) == 1:
        return '(lam ' + lean(t[0]) + ')'
    return '(app ' + lean(t[0]) + ' ' + lean(t[1]) + ')'


def prefix(t):
    if type(t) is int:
        return format(t, 'x')
    return ('L' if len(t) == 1 else 'A') + ''.join(prefix(a) for a in t)


def certificates():
    lines = ['row\tprefix\tNEED\tcriterion\tA\tB\tG\tforward_rounds\treverse_rounds']
    src = ''
    for i, (code, need, txt) in enumerate(rows, 1):
        f = parse(code)
        assert uses(f[0]) == 2
        result = search(f)
        if not result:
            continue
        a, b, g, m, n = result
        # The Lean composition already substitutes the argument once.
        # Both factors are normal, so this consumes the first development.
        assert m >= 1 and n >= 1 and dev(a) == a and dev(b) == b
        lines.append('\t'.join([str(i), code, need, supply(g), prefix(a), prefix(b),
                                prefix(g), str(m-1), str(n-1)]))
        proof = ('exact Head.firstArgument .refl ' + head(g[0]) if head(g[0])
                 else 'apply Guard.infinite <;> simp [Guard.Safe, Relevant.Uses]')
        src += f"""
-- {txt}  /  {code}
namespace Row{i:02}
def F : Closed := {lean(f)}
def A : Cycles.Body := {lean(a[0])}
def B : Cycles.Body := {lean(b[0])}
def G : Closed := {lean(g)}
theorem supply : Infinite G := by
  unfold G
  {proof}
theorem result : Infinite F := by
  exact rotate A B {m-1} {n-1} (F := F) (G := G) rfl rfl supply
end Row{i:02}
"""
    return '\n'.join(lines) + '\n', src


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    table, body = certificates()
    assert len(rows) == 50 and len(table.splitlines()) == 25
    # Cross-check actual Lean definitions using the separate named-term reader.
    check = runpy.run_path('experiments/size15-transfer/check.py')
    assert not search(parse('LLA00'))  # erased x
    assert not supply(parse('LL0'))    # constant result
    assert Path('results/size15-transfer/pairs.tsv').read_text() == table
    module = Path('formal/FrontierResearch/Size15Audit/Pairs.lean').read_text()
    assert module.split('-- Checked rows follow.\n', 1)[1] == body + 'end FrontierResearch.Size15Audit.Pairs\n'
    terms = [check['from_lean'](line.split(' := ')[1])
             for line in module.splitlines() if line.startswith('def F : Closed := ')]
    selected = list(csv.DictReader(table.splitlines(), delimiter='\t'))
    assert terms == [check['from_names'](rows[int(r['row']) - 1][2]) for r in selected]
    assert len(set(terms)) == 24 and not set(terms).intersection(r[0] for r in check['picked'])
    print('PASS. Reconstructed all 24 witness rows. Other rows remain unknown.')
