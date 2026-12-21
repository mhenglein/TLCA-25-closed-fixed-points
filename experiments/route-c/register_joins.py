"""Beta residuals for a delayed two-register observation. No list oracle."""
from beta import parse
from copy_patterns import (fire, get, left, project, replay, right,
                           singles)
import reference

I = parse('λu.u')
D = parse('λd k.k ((λu.u) (λu.u)) (λt.t (d d) (d d))')
B = (D, D)
# C p q discards q and duplicates p under binders.
C = parse('λp q k.k ((λu.u) (λu.u)) (λt.t p p)')
first, second = right+left, right+right
root = singles(())
open_c = singles((0,), ())
tag = singles(left)
base = replay(B, root + tag)


def checked(t, path):
    """Check each contraction with independent fresh names."""
    for group in path:
        for p in sorted(group, key=len, reverse=True):
            names, _ = reference._named(t, [], 0)
            result = reference._debruijn(reference._contract(names, p), [])
            t = fire(t, p)
            assert t == result
    return t


def lift(p, path):
    return [{p+q for q in group} for group in path]


def merge(a, b):
    return [(a[i] if i < len(a) else set()) | (b[i] if i < len(b) else set())
            for i in range(max(len(a), len(b)))]


def pair_paths(a, b):
    return merge(lift((0, 1), a), lift((1,), b))


def run(extra):
    # Update (p,q) -> (q, C p q). Gamma also works inside C's copies.
    gamma = open_c + tag + extra
    delta = root + tag + extra
    start = ((C, B), B)
    assert checked(start, gamma) == checked(B, delta)
    paths = [([], [])]
    seen = []
    for i in range(11):
        a, b = paths[-1]
        p, q = replay(B, a), replay(B, b)
        seen.append((p, q))
        if i >= 2:
            # Project the same gamma over the entire previous register path.
            # Once for the second coordinate, then hold for one further turn.
            for j, target in [(i-1, q), (i-2, p)]:
                src = ((C, seen[j][0]), seen[j][1])
                across = pair_paths(*paths[j])
                short = project(start, gamma, across)
                assert len(short) <= len(gamma)
                assert replay(src, short) == target
                if i <= 5:
                    assert checked(src, short) == target
        if i == 10:
            break
        ab = pair_paths(a, b)
        residual = project(start, ab, gamma)
        # The discarded input has no contribution.
        assert residual == project(start, pair_paths(a, []), gamma)
        paths.append((b, delta + residual))
    assert seen[0] == (B, B) and seen[1][0] == B
    assert seen[1][1] == seen[2][0]
    assert all(get(p, left) == I for p, _ in seen[2:])
    if not extra:
        assert all(get(p, first) == get(p, second) for p, _ in seen[2:])
    assert len(paths[-1][0]) > len(gamma)
    print(len(gamma), "source rounds per update,", len(paths[-1][0]),
          "accumulated observation rounds, 18 opposite paths checked")


def necessity():
    # A single update can still observe arbitrary q.
    p = parse('λx.x x')
    for term in [B, I, (p, p), base]:
        assert checked(((C, B), term), open_c) == replay(B, root)
    assert len({B, I, (p, p), base}) == 4
    # A finite list can expose one more serial step at each shift.
    # Compare literal entry paths before and after dropping the first entry.
    chain = [I]
    for _ in range(10):
        chain.append((chain[-1], I))
    for n in range(1, len(chain)):
        assert checked(chain[n], singles((0,)*(n-1))) == chain[n-1]
    paths = [[] for _ in chain]
    for j in range(11):
        assert [replay(chain[n], paths[n]) for n in range(11)] == [
            chain[max(n-j, 0)] for n in range(11)]
        paths = [[]] + [singles((0,)*(n-1)) + paths[n-1] for n in range(1, 11)]
    print("four unrestricted first outputs, ten serial steps")


def overlap():
    # U_0 releases in parallel with the first paid step of a separate front.
    from saving import BACK, GOOD
    from spine_growth import I as ident, K, O, num
    back = parse(f'{num(0)} {ident} {BACK} {num(0)} {K}')
    so = parse(O)
    neutral = parse('λx y s.s x y')
    count = 0
    for k in range(1, 13):
        front = parse(f'{num(k)} {ident} {GOOD} {num(k)} {K}')
        pair = ((neutral, back), front)
        # Supply both numerals, then select the old I I redexes together.
        u, v = (0, 1), (1,)
        head = (0, 0, 0)
        pair = checked(pair, [{u+head, v+head}])
        assert get(pair, u+head) == get(pair, v+head+(0,)*k) == (I, I)
        pair = checked(pair, [{u+head, v+head+(0,)*k}])
        # I C N K -> C N K -> K D I R -> D R -> R I (R I) -> Ω
        pair = checked(pair, lift(u, singles((0, 0), (0,), (), (0, 0), (0,), (),
                                            (0,), (1,), (0, 0, 0), (1, 0, 0))))
        assert get(pair, u) == so
        for g in range(1, k+2):
            expected = parse(ident + (' '+ident)*(k+1-g) + f' {GOOD} {num(k)} {K}')
            assert get(pair, v) == expected
            if g <= k:
                pair = checked(pair, singles(v+head+(0,)*(k-g)))
            count += 1
    print(count, 'overlapping back and front prefixes')


if __name__ == '__main__':
    necessity()
    run([])
    run(singles(first, first+left))
    run([{first, second}, {first+left, second+left}])
    overlap()
