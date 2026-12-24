"""Stress the finite matching bound and the direction of the link price."""
from itertools import product
from random import Random

from algebra import head, parse
from beta import lam, steps
from transversals import identity, numeral

# A tree is a tuple of child trees. Each node has a current input.
# Front expansions and tail expansions can be interleaved arbitrarily.
def readings(tree, incoming=-1, level=0, rng=None):
    n = len(tree)
    for cut in (range(n + 1) if rng is None else [rng.randrange(n + 1)]):
        slots = [2 * level] * cut + [incoming] + [2 * level + 1] * (n - cut)
        children = [readings(t, v, level + 1, rng) for t, v in zip(tree, slots[1:])]
        for rest in product(*children):
            yield (slots[0],) + sum(rest, ())


def forest():
    tree = ()
    total = longest = 0
    rng = Random(151)
    for h in range(5):
        if h < 3:
            rows = sorted(set(readings(tree)))
        else:
            rows = [next(readings(tree, rng=rng)) for _ in range(100)]
        for left, right in product(rows, repeat=2):
            # The first match uses X. First build a path without reusing
            # positions. Then remove loops between equal levels.
            remaining = set(range(len(left)))
            path = []
            pos = left.index(-1)
            while right[pos] != -1:
                remaining.remove(pos)
                level = right[pos] // 2
                path.append(level)
                pos = min(i for i in remaining if left[i] // 2 == level)
            seen = set()
            short = []
            for k in reversed(path):
                if k in seen:
                    while short[-1] != k:
                        seen.remove(short.pop())
                else:
                    seen.add(k)
                    short.append(k)
            assert len(short) <= h and len(short) == len(set(short))
            edges = set(zip([v // 2 for v in left], [v // 2 for v in right]))
            route = [-1] + short[::-1] + [-1]
            assert all(e in edges for e in zip(route, route[1:]))
            assert sorted(v // 2 for v in left) == sorted(v // 2 for v in right)
            longest = max(longest, len(path))
            total += 1
        def wave(t):
            return ((),) + tuple(wave(c) for c in t) + ((),)
        tree = wave(tree)
    print(total, "pairs of readings, longest unshortened path", longest)


def generators(phases):
    names = [f"{v}{i}" for v in ("f", "g") for i in range(phases)]
    env = " ".join(names)
    zero = numeral(0)
    a = f"(λv {env} b.f0 {env} b {zero} (b (v v {env})) (g0 {env} b {zero}))"
    # A fixed numerical program for the control. The right hand template
    # is literal. The left uses a guarded two-step delay instead of a compiler.
    test = f"(t {identity} {identity})"
    m = f"(λx.{test} ({test} (λj k.x) {identity}) {identity})"
    p = f"({test} {m} (λd.d d) {a} {env})"
    q = f"({test} (λd.d d) {a} {env})"
    s = "(λu v.u (t u v))"
    fs, gs = [], []
    for i in range(phases):
        j = (i+1) % phases
        fs.append(f"(λ{env} b t y z.f{i} {env} b t (b {p}) "
                  f"((f{j} {env} b {s} y (g{j} {env} b {s})) z))")
        gs.append(f"(λ{env} b t.(f{j} {env} b {s} (b {q}) "
                  f"(g{j} {env} b {s})) (g{i} {env} b t))")
    args = " ".join(fs + gs)
    for term in [a, *fs, *gs]:
        assert not list(steps(parse(term)))
    def printed(x, i):
        assert x.endswith(env + ")")
        prefix = x[:-len(env)-1]
        return prefix.replace("(t ", "(" + numeral(i) + " ") + args + ")"
    return fs, gs, args, a, lambda i: (printed(p, i), printed(q, i))


def blocks():
    for phases in (1, 2):
        fs, gs, args, a, prints = generators(phases)
        r = f"({a} {a} {args})"
        def layer(i, x):
            t = numeral(i)
            j = i % phases
            return parse(f"λb.{fs[j]} {args} b {t} (b {x}) ({gs[j]} {args} b {t})")
        ref = layer(0, r)
        assert head(parse(r), 2*phases + 1) == ref
        for i in range(4):
            first, second = prints(i)
            price = i + 5 + 2*phases
            assert head(parse(second), price) == ref
            assert head(parse(first), 3*(i+3)+5+2*phases) == ref
            left = head(layer(i, first), 2*phases+2, (0, 1))
            assert left == head(layer(i, second), 2*phases+4, (0,))
            # Change the new back output to S on the charged arm.
            # The uncharged arm starts with that same S.
            path = (0, 1, 0, 0, 1, 1)
            s = f"(λb.{fs[0]} {args} b {numeral(0)} (b {r}) ({gs[0]} {args} b {numeral(0)}))"
            other = head(layer(i, s), 2*phases+4, (0,))
            assert head(left, price, path) == other
    print("8 links, 2 and 4 generators, normal A, reference and both prints")


def delays():
    for phases in (1, 2):
        _, _, args, a, _ = generators(phases)
        for n in range(1, 10):
            delta = "(λd.d d)"
            slow = "(λ" + " ".join("x" + str(j) for j in range(n)) + "." + delta + ")"
            u = parse(slow + (" " + identity) * n + " " + a + " " + args)
            for _ in range(n):
                opts = list(steps(u))
                assert len(opts) == 1 and not lam(u)
                u = head(u, 1)
                assert u == opts[0][1]
            assert u == parse(f"{delta} {a} {args}")
    print("18 forced delays, both reducers")


if __name__ == "__main__":
    blocks()
    delays()
    forest()
