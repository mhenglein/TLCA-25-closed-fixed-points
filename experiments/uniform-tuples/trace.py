"""Closed joins with unlike marks, and the finite proposal schedule."""
from collections import Counter
from itertools import permutations, product
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
lex = runpy.run_path(str(root / "experiments/exit-diamond/trace.py"))
machine, chain = (lex[k] for k in ("machine", "chain"))
one, app, lam, need, walk, omega, I, K = (
    lex["engine"][k] for k in ("one", "app", "lam", "need", "walk", "omega", "I", "K"))
stats = Counter()


def put(t, h, x, depth=0):
    if isinstance(t, int):
        if t < depth:
            return t
        return (h, x)[t-depth]
    return tuple(put(c, h, x, depth + (len(t) == 1)) for c in t)


def step(t, pos=()):
    stats["contractions"] += 1
    return one(t, pos)


def depth(t):
    return max(sum(path) for path, _ in walk(t))


def joins():
    # L z = f^d z. Wrap L as a pending operator without changing its action.
    # The left reading keeps the terminal as x after changing its contents.
    # The right reading emits d extra f's at exactly that position.
    for h, d, m, wrap in product((omega, app(omega, I), app(omega, K)),
                                 range(1, 5), range(1, 13), range(3)):
        l = lam(1, chain(d, 0, 1))
        half = lam(2, chain(d, app(1, 1, 0), h))
        t = app(half, half, I)
        t1 = step(step(t, (0,)))
        need(t1 == chain(d, t, h), "closed first period")
        for _ in range(wrap):
            l = app(I, l)
        p = chain(m, 1, l)
        closed = put(p, h, t)
        lo, hi = p, p
        u, v = closed, closed
        bot = (1,)*(m-1)
        for i in [1]*wrap+[0]:
            a, b = (0,)*i, bot+(0,)*i
            lo, hi = step(lo, a), step(hi, b)
            u, v = step(u, a), step(v, b)
        pos = (1,)*(d+m-1)
        raw = step(step(u, pos+(0,)), pos)
        need(raw == chain(d, v, h), "common endpoint")
        need(raw == put(lo, h, t1), "first restoration")
        hi = chain(d, hi)
        need(raw == put(hi, h, t), "second restoration")
        k, path, intervals = machine(lo)
        j, longer, spans = machine(hi)
        need(j == k+d and k == m*d, "lengths")
        need(longer[:len(path)] == path, "lexical paths")
        need(spans[:len(intervals)] == intervals, "prefix of intervals")
        last = 0
        for i, end in intervals:
            need(i == last and 0 <= end-i <= d, "width")
            last = end
        need(last == k, "sum")
        rest = raw
        for _ in range(d):
            need(rest[0] == h, "prefix")
            rest = rest[1]
        need(k <= d*(1+depth(rest)) <= d*depth(raw), "bounds")
        stats["joins"] += 1
        stats["raw depth alone fails"] += int(k > depth(raw))
        stats["intervals wider than one"] += sum(j-i > 1 for i, j in intervals)


def menus():
    # -2 no event, -1 high, j bad at guard j. A permutation gives priority
    # for simultaneous reports. Each charged position can cause only one move.
    for r in range(5):
        for event in product(range(-2, r+1), repeat=r):
            for order in permutations(range(r)):
                seen, omitted = set(), set()
                for j in range(r+1):
                    move = next((i for i in order
                                 if i not in omitted and event[i] in (-1, j)), None)
                    if move is None:
                        break
                    need(move not in seen, "repeated charge")
                    seen.add(move)
                    if event[move] == -1:
                        omitted.add(move)
                else:
                    raise AssertionError("ran out of proposals")
                need(omitted == {i for i in range(r) if event[i] == -1},
                     "wrong high set")
                need(j not in event, "bad guard")
                stats["menu orders"] += 1
                stats["used all proposals"] += int(j == r)


if __name__ == "__main__":
    joins()
    menus()
    print(json.dumps(stats, sort_keys=True, indent=2))
