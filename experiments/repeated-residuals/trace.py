"""Replay the two controllers and charge the actual residuals of the hard return."""
from itertools import count
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[1]
pr = runpy.run_path(str(root / "key-projection/trace.py"))
lab = pr["old"]["lab"]
(at, plain, label, step, walk, app, lam, need, redex, I, omega, lift, row,
 first, second, head, append, below, over, replay) = (
    pr[k] for k in ("at", "plain", "label", "step", "walk", "app", "lam",
                    "need", "redex", "I", "omega", "lift", "row",
                    "first", "second", "head", "append", "below", "over",
                    "replay"))


def push(d):
    return row(I, d)


def succ(w):
    return lam(1, app(lift(w, 1), lam(1, 1), I))


hard = lam(2, row(app(0, I), app(1, 1, succ(0))))
soft = lam(1, row(app(lam(1, I), I), app(0, 0)))
datum = app(hard, hard, I)
cheap = app(soft, soft)

# Keep all actual argument positions and generator guards. Use I for the
# four inert closed constants (tag, generators, first index), never open a block.
old = app(4, 4, push(3), 2, 1)
field = app(2, I, I, I, 0, I, app(0, old), app(2, I, I, 0, I))
driver = lam(5, app(0, I, field))
data_pos = (0, 0, 1)
old_pos = (0, 1, 0, 1, 1)


def update(t, pos, cost):
    # Stamps from labelled-cut: retain a bracket only for a unit step.
    word, v = t
    if pos:
        i = pos[0]
        return word, v[:i] + (update(v[i], pos[1:], cost),) + v[i+1:]
    (b, (body,)), arg = v
    left, right = ((("R", b),), (("A", b),)) if cost else (b, b)
    return lab["pref"](word + left, lab["sub"](body, lab["pref"](right, arg)))


def value(word, seed):
    return max((seed.get(x, 0) if isinstance(x, int) else 1 + value(x[1], seed)
                for x in word), default=0)


def weighted(t, path, costs, seed):
    peak = max(seed.values(), default=0)
    for chosen, cost in zip(path, costs, strict=True):
        for q in sorted(chosen, key=lambda p: (len(p), p), reverse=True):
            check = plain(step(t, q))
            peak = max(peak, value(at(t, q+(0,))[0], seed)+cost)
            t = update(t, q, cost)
            need(plain(t) == check, "weighted contraction")
    return t, peak


def make(d):
    x = label(app(driver, driver, d, I, omega), count())
    a, b = [], []
    t = x
    for _ in range(4):
        t = append(t, a, head(t))
    for site in ((0, 1), (0, 1, 1)):
        t = append(t, a, head(t, site))
    u = x
    for _ in range(2 if d == datum else 1):
        u = append(u, b, head(u, data_pos))
    u = append(u, b, head(u, data_pos+first))
    if d == datum:
        for _ in range(2):
            u = append(u, b, head(u, data_pos+second+(1, 0)))
    need(plain(at(t, old_pos)) == plain(u) == app(driver, driver, push(d), I, omega),
         "two arms to same controller")
    return x, a, b


def test(d, n):
    x, a, b = make(d)
    # The only unit in either path is its last step.
    costs = [0]*(len(b)-1) + [1]
    # Mark all I roots in the two literal controllers, none in their parameters.
    seed = {at(x, p)[0][0]: 1 for p, w in walk(plain(x))
            if w == I and p[:3] == (0, 0, 0)}
    top, _ = weighted(x, a, [0]*len(a), seed)
    bottom, peak = weighted(x, b, costs, seed)
    target = at(top, old_pos)
    holds = all(value(at(bottom, p)[0], seed) <= value(at(target, p)[0], seed)
                for p, _ in walk(plain(bottom)))
    need(holds == (d == cheap) and peak == 1, "test assignment")
    e, s = [], d
    for k in range(1, n+1):
        e = b + [below(old_pos, c) for c in over(x, e, a)]
        s = push(s)
        tr, pay = weighted(x, e, costs*k, {})
        need(plain(tr) == app(driver, driver, s, I, omega), "repeated endpoint")
        need(pay == (1 if d == cheap else k), "height of original path")
    need(all(below(data_pos, group) and len(group) == 1 for group in e),
         "pure datum path")
    return [below(data_pos, group) for group in e], costs*n, pay


def prepared(n, path, costs):
    # First make n bare cells. Only then prepare the last entry.
    start = label(datum, count())
    t, bare = start, []
    for k in range(n):
        for _ in range(2):
            t = append(t, bare, head(t, second*k))
    cell = second*(n-1) + first
    for _ in range(n):
        t = append(t, bare, head(t, cell))
    guard = app(lam(n-1, I), *([I]*(n-1))) if n > 1 else I
    need(plain(at(t, cell)) == guard, "preparation")
    proj = [below(cell, r) for r in over(start, path, bare)]
    z = label(guard, count())
    for g, c in zip(proj, costs, strict=True):
        if g:
            need(c == 1 and g == {head(z)}, "guard origin")
            z = replay(z, [g])
    need(plain(z) == I, "guard end")
    _, price = weighted(label(guard, count()), proj, costs, {})
    need(price == n-1, "projected price")
    return price


if __name__ == "__main__":
    cases = []
    for n in (1, 2, 3, 5, 8):
        _, _, low = test(cheap, n)
        path, costs, high = test(datum, n)
        cases.append([n, low, high, prepared(n, path, costs)])
    print(json.dumps({"repetitions_balanced_unbalanced_guard": cases,
                      "squares": pr["stats"]["squares"]}))
