"""Two β implementations check guard recovery, projection and tagged unfolding."""
from itertools import product
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
base = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, I, K, O, check, one, head, bits = (
    base[k] for k in ("app", "lam", "I", "K", "omega", "need", "one", "head", "bits"))
lift = base["old"]["lift"]

D = lam(6, O)
loop = lam(2, app(1, 1, 0))


def arg(i, t):
    return lam(1, app(0, D, bits[i], lift(t, 1)))


def half(i, t):
    return lam(1, app(0, arg(i, lift(t, 1)), app(0, 0)))


def payload(u):
    # The right half of a pending application, including both intervening binders.
    return u[1][0][0][1][0][1]


def compose(word, t, bottom):
    if bottom:
        t = app(loop, loop, t)
    for i in reversed(word):
        p = half(i, t)
        t = app(p, p)
    return t


def tagged(word, t, bottom):
    w = lam(2, compose(word, app(1, 1, 0), bottom))
    tag = app(O, t) if word else lam(1, t)
    y = app(w, w, tag)
    u = head(y, 1)
    check(u[1] == tag and head(u, 1) == compose(word, y, bottom), "tag or unfolding")
    if bottom:
        q = app(loop, loop, y)
        check(head(q, 1)[1] == y and head(q, 2) == q, "two stops")


def guard(i, s, j, t):
    p, q = half(i, s), half(j, t)
    a, b = arg(i, s), arg(j, t)
    u = one(app(p, q), ())
    check(u == app(q, a, app(q, q)), "pending root")
    check(head(app(a, b), 2) == app(D, D, bits[j], t, bits[i], s), "guard arguments")
    check(head(app(a, b), 7) == lam(1, O), "constant")
    check(head(app(q, a), 9) == O, "operator")
    check(payload(u[1]) == t, "restored payload")


def delay(t, n):
    for _ in range(n):
        t = app(I, t)
    return t


def schedule(i, choices):
    # In each round choose independently whether to reduce s on either side
    # before contracting the root, or leave the root. Only old redexes fire.
    a = app(O, I)
    s = delay(a, len(choices))
    p = half(i, s)
    u, path, moves = app(p, p), (), 0
    for mask in choices:
        for side in (0, 1):
            if mask & (1 << side):
                u = one(u, path + (side, 0, 0, 1, 0, 1))
        if mask & 2:
            s = one(s, ())
            moves += 1
        if mask & 4:
            u = one(u, path)
            path += (1,)
        pending = u
        for k in path:
            pending = pending[k]
        check(payload(pending) == s, "right projection")
    check(s == delay(a, len(choices) - moves), "source budget")
    return moves


def tests():
    labels = (I, K, O, app(O, K))
    guards = tags = words = 0
    for i, s, j, t in product(range(2), labels, range(2), labels):
        guard(i, s, j, t)
        guards += 1
    for n in range(5):
        for word in product(range(2), repeat=n):
            words += 1
            for bottom, t in product((False, True), labels):
                if not bottom and not word:
                    continue
                tagged(word, t, bottom)
                tags += 1
                u = compose(word, t, bottom)
                for i in word:
                    check(u[1][0][0][1][0][0][1] == bits[i], "bit")
                    u = payload(u)
                check(u == (app(loop, loop, t) if bottom else t), "bottom")
    histogram = [0] * 4
    for i, choices in product(range(2), product(range(8), repeat=3)):
        histogram[schedule(i, choices)] += 1
    return {"guard_pairs": guards, "words_including_empty": words, "tagged": tags,
            "rounds": 3, "schedules_by_right_moves": histogram}


if __name__ == "__main__":
    data = tests()
    fixture = root / "results/one-zero-anchor/trace.json"
    check(data == json.loads(fixture.read_text()), "fixture mismatch")
    print(json.dumps(data, sort_keys=True))
