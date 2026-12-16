"""Stored labels with a shared tail constructor. Small fields, no list printer."""
from itertools import count
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parents[2]
cut = runpy.run_path(str(root / "experiments/labelled-cut/trace.py"))
probe = cut["probe"]
label, plain, at, step, depth, app, lam, I, K, omega, need = (
    cut[k] for k in ("label", "plain", "at", "step", "depth", "app", "lam", "I",
                     "K", "omega", "need"))
lift = probe["old"]["lift"]
contractions = 0


def pack(*xs):
    return (app(0, *(lift(x, 1) for x in xs)),)


def field(x):
    return pack(x)


def body(x):
    return pack(field(x), field(x))


def slot(n, i):
    return (0,) + (0,)*(n-i-1) + (1,)


def push(w):
    return pack(body(omega), body(K), w)


g = lam(2, pack(app(0, omega), app(0, K), app(1, 1, 0)))
b = (body(0),)
tail = app(g, g, b)
r = lam(2, body(app(1, 1, push(0))))
fst, snd, rest = (slot(3, j) for j in range(3))
left, right = slot(2, 0), slot(2, 1)
old = fst + left


def fire(t, p):
    global contractions
    contractions += 1
    return step(t, p)


def host(n):
    w = tail
    for _ in range(n+1):
        w = push(w)
    return label(app(r, r, w), count())


def expand(t, p):
    t = fire(fire(t, p+(0,)), p)
    t = fire(fire(t, p+fst), p+snd)
    need(plain(at(t, p)) == push(tail), "wrong expansion")
    return t


def names(t, p):
    return set().union(*(depth(at(t, p[:j])[0]) for j in range(len(p)+1)))


def mark(t, p):
    return at(t, p)[0][-1]


def compare(i, j, h):
    early, late = host(i), host(j)
    early_bit = mark(early, (1,) + rest*i + old)
    late_bit = mark(late, (1,) + rest*j + old)
    source = mark(early, (1,) + rest*(i+1) + (1, 0) + left)
    for k in range(i+1, j+1):
        early = expand(early, (1,) + rest*k)
    need(plain(early) == plain(late), "unmarked endpoints")
    for turn in range(h+1):
        # Select a payload on each side. Work at open local names.
        k = 1 if turn % 2 else 0
        if turn:
            p = (right if k else left) + (0, 1)
            early = at(fire(fire(early, (0,)), ()), p)
            late = at(fire(fire(late, (0,)), ()), p)
            need(plain(early) == plain(late) == plain(host(j+turn)), "host split")
        a = (1,) + rest*(i+turn) + old
        z = (1,) + rest*(j+turn)
        need(early_bit == mark(early, a), "lost old label")
        need(late_bit == mark(late, z+old), "lost later label")
        need(early_bit not in names(early, z+old), "false cover")
        need(late_bit not in names(late, a), "false inverse cover")
        need(source == mark(early, z+old) == mark(early, z+snd+left),
             "tail binder not shared")


def specialize():
    # d and c are distinct free names. A suspended field receives d c late.
    future = app(0, 1)
    late = fire(label(app((field(0),), future), count()), ())
    need(plain(late) == field(future), "late supply")
    need(plain(late) != field(1), "rigid old key")


def two_slots(z):
    # Constant index and the same constant print in both orientations.
    g = lam(3, app(2, 2, 1, 0, app(3, I), app(1, 2, 1, 0), app(1, 2, 1, 0)))
    f = lam(5, app(4, 4, 3, 2, app(5, I),
                   app(4, 4, 3, 2, 1, app(3, 4, 3, 2), 0)))
    terminal = app(g, f, g, I)

    def stage(x, t):
        return app(f, f, g, I, app(0, x), t)

    def two(x, y):
        return stage(x, app(stage(y, terminal), terminal))

    orig = label(stage(z, terminal), count())
    number = mark(orig, (0, 1, 1))
    front = back = orig
    for n in reversed(range(5)):
        front = fire(front, (0,)*n)
    for n in reversed(range(3)):
        back = fire(back, (1,)+(0,)*n)
    need(plain(front) == two(I, z) and mark(front, (1, 0, 0, 1, 1)) == number,
         "child continuation")
    need(plain(back) == two(z, I) and mark(back, (0, 1, 1)) == number,
         "front exit")


def main():
    specialize()
    for z in (K, omega, 1):
        two_slots(z)
    cases = 0
    for j in range(1, 6):
        for i in range(j):
            compare(i, j, 4)
            cases += 1
    print(json.dumps(dict(contractions=contractions, pairs=cases, comparisons=cases*5,
                          late_supply=True, orientations=6), sort_keys=True))


if __name__ == "__main__":
    main()
