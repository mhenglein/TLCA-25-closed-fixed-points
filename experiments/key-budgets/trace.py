"""Controls on developing annotated gates and on two readings of one forest."""
from collections import Counter
from itertools import count, product
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parents[2]
gate = runpy.run_path(str(root / "experiments/key-feedback/trace.py"))
lab = gate["lab"]
app, lam, I, K, omega, redex, one, walk, need = (
    lab["probe"][k] for k in ("app", "lam", "I", "K", "omega", "redex",
                              "one", "walk", "need"))
label, plain, at = (lab[k] for k in ("label", "plain", "at"))
stats = Counter()


# Ordered words of natural numbers. Reading each letter at its own value
# and adding 1 at each contraction gives the additive convention.
def contract(t, p):
    w, v = t
    if p:
        i = p[0]
        return w, v[:i]+(contract(v[i], p[1:]),)+v[i+1:]
    (b, (body,)), arg = v
    return lab["pref"](w+b+(1,), lab["sub"](body, arg))


def fire(t, p):
    u = contract(t, p)
    need(plain(u) == one(plain(t), p), "two ordinary substitutions")
    stats["contractions"] += 1
    return u


def rounds(t):
    positions = [p for p, x in walk(plain(t)) if redex(x)]
    need(len(positions) <= 9, "round limit")
    out = set()
    for chosen in product((0, 1), repeat=len(positions)):
        u = t
        for p, keep in reversed(list(zip(positions, chosen))):
            if keep:
                u = fire(u, p)
        out.add(u)
    return out


def star(t):
    pos = [p for p, x in walk(plain(t)) if redex(x)]
    for p in reversed(pos):
        t = fire(t, p)
    return t

def lifts():
    for g, m in product(("k", "s", ("s", "k")), repeat=2):
        pair = gate["make"](g, m, False)
        e = pair[1]
        r = app(I, app(e, gate["u"], I), gate["q"], e)
        for seed in (pair, r):
            t = label(seed, count(2))
            for _ in range(3):
                nxt = star(t)
                possible = rounds(nxt)
                for z in rounds(t):
                    need(star(z) in possible, "annotated development square")
                    stats["lifted rounds"] += 1
                t = nxt

    for y in (app(I, I), app(K, omega), app(I, K), omega):
        for body in (app(0, 0), lam(1, app(1, 0)), app(I, app(0, I))):
            t = label(app(lam(1, body), y), count(2))
            nxt = star(t)
            possible = rounds(nxt)
            for z in rounds(t):
                need(star(z) in possible, "copy and creation")
                stats["extra lifted rounds"] += 1


def delay():
    for n in range(1, 13):
        u = app(lam(n, I), *([I]*n))
        t = label(u, count(2))
        for _ in range(n):
            need(plain(t) != I and len(rounds(t)) == 2, "unique delay")
            t = star(t)
        need(plain(t) == I, "delay length")
        stats["checked delays"] += 1

def forest(n):
    # Constant print as in the small Key feedback control. Here old
    # and new answers have different initial spellings of the key.
    f = lam(5, app(4, 4, 3, 2, app(5, lam(1, app(0, 3, I))),
                   app(app(4, 4, 3, 2, 1, app(3, 4, 3, 2)), 0)))
    g = lam(3, app(app(2, 2, 1, 0, app(3, lam(1, app(0, 1, I))),
                        app(1, 2, 1, 0)), app(1, 2, 1, 0)))
    b = app(lam(n, I), *([I]*n))
    w = lam(1, app(0, I, I))
    end = app(g, f, g, b)
    source = app(f, f, g, b, app(0, w), end)
    x = y = label(source, count(2))
    front, inner = (0, 1), (1, 0, 0, 1)
    origin = at(x, front+(0,))[0][0]
    for i in reversed(range(5)):
        x = fire(x, (0,)*i)
    for i in reversed(range(3)):
        y = fire(y, (1,)+(0,)*i)
    for t, old, new in ((x, inner, front), (y, front, inner)):
        need(origin in at(t, old+(0,))[0], "selected wrapper")
        need(origin not in at(t, new+(0,))[0], "auxiliary")
        need(plain(at(t, new+(1, 0, 0, 1))) == b, "default key")
    for i in reversed(range(n)):
        need(plain(x) != plain(y), "premature coincidence")
        x = fire(x, front+(1, 0, 0, 1)+(0,)*i)
        y = fire(y, inner+(1, 0, 0, 1)+(0,)*i)
    need(plain(x) == plain(y) and x != y, "different origins")
    stats["two readings"] += 1


if __name__ == "__main__":
    delay()
    for length in range(1, 13):
        forest(length)
    lifts()
    print(json.dumps(stats, sort_keys=True, indent=2))
