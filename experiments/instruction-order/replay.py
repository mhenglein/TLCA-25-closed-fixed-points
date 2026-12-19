"""Check several finite witnesses in instruction-order.md.

The labelled residuals are computed separately from the requested subsets.
The stream tests stop at the field, without running any list controller.
The optional --stdin prints the marked-reduction proof in the review.
"""
from itertools import combinations, count
import json
from pathlib import Path
import runpy
import sys

base = Path(__file__).resolve().parents[1]
pr = runpy.run_path(str(base / "key-projection/trace.py"))
at, plain, label, walk, app, lam, need, redex, I, K, omega, row = (
    pr[k] for k in "at plain label walk app lam need redex I K omega row".split())
head, append, over, replay, below, first, second = (
    pr[k] for k in "head append over replay below first second".split())
lab = pr["old"]["lab"]
one, contract = lab["one"], lab["contract"]
A = lam(2, app(lam(1, app(2, 0)), 0))
L = lam(2, 0)
mark = (1, 0, 0)


def subsets(seq):
    seq = tuple(seq)
    for size in range(len(seq) + 1):
        for sub in combinations(seq, size):
            yield set(sub)


def translate(t, d=0):
    if isinstance(t, int):
        return t + int(t >= d)
    if len(t) == 1:
        return (translate(t[0], d + 1),)
    return app(d, translate(t[0], d), translate(t[1], d))


def addr(t, path):
    q = ()
    for i in path:
        q += (0, 1) if len(t) == 2 and i == 0 else (i,)
        t = t[i]
    return q


def make_path(t, moves, chosen):
    start = label(app((translate(t),), A), count())
    a = []
    u = append(start, a, ())
    for p in moves:
        r = addr(t, p)
        for site in [r + (0,), r, r, r]:
            u = append(u, a, site)
        t = one(t, p)

    def decode(v, x, old, pos):
        if isinstance(x, int):
            return v
        if len(x) == 1:
            return decode(v, x[0], old + (0,), pos + (0,))
        v = decode(v, x[0], old + (0,), pos + (0, 1))
        v = decode(v, x[1], old + (1,), pos + (1,))
        v = append(v, a, pos + (0,))
        v = append(v, a, pos)
        return append(v, a, pos + (0, 0) if old in chosen else pos)

    u = decode(u, t, (), ())
    need(plain(u) == t, "decoding changed the target")
    b = [{mark}]
    actual = over(start, b, a)
    need(actual == [chosen], "wrong residuals")
    need(replay(u, actual) == replay(replay(start, b), over(start, a, b)),
         "labelled rectangle")


def one_round():
    d = lam(1, app(0, 0))
    q = app(I, I)
    tests = [(app(d, q), [()]), (app(K, omega, q), [(0,), ()]),
             (app(I, app(I, app(I, omega))), []),
             (lam(1, app(lam(1, app(1, 0, 0)), app(I, 0))), [(0,)]),
             (app(0, app(d, q), app(I, 1)), [(0, 1)]),
             (omega, [(), (), ()])]
    totals = []
    for term, moves in tests:
        t = term
        for p in moves:
            t = one(t, p)
        cases = list(subsets(p for p, v in walk(t) if redex(v)))
        for chosen in cases:
            make_path(term, moves, chosen)
        totals.append(len(cases))
    return totals


def two_rounds():
    # Select a duplicating step in the first source round optionally.
    # In any case perform it along the opposing arm. Its children split
    # the patterns only when it was also in the source round.
    q = app(I, I)
    double = lam(1, app(omega, 0, 0))
    term = app(lam(1, app(double, app(double, 0))), q)
    start = label(term, count())
    body = (0, 0)
    path = [{body + (1,)}, {body}]
    t = replay(start, path)
    report = []
    for extra in subsets([body, body + (1,)]):
        chosen = {()} | extra
        src = replay(start, [chosen])
        pos = [p for p, v in walk(plain(src)) if v == q]
        best, total = 0, 0
        for selected in subsets(pos):
            root, acts = over(start, [chosen, selected], path)
            need(root == {()}, "expected only the root")
            endpoint = replay(t, [root])
            boxes = [p for p, v in walk(plain(endpoint)) if v == q]
            need(len(boxes) == 4, "copy count")
            pats = {frozenset(below(p, acts)) for p in boxes}
            need(len(pats) <= len(pos), "a copied selection split")
            best, total = max(best, len(pats)), total + 1
        report.append([len(pos), total, best])
    need(report[0][2] == 1 and report[-1][2] == 2, "two-round control")
    return report


# Exact D and Q' from the proof, using two small closed normal functions
# in the field. No reduction requests either generator.
model = runpy.run_path(str(base / "binding-prices/forks.py"))
B, t0, D = (model[k] for k in "B0 t0 D".split())
f, g = lam(6, 1), lam(4, 0)
lit = lam(3, app(0, 2, app(3, f, f, g, 0, t0, app(0, 1),
                           app(3, g, f, g, 0, t0))))
qp = lam(4, app(1, I, lam(1, I), lit))
W = app(D, D, qp)
slot, tag = (0, 1, 0, 1, 1), (0, 0, 1)


def nest(t, n):
    for _ in range(n):
        t = B(f, g, t)
    return t


def opening():
    need(not any(redex(t) for _, t in walk(qp)), "code not normal")
    t, path = label(W, count()), []
    while len(t[1]) != 1:
        need(len(path) < 30, "no binder")
        t = append(t, path, head(t))
    # At the first binder the two I guards remain.
    for p in [(0, 1) + (0,) * 6, (0, 1, 1) + (0,) * 4]:
        t = append(t, path, p)
    need(plain(t) == nest(W, 1), "incorrect field")
    need(any(isinstance(a, tuple) and a[0] == "A" for a in at(t, tag)[0]),
         "tag bracket")
    return [next(iter(r)) for r in path]


def stream(u, k, steps):
    half = lam(2, row(0, app(1, 1, nest(0, u))))
    z = app(half, half, W)
    init = label(z, count())

    def turns(t, p, n):
        for _ in range(n):
            need(plain(at(t, p)) == W, "seed")
            for r in steps:
                t = contract(t, p + r)
            p += slot
        return t

    def unroll(t, n):
        for i in range(n):
            p = second * i
            t = contract(t, p + (0,))
            t = contract(t, p)
        return t

    # Work at a single seed vs every copy after unrolling.
    left = unroll(turns(init, (1,), u), k)
    right = unroll(init, k)
    for i in range(k):
        right = turns(right, second * i + first + slot * (u*i), u)
    right = turns(right, second * k + (1,) + slot * (u*k), u)
    need(left == right, "ordered label difference across the stream square")

    early = z
    for _ in range(k):
        early = row(W, early)
    obj, charged = label(early, count()), 0
    for i in range(k+1):
        p = second * i + (first if i < k else (1,))
        obj = turns(obj, p, u*i)
        for j in range(u*i):
            w = at(obj, p + slot*j + tag)[0]
            need(any(isinstance(a, tuple) and a[0] == "A" for a in w),
                 "expected an opening bracket")
            charged += 1
    need(plain(obj) == plain(unroll(init, k)), "early operand to final operand")
    need(2*charged == u*k*(k+1), "tag count")
    for i in range(k+1):
        for start, goal in [(early, W), (plain(obj), nest(W, u*i))]:
            x = app(start, *([L]*i), K)
            for _ in range(3*i+6):
                if x == goal:
                    break
                r, v = (), x
                while not redex(v):
                    need(len(v) == 2, "unexpected head stop")
                    r, v = r+(0,), v[0]
                x = one(x, r)
            need(x == goal, "selector missed the cell")
    return [u, k, charged]


def tests():
    choices, copies, steps = one_round(), two_rounds(), opening()
    runs = [stream(u, k, steps) for u, k in [(1, 0), (1, 3), (2, 4), (3, 5)]]
    print(json.dumps({"one_round": choices, "two_rounds": copies,
                      "squares": pr["stats"]["squares"],
                      "opening": len(steps), "stream": runs}, sort_keys=True))


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        path = base.parent / "reviews/instruction-order.md"
        print(path.read_text().split("```lean\n", 1)[1].split("```", 1)[0])
    elif not sys.argv[1:]:
        tests()
    else:
        raise SystemExit("usage: replay.py [--stdin]")
