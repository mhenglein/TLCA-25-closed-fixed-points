"""Check inverse visit words, including changes below a permanent push."""
from itertools import islice
from fractions import Fraction
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
old = runpy.run_path(str(root / "experiments/divergent-cost/trace.py"))
app, lam, I, O, K, need, walk, redex, one, machine = (
    old[k] for k in ("app", "lam", "I", "O", "K", "need", "walk", "redex", "one", "machine"))


def nodes(t):
    return [p for p, v in walk(t)]


def at(t, p):
    for i in p:
        t = t[i]
    return t


def word(t, p):
    reduct = one(t, p)
    body, arg = at(t, p+(0, 0)), at(t, p+(1,))
    out = {q: [q] for q in nodes(t) if q[:len(p)] != p}
    for q, v in walk(body):
        orig = p + (0, 0) + q
        b, depth = body, 0
        for edge in q:
            depth += len(b) == 1
            b = b[edge]
        if v == depth:
            for u in nodes(arg):
                out[p+q+u] = ([orig] if not u else []) + [p+(1,)+u]
        else:
            out[p+q] = [orig]
    out[p] = [p, p+(0,)] + out[p]
    need(out.keys() == set(nodes(reduct)), "position domain")
    return reduct, out


def expand(words, visits):
    return [r for p in visits for r in words[p]]


def path(t, ps):
    history = {p: [p] for p in nodes(t)}
    for p in ps:
        t, step = word(t, p)
        history = {q: expand(history, v) for q, v in step.items()}
    return t, history


def root_words():
    checks = total = capped = 0
    for t in (t for n in range(2, 11) for t in old["terms"](n, 0)):
        for p, v in walk(t):
            if not redex(v):
                continue
            reduced, mapping = word(t, p)
            new = list(islice(machine(reduced), 140))
            predicted = expand(mapping, [q for _, _, q in new])
            orig = list(islice(machine(t), len(predicted)))
            need([q for _, _, q in orig] == predicted, "different origin words")
            need((orig[-1][0] == "end") == (new[-1][0] == "end"), "display")
            checks += 1
            total += len(predicted)
            capped += new[-1][0] != "end"
    return dict(contractions=checks, visits=total, truncated=capped)


def segment(closure, cap):
    # Unshared machine with descent. Only used on literal samples from
    # the proof. Their arities and permanence are established separately.
    t, env, pos = closure
    stack, visits = [], []
    for _ in range(cap):
        visits.append(pos)
        if isinstance(t, int):
            t, env, pos = env[t]
        elif len(t) == 2:
            stack.append((t[1], env, pos+(1,)))
            t, pos = t[0], pos+(0,)
        elif not stack:
            return visits, stack
        else:
            env = (stack.pop(),) + env
            t, pos = t[0], pos+(0,)
    return visits, stack


def fields(t, n):
    state = t, (), ()
    for j in range(n):
        _, s = segment(state, 300)
        need(len(s) >= 2, "missing operands at cutoff")
        state = s[0]
        w, pending = segment(s[1], 200000)
        need(not pending and len(w) < 200000, "UNKNOWN at field cap")
        yield w


F = app(O, I)


def driver(m, t, h):
    update = 0
    for _ in range(m):
        update = app(2, update)
    c = lam(3, app(h, app(1, I), app(2, 2, (update,), 0)))
    return app(c, c, I, app(O, t))


def head_path(m):
    return [(0, 0), (0,), (), (0, 1)] + [(1, 0, 1, 0)]*m


def plus(u, v, c):
    w = u.copy()
    for i, x in v.items():
        y = w.get(i, 0) + c*x
        if y:
            w[i] = y
        else:
            w.pop(i, None)
    return w


def insert(basis, v, *data):
    # Store each pivot with transformed certificate rows.
    while v:
        k = min(v)
        c = v[k]
        if k not in basis:
            basis[k] = [{i: Fraction(x, c) for i, x in row.items()}
                        for row in [v, *data]]
            return None
        v, *data = [plus(r, t, -c) for r, t in zip([v, *data], basis[k], strict=True)]
    return data


def product(row, words):
    return {j: x for j, word_ in words.items() if (x := sum(row.get(i, 0) for i in word_))}


def recurrence(x, A, B):
    unit = [{p: 1} for p in nodes(x)]
    e = {p: 1 for p in nodes(x)}
    E = unit
    while True:
        pivots, results = {}, {}
        for s in E:
            insert(pivots, product(s, B), {}, s)
        for r in unit:
            relation = insert(pivots, product(r, A), r, {})
            if relation is not None:
                a, b = relation
                need(insert(results, a, {i: -y for i, y in b.items()}) is None, "basis")
        if len(results) == len(E):
            break
        need(len(results) < len(E), "descending")
        E = [r for r, _ in results.values()]
    if insert(results.copy(), e, {}) is None:
        return None
    seen, v = {}, e
    for n in range(len(results)+1):
        r = insert(seen, v, {n: 1})
        if r is not None:
            return [r[0].get(i, 0) for i in range(n+1)]
        [neg] = insert(results.copy(), v, {})
        v = {i: -y for i, y in neg.items()}
        need(product(v, B) == product(e, A), "observable equation")
        e = v
    raise AssertionError("no recurrence")


def classify(x, A, B):
    rel = recurrence(x, A, B)
    if rel is None:
        return ["unknown", 0]
    n = len(rel)-1
    samples = [len(w) for w in fields(x, n)]
    b = next(i for i, a in enumerate(rel) if a)
    if n == b:
        return ["bounded", n]
    # Restrict to the cyclic span of the initial window.
    state = samples[b:]
    basis = {}
    for i in range(n-b+1):
        hit = insert(basis, {j: v for j, v in enumerate(state) if v}, {i: 1})
        if hit is not None:
            break
        nxt = -sum(v*c for v, c in zip(state, rel[b:n], strict=True))
        need(Fraction(nxt).denominator == 1, "integer sequence")
        state = state[1:] + [int(nxt)]
    need(hit is not None and hit[0][i] == 1, "cyclic relation")
    if i == 0:
        return ["bounded", n]
    coeff = [Fraction(-hit[0].get(j, 0)) for j in range(i)]
    for prime in (3, 5, 7, 11, 13):
        if all(c.denominator % prime for c in coeff) and coeff[0].numerator % prime:
            break
    else:
        return ["unknown", n]
    # A return of the first basis vector modulo the prime is a return
    # of this matrix there since the powers of that vector span.
    v = first = [1] + [0]*(i-1)
    for _ in range(5000):
        v = [a+v[-1]*c for a, c in zip([0]+v[:-1], coeff, strict=True)]
        if all((u-z).numerator % prime == 0 for u, z in zip(v, first, strict=True)):
            return ["bounded" if v == first else "unbounded", n]
    return ["unknown", n]


def direct():
    visits = measured = bridges = 0
    ends = []
    decisions = []
    for m, n in ((2, 13), (3, 10), (4, 8), (5, 7)):
        x = driver(m, O, O)
        reduced, mapping = path(x, head_path(m))
        need(reduced == app(F, x), "literal directed return")
        A = {q: mapping[(1,)+q] for q in nodes(x)}
        decisions.append(classify(x, A, {p: [p] for p in nodes(x)}))
        w = mapping[(0, 1)]
        s = 3
        for j, actual in enumerate(fields(x, n)):
            need(actual == w and len(w) == s+2, "word recurrence")
            measured += 1
            visits += len(w)
            if j+1 < n:
                w = expand(A, w)
                s = 3 + m*(1+s)
        ends.append([m, j, len(w)])
        for tag in (I, O, app(O, K)):
            z = driver(m, tag, 3)
            need(path(z, head_path(m))[0] == app(0, I, z), "bridge")
            bridges += 1
    p = (app(F, app(0, 0)),)
    unit = [len(w) for w in fields(app(p, p), 25)]
    need(unit == [1]*25, "ordinary choice")
    return dict(direct_measurements=measured, direct_visits=visits, final_m_j_cost=ends, direct_decisions=decisions,
                open_bridges=bridges, unit_costs=len(unit))


def defects():
    R = app(I, I)
    P = app((app(0, 0),), I)
    T = app((app(I, 0),), I)
    out = []
    decisions = []
    for tag, step in ((T, (1, 1, 0, 0)), (P, (1, 1))):
        W = lam(2, app(F, app(1, 1, tag)))
        X, V = app(W, W, P), app(W, W, R)
        x, B = path(X, [(1,)])
        y, full = path(X, [(0,), (), step])
        need(x == V and y == app(F, V), "rank example")
        A = {q: full[(1,)+q] for q in nodes(V)}
        decisions.append(classify(X, A, B))
        a, b = (1, 0, 0), (1, 1, 0)
        need(B[a] == B[b], "column equality")
        out.append([len(B[a]), len(B[b]), len(A[a]), len(A[b])])
        if tag == T:
            need(len(A[a]) == 4 and len(A[b]) == 1, "different column sums")
        else:
            M = path(X, [(0,), ()])[1]
            M = {q: M[(1,)+q] for q in nodes(X)}
            need(all(expand(M, B[q]) == A[q] for q in nodes(V)), "factorization")
        wx = list(fields(X, 7))
        for i, w in enumerate(fields(V, 6)):
            need(expand(B, w) == wx[i] and expand(A, w) == wx[i+1],
                 "two equations")
    return dict(column_lengths_B_then_A=out, path_pairs=12, rank_decisions=decisions)


def tests():
    return {**root_words(), **direct(), **defects()}


if __name__ == "__main__":
    result = tests()
    print(json.dumps(result, sort_keys=True))
    need(result == json.loads((root / "results/diagonal-choices/trace.json").read_text()),
         "recorded results differ")
