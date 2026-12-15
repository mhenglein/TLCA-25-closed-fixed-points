"""Parallel beta traces and arithmetic controls for the rate construction."""
from fractions import Fraction
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parents[2]
lab = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, I, K, J, O = (lab[k] for k in ("app", "lam", "I", "K", "J", "omega"))
one, walk, redex, need = (lab[k] for k in ("one", "walk", "redex", "need"))
lift = lab["old"]["lift"]


def power(t, n):
    # Toy L(t) = lambda a.a (a t).
    for _ in range(n):
        t = (app(0, app(0, lift(t, 1))),)
    return t


def hold(t):
    # Corresponding H(t) = lambda a.a (t a).
    return (app(0, app(lift(t, 1), 0)),)


def spine(t, h, r, q, x):
    return app(t, *([I]*h), r, q, x)


def select(t, pos):
    for i in pos:
        t = t[i]
    return t


def traces():
    steps = rounds = expansions = cyclic = 0

    def develop(t, paths):
        nonlocal rounds, steps
        paths = sorted(paths, key=len, reverse=True)
        need(paths and len(set(paths)) == len(paths), "empty or duplicate")
        need(all(redex(select(t, p)) for p in paths), "not initially present")
        for p in paths:
            t = one(t, p)
            steps += 1
        rounds += 1
        return t

    def head(t, pos=()):
        a = select(t, pos)
        while not redex(a):
            need(isinstance(a, tuple) and len(a) == 2, "stuck")
            a, pos = a[0], pos+(0,)
        return develop(t, [pos])

    # Unroll the actual A151 seeds without evaluating even one table.
    # Then replay the open computation at every layer simultaneously.
    for word in ((), (1,), (0, 1)):
        for f in (I, app(I, I), app(K, I, O)):
            w = lab["operator"](word, f, O, K)
            v = lab["half"](word, w)
            seed = app(v, v, w)
            context = app((app(0, lab["label"](word), 1),), w)
            need(develop(seed, [(0,)]) == lab["subst"](context, seed),
                 "one binary contraction")
            script = []
            a = context
            for _ in range(60):
                if a == app(f, 0):
                    break
                b, path = a, ()
                while not redex(b):
                    need(isinstance(b, tuple) and len(b) == 2, "open table")
                    path, b = path+(0,), b[0]
                # Stop at restored F rather than executing that F.
                if b == app(lab["code"](f), J):
                    a = develop(a, [path])
                    script.append(path)
                    break
                script.append(path)
                a = develop(a, [path])
            need(a == app(lab["subst"](lab["code"](f)[0], J), 0),
                 "decoder stage")
            # Restore exactly the original applications using the code shape.
            paths = [(0,)+p for p in lab["restore"](a[0], f)]
            for path in paths:
                script.append(path)
                a = develop(a, [path])
            need(a == app(f, 0), "open action")
            t = seed
            for n in range(1, 5):
                t = develop(t, [(0, 0, 1)*(n-1)+(0,)])
            start = rounds
            a = context
            for path in script:
                holes = [p for p, u in walk(a) if isinstance(u, int)
                         and u == sum(len(select(a, p[:k])) == 1
                                      for k in range(len(p)))]
                need(len(holes) == 1, "nonlinear test template")
                t = develop(t, [holes[0]*i+path for i in range(4)])
                a = one(a, path)
            result = seed
            for _ in range(4):
                result = app(f, result)
            need(rounds-start == len(script) and t == result, "all layers")
            expansions += 1

    for m, h, k in ((1, 4, 1), (1, 6, 4), (2, 4, 3), (3, 8, 4), (5, 6, 3)):
        q = lab["code"]((power(hold(0), m-1),))
        g = lam(4, app(0, app(app(2, J), spine(3, h, 3, 2, 1))))
        n = lam(h, g)
        need(not any(redex(a) for _, a in walk(n)), "seed half")
        for tag in (I, O, app(K, O, I)):
            seed = spine(n, h, n, q, tag)
            x = hold(seed)
            t = x
            start = rounds
            top = (0, 1, 0)
            for i in range(k):
                prefix = top + (0, 0, 0, 0, 0, 1, 1)*i
                for _ in range(h+1):
                    t = head(t, prefix)
            t = develop(t, [top+(0, 0, 0, 0, 0, 1, 1)*i+(0,)
                            for i in range(k)])
            t = develop(t, [top+(0, 0, 0, 1, 1)*i for i in range(k)])
            apply_sites = {top+(0, 1, 1)*i+(0, 1) for i in range(k)}
            for stage in range(5):
                paths = []
                for p, a in walk(t):
                    if redex(a) and not any(select(t, p[:j]) == seed
                                            for j in range(len(p)+1)):
                        # Defer the lambda v redex at the top until the last round.
                        if stage == 0 and a != app(q, J):
                            continue
                        if stage == 1 and a[0] != J:
                            continue
                        if stage == 2 and (p == top[:-1] or p in apply_sites):
                            continue
                        if stage == 3 and p not in apply_sites:
                            continue
                        paths.append(p)
                t = develop(t, paths)
            need(t == power(x, m*k), "block expansion")
            need(rounds-start == k*(h+1)+7, "incorrect budget")
            cyclic += 1

    # Tail recursion with a Scott counter and a suspended initial payload.
    delta = lam(2, app(0, app(1, 1, 0)))
    stepper = lam(3, app(1, 0, (app(3, 0, power(1, 1)),)))
    recur = app(delta, delta, stepper)
    numeral = K
    counter_steps = 0
    for r in range(1, 10):
        payload = app(I, O)
        t = app(recur, numeral, payload)
        goal = power(payload, r-1)
        for _ in range(200):
            if t == goal:
                break
            t = head(t)
            counter_steps += 1
        need(t == goal, "counter did not print literal prefix")
        numeral = lam(2, app(0, numeral))

    return dict(steps=steps, rounds=rounds, binaries=expansions, blocks=cyclic,
                counter_steps=counter_steps)


def charges():
    prefixes = shifted = 0
    for b in (Fraction(3, 2), Fraction(5), Fraction(16, 3)):
        for n in range(1, 7):
            for price in range(int(b*n)+1):
                if price >= b*n:
                    continue
                for decode in range(0, 31, 3):
                    q = max((2+n-1)//n, 1 + int(decode // (b*n-price)))
                    r = q*n
                    total = 0
                    for k in range(1, 2*r+1):
                        total += (decode+q*price) if k % r == 0 else 0
                        need(total < b*k, "prefix average")
                        prefixes += 1

    for m in range(1, 11):
        for p in range(5, 17):
            rate = Fraction(p, m)
            for i in range(m):
                need((i-1) % m * rate - (p if not i else 0) == i*rate-rate,
                     "displaced cost")
                for j in range(m):
                    x, y, delta = i, j, 0
                    for _ in range(m):
                        delta += 4*(y == 0) - p*(x == 0)
                        x, y = (x-1) % m, (y-1) % m
                    need((x, y, delta) == (i, j, 4-p), "period charge")
                    shifted += 1
    return dict(prefixes=prefixes, shifts=shifted)


if __name__ == "__main__":
    result = {**traces(), **charges()}
    print(json.dumps(result, sort_keys=True))
    out = root / "results/binary-spellings/trace.json"
    need(result == json.loads(out.read_text()), "stored result differs")
