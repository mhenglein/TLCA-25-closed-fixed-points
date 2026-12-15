"""Independent finite checks of visit constraints and two-letter simulation."""
from itertools import product
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
pr = runpy.run_path(str(root/"experiments/regular-separation/probe.py"))
app, lam, one, need, walk, I = (pr[k] for k in ("app", "lam", "one", "need", "walk", "I"))
lift = pr["old"]["lift"]


def syntax(t, loc=(), depth=0):
    if isinstance(t, int):
        yield loc, ("var", t) if t < depth else ("show", t-depth)
    else:
        yield loc, ("pop" if len(t) == 1 else "push", depth)
        for i, u in enumerate(t):
            yield from syntax(u, loc+(i,), depth+(len(t) == 1))


def visits(t, n, short=False):
    # One concrete closure machine. Environments contain (address,env).
    code = dict(syntax(t))

    def store(p, env):
        op, k = code[p]
        return env[k] if short and op == "var" else (p, env)

    c = store((), ())
    tape, starts = [], []
    for _ in range(n):
        starts.append(c)
        word, stack = [], []
        for _ in range(2000):
            p, env = c
            word.append(p)
            op, k = code[p]
            if op == "var":
                c = env[k]
            elif op == "push":
                stack.append(store(p+(1,), env))
                c = store(p+(0,), env)
            elif op == "pop":
                c = store(p+(0,), (stack.pop(),)+env)
            else:
                need(k in (0, 1) and len(stack) == 1-k, "bad display")
                tape.append(tuple(word))
                if k == 1:
                    return tape, starts
                c = stack.pop()
                break
        else:
            raise AssertionError("exceeded segment bound")
    return tape, starts


def pullback(initial, tape, code, short):
    # A tree is (address,children). A projection is (None,path).
    def descend(tree, path):
        while path:
            p, env = tree
            if p is None:
                return (None, env+path)
            if path[0] >= len(env):
                return False
            tree, path = env[path[0]], path[1:]
        return tree

    def enter(p, env):
        op, k = code[p]
        return env[k] if short and op == "var" else (p, env)

    required = set()
    out = (None, ())
    for w in tape:
        stack = []
        for i, p in enumerate(w):
            op, k = code[p]
            if out[0] is None:
                required.add((out[1], p))
            elif out[0] != p:
                return False
            # One child per lexical binder. var stores its index, so
            # fetch its projected binding directly.
            if op == "var":
                out = descend(out, (k,))
                continue
            if op == "show":
                need(k == 0 and len(stack) == 1 and i+1 == len(w), "word")
                out = stack.pop()
                continue
            env = tuple(descend(out, (j,)) for j in range(k))
            if op == "push":
                stack.append(enter(p+(1,), env))
            else:
                env = (stack.pop(),)+env
            out = enter(p+(0,), env)
    todo, seen = list(required), set()
    while todo:
        path, pos = todo.pop()
        if (path, pos) in seen:
            continue
        seen.add((path, pos))
        a = descend(initial, path)
        b = descend(out, path)
        if not a or a[0] != pos or not b:
            return False
        if b[0] is None:
            todo.append((b[1], pos))
        elif b[0] != pos:
            return False
    return True


def expand(t, steps):
    # Calculate the word expansion after a supplied list of contractions.
    words = {p:(p,) for p,_ in walk(t)}
    for q in steps:
        old = words
        words = {p:v for p,v in old.items() if p[:len(q)] != q}
        terms = dict(walk(t))

        def read(src, dst, k):
            a = terms[src]
            if a == k:
                for r, _ in walk(terms[q+(1,)]):
                    words[dst+r] = old[q+(1,)+r]
                words[dst] = old[src] + words[dst]
            else:
                words[dst] = old[src]
                if isinstance(a, tuple):
                    for i in range(len(a)):
                        read(src+(i,), dst+(i,), k+(len(a) == 1))

        read(q+(0,0), q, 0)
        words[q] = old[q] + old[q+(0,)] + words[q]
        t = one(t, q)
        need(set(words) == set(dict(walk(t))), "locations")
    return t, words


def trial(t, steps_a, steps_b, limit, count):
    # x is the second free index. Keep exact visits at every address.
    f_u, left = expand(t, steps_a)
    u = f_u[1]
    need(f_u[0] == 0, "left endpoint")
    ux, right = expand(t, steps_b)

    def sig(q, d=0):
        if isinstance(q, int):
            return app(d, d+1) if q == d+1 else q
        return tuple(sig(child, d+(len(q) == 1)) for child in q)

    need(ux == sig(u), "second endpoint")
    count["steps"] += len(steps_a)+len(steps_b)
    a = {p:left[(1,)+p] for p,_ in walk(u)}
    b, r = {}, {}
    for p, op in syntax(u):
        b[p] = right[p]
        if op == ("show", 1):
            b[p] += right[p+(0,)]
            r[p] = right[p+(1,)]
    orig, init = visits(t, limit+1)
    mid, _ = visits(u, limit)
    need(orig[0] == left[()] + left[(0,)], "prefix")
    for i, w in enumerate(mid):
        need(sum((b[p] for p in w), ()) == orig[i], "b")
        need(sum((a[p] for p in w), ()) == orig[i+1], "a")
        if w[-1] in r:
            need(orig[i+1] == r[w[-1]], "terminal")
            count["terminal"] += 1
        count["equations"] += 1
    code = dict(syntax(t))
    fast, fs = visits(t, limit+1, True)
    for x,y in zip(orig, fast, strict=True):
        need(tuple(p for p in x if code[p][0] != "var") == y, "compression")
    return orig, init, fast, fs


def program_tests():
    result = dict(steps=0, equations=0, terminal=0)
    for n in range(1, 14):
        y = 1
        for _ in range(n):
            y = app(0, y)
        # A duplicating presentation via an erasing combinator.
        z = lam(1, app(lam(2,1), 0, 0))
        t = app(z, app(I, y))
        a, b = [(),(0,),(),()], [(1,),(),(0,),()]
        trial(t, a, b, n, result)
    q = lambda m: lam(1, app(0, I, lift(m, 1)))
    v = lam(2, q(app(1, 1, app(2, 0))))
    d = lam(2, app(2, app(1, 1, q(0))))
    t = app(d, d, app(v, v, 1))
    full, states, fast, fst = trial(t, [(0,),()], [(1,0),(1,)], 40, result)
    code = dict(syntax(t))
    ok = 0
    for start in range(2, 15):
        for k in (1, 2, 3, 6):
            need(pullback(fst[start], fast[start:start+k], code, True), "cycle")
            need(not pullback(states[start], full[start:start+k], code, False),
                 "aliases grow")
            ok += 1
    result.update(cycle_pairs=ok, long=[len(w) for w in full[:6]],
                  short=[len(w) for w in fast[:6]])
    return result

# A deterministic tape control. States go right to 1, then return to
# the first cell to halt. The all-zero tape continues to the right.
# Each cell is (bit, first, state, spent), with - for no head.
blank = (0, False, "-", False)


def symbol(q, name):
    return q, name


def block(q, data):
    # Independent local block update, never reading another block.
    v = list(data)
    if v[0] == "E":
        if v[1] == "R":
            return ("H",)
        v = ["E"]
    elif q in (2,3):
        if v == ["R"]:
            v = [blank, "R"]
        elif v != ["L"]:
            v = [(*v[0][:3], False)]
    elif q == 1 and v[0] == "L" and v[1][2] == "H":
        v = ["E", (*v[1][:2], "-", False)]
    elif len(v) == 2 and v[0] != "L" and v[1] != "R":
        for i, (bit, first, state, spent) in enumerate(v):
            if state not in ("S","B") or spent:
                continue
            # S crosses 0 to the right. On finding 1, start back.
            go = 1 if state == "S" and bit == 0 else -1
            j = i+go
            if j not in (0,1):
                continue
            v[i] = (1-bit, first, "-", False)
            b, start = v[j][:2]
            next_state = "S" if go > 0 else ("H" if start else "B")
            v[j] = (b, start, next_state, True)
            break
    return tuple(symbol((q+1)%4, k) for k in v)


def table():
    cells = list(product((0,1), (False,True), ("-","S","B","H"), (False,True)))
    rules = {("push",):("push",), ("pop",):("pop",),
             ("f",):("f",), ("H","f"):("x",)}
    for q in range(4):
        cases = [("R",)] + [("E",c) for c in cells+["R"]]
        cases += [("L",v) for v in cells] if q == 1 else [("L",)]
        cases += ([(c,w) for c in cells for w in cells+["R"]]
                  if q < 2 else [(c,) for c in cells])
        for case in cases:
            source = tuple(symbol(q,k) for k in case)
            need(source not in rules, "repeated source")
            rules[source] = block(q,case)
    for key, val in rules.items():
        need(len(key) in (1,2) and len(val) in (1,2), "weights")
        if len(key) == 2:
            need(key[:1] not in rules, "prefix")
    return rules


def rewrite(word, rules):
    v = []
    i = 0
    while i < len(word):
        u = word[i:i+1]
        if u not in rules:
            u = word[i:i+2]
        v.extend(rules[u])
        i += len(u)
    return tuple(v)


def control(n, rules):
    # n is the position of the first 1 or None. Compare single tape
    # moves directly with every fourth simultaneous rewrite.
    length = 4 if n is None else 2*((n+4)//2)
    tape = [int(i == n) for i in range(length)]
    prefix = ("push","pop")
    word = prefix + (symbol(0,"L"),) + tuple(
        symbol(0,(v,i == 0, "S" if i == 0 else "-", False))
        for i,v in enumerate(tape)) + (symbol(0,"R"), "f")
    i, right, tests = 0, True, 0
    for step in range(800):
        if step%4 == 0 and not (i == 0 and not right):
            layout = list(x[1] for x in word[3:-2])
            need(tape == [c[0] for c in layout], "contents")
            need([(i, "S" if right else "B")] ==
                 [(k,c[2]) for k,c in enumerate(layout) if c[2] != "-"], "head")
            if tape[i] == 1:
                right = False
            tape[i] ^= 1
            tape += [0,0]
            i += 1 if right else -1
            tests += 1
        word = rewrite(word, rules)
        if word == prefix+("x",):
            need(n is not None and not right and i == 0 and tests == 2*n,
                 "wrong terminal")
            return step+1, tests
        if n is None and step == 159:
            return step+1, tests
    raise AssertionError("missing terminal")


def check():
    results = program_tests()
    rules = table()
    rows = [control(n,rules) for n in range(1,24)] + [control(None,rules)]
    results.update(blocks=len(rules), tapes=len(rows), final_step=rows[-2][0],
                   passes=sum(x[0] for x in rows), moves=sum(x[1] for x in rows))
    return results


if __name__ == "__main__":
    answer = check()
    print(json.dumps(answer, sort_keys=True))
    need(answer == json.loads((root/"results/delayed-openings/trace.json").read_text()),
         "changed result")
