"""Finite probes for notes/resolution/walk-words.md.

Python 3.12 without -O. A De Bruijn term is an index, a free name,
a singleton tuple (abstraction) or a pair (application). This is
independent of the earlier marked-copy and closure trace scripts.
"""

import random
from collections import Counter
from dataclasses import dataclass


def kind(t):
    return "a" if isinstance(t, tuple) and len(t) == 2 else (
        "l" if isinstance(t, tuple) else "x")


def positions(t, r=""):
    yield r, t
    if isinstance(t, tuple):
        for i, u in enumerate(t):
            yield from positions(u, r + str(i))


def binder(nodes, x):
    """Lexical binder of an index, with 0 the innermost binder."""
    n = nodes[x]
    assert isinstance(n, int)
    for i in reversed(range(len(x))):
        if kind(nodes[x[:i]]) == "l":
            if n == 0:
                return x[:i]
            n -= 1
    raise AssertionError("dangling index")


def lift(t, k, d=0):
    if not isinstance(t, tuple):
        return t + k if isinstance(t, int) and t >= d else t
    return tuple(lift(u, k, d + (len(t) == 1)) for u in t)


def subst(t, value, d=0):
    if not isinstance(t, tuple):
        if isinstance(t, int):
            if t == d:
                return lift(value, d)
            if t > d:
                return t - 1
        return t
    return tuple(subst(u, value, d + (len(t) == 1)) for u in t)


def contract(t, r):
    if not r:
        return subst(t[0][0], t[1])
    i = int(r[0])
    return tuple(contract(u, r[1:]) if j == i else u for j, u in enumerate(t))


def redexes(t):
    return [r for r, u in positions(t) if kind(u) == "a" and kind(u[0]) == "l"]


def inverse(word):
    flip = {"+": "-", "-": "+", ">": "<", "<": ">"}
    return [(flip[c], r) for c, r in reversed(word)]


def blocks(t, r, out):
    """Compute images from positions, without running a machine."""
    nodes, after = dict(positions(t)), dict(positions(out))
    a, b = r + "00", r + "1"
    xs = [x for x in nodes if x.startswith(a) and isinstance(nodes[x], int)
          and binder(nodes, x) == r + "0"]
    data = {}
    for y in after:
        old, pre = y, []
        if y.startswith(r):
            v = a + y[len(r):]
            old = v
            if y == r:
                pre = [("+", r), ("+", r + "0")]
            for x in xs:
                if v.startswith(x):
                    old = b + v[len(x):]
                    if x == v:
                        pre.extend([("+", x), ("-", r + "0"), ("<", r)])
                    break
        assert kind(after[y]) == kind(nodes[old])
        data["+", y] = pre + [("+", old)]
        data["-", y] = inverse(data["+", y])
        if kind(after[y]) == "a":
            data[">", y] = [(">", old)]
            data["<", y] = [("<", old)]
    return data


@dataclass(frozen=True)
class Visit:
    action: str
    address: str
    owner: int = -1
    child: str = ""


class Limit(Exception):
    """An incomplete run is excluded from all the comparisons."""


def run(t, *, rng=None, target=None, deleted=None, choices=()):
    """Execute the term. In lift mode read only the next target action,
    its allocation index and child decision. No address map is used.
    """
    nodes = dict(positions(t))
    env, stack, event, kept, saved = (), [], [], {}, {}
    r, nstops = "", 0
    while len(event) < 400:
        term = nodes[r]
        h = len(stack)
        flag = kind(term)
        x = env[term] if isinstance(term, int) else -1
        p = stack[-1] if flag == "l" and stack else x
        gone = ((flag == "a" and r == deleted) or
                (p >= 0 and event[p].address == deleted))
        j = len(kept)
        stop, child = False, ""
        if target is not None:
            if not gone and target[j].action == "s":
                stop, child = True, target[j].child
        elif not h:
            if flag == "l" or (flag == "x" and x < 0):
                stop = True
            if flag == "a":
                if rng is not None:
                    stop = rng.randrange(5) == 0
                else:
                    stop = flag == "a" and term[0] == "f"
            if stop and flag != "x":
                if rng is not None and nstops < 8:
                    child = str(rng.randrange(len(term)))
                elif nstops < len(choices):
                    child = choices[nstops]
        if stop:
            assert not stack and not gone and p < 0
            e = Visit("s", r, child=child)
        elif flag == "x" and x < 0:
            # The random policy ran through a permanent application.
            assert target is None
            raise Limit
        else:
            assert flag != "l" or stack
            e = Visit(flag, r, p)
        i = len(event)
        event.append(e)
        if not gone:
            if target is not None:
                z = target[j]
                assert (z.action, z.owner) == (e.action, kept[p] if p >= 0 else -1)
            kept[i] = j
        if stop:
            if not child:
                assert target is None or len(kept) == len(target)
                return event
            if flag == "l":
                env = (-1,) + env
            r += child
            nstops += 1
        elif flag == "a":
            stack.append(i)
            saved[i] = (r + "1", env)
            r += "0"
        elif flag == "l":
            env = (stack.pop(),) + env
            r += "0"
        else:
            r, env = saved[x]
    raise Limit


def expand(events):
    """Reverse actual intervals of the expanded trace by time indices."""
    word, ends, pops, spans = [], [], {}, []
    for i, e in enumerate(events):
        if e.action == "l":
            pops[e.owner] = i
        word.append(("+", e.address))
        if e.action == "x":
            j = e.owner
            seq = word[ends[j] - 1:ends[pops[j]]]
            assert seq[0] == ("+", events[j].address)
            back = inverse(seq)
            back[-1] = ("<", events[j].address)
            word.extend(back)
        if len(word) > 40000:
            raise Limit
        ends.append(len(word))
        if e.action == "s":
            spans.append(len(word))
    assert spans and spans[-1] == len(word)
    return word, spans


def decode(t, word, spans, counts):
    """Check all allowed transitions using only the expanded prefix.
    The sole set-valued next step is a return to a variable occurrence.
    """
    nodes = dict(positions(t))
    uses = {r: set() for r, u in nodes.items() if kind(u) == "l"}
    for x, u in nodes.items():
        if isinstance(u, int):
            uses[binder(nodes, x)].add(("-", x))
    start = 0
    for end in spans:
        stack = []
        for i in range(start, end):
            c, r = word[i]
            k = kind(nodes[r])
            if i == end - 1:
                assert c == "+" and not stack
                break
            nxt = word[i + 1]
            assert not (c == "-" and nxt[0] == "+")
            if c in ("+", ">"):
                if k == "a":
                    stack.append(c)
                    assert nxt == ("+", r + "0")
                elif k == "l":
                    assert c == "+"
                    tag = stack.pop()
                    if tag == ">":
                        assert nxt in uses[r]
                        counts["returns"] += 1
                        counts["nonunique variables"] += len(uses[r]) > 1
                    else:
                        assert tag == "+" and nxt == ("+", r + "0")
                else:
                    assert c == "+" and nxt == ("-", binder(nodes, r))
            else:
                if k == "a":
                    assert stack.pop() == c
                    if c == "<":
                        assert nxt == ("+", r + "1")
                        continue
                elif k == "l":
                    assert c == "-"
                    stack.append("<" if i > start and word[i - 1][0] == "+" else "-")
                else:
                    assert c == "-" and i > start and word[i - 1][0] == "+"
                assert r
                h = r[:-1]
                if r[-1] == "1":
                    assert nxt == (">", h)
                elif kind(nodes[h]) == "a":
                    assert nxt == (stack[-1], h) and nxt[0] in ("<", "-")
                else:
                    assert nxt == ("-", h)
        start = end


def collisions(src, redex, dst, blocks1):
    """Compare the lexical test to all surviving binder occurrences."""
    nodes, after = dict(positions(src)), dict(positions(dst))
    body, arg = redex + "00", redex + "1"
    copies = sum(x.startswith(body) and isinstance(v, int) and
                 binder(nodes, x) == redex + "0" for x, v in nodes.items())
    open_arg = any(x.startswith(arg) and isinstance(v, int) and
                   not binder(nodes, x).startswith(arg) for x, v in nodes.items())
    seen, dup = set(), False
    for x, u in after.items():
        if isinstance(u, int):
            y = binder(after, x)
            first = blocks1["-", x][0]
            assert first[0] == "-"
            assert binder(nodes, first[1]) == blocks1["+", y][-1][1]
            key = y, first
            dup |= key in seen
            seen.add(key)
    assert dup == (copies > 1 and open_arg)
    return dup


def lift_run(script, final, counts):
    ev = final
    word, cuts = expand(ev)
    decode(script[-1][2], word, cuts, counts)
    composed = {z: [z] for z in word}
    seen = set(word)
    for s, r, t in reversed(script):
        code = blocks(s, r, t)
        counts["open duplications"] += collisions(s, r, t, code)
        counts["steps"] += 1
        lifted = run(s, target=ev, deleted=r)
        actual, sp = expand(lifted)
        predicted, marks = [], []
        for i, z in enumerate(word):
            predicted.extend(code[z])
            if i + 1 in cuts:
                marks.append(len(predicted))
        assert predicted == actual and marks == sp
        decode(s, actual, sp, counts)
        for z in seen:
            if z[0] in ("<", ">") and len(code["+", z[1]]) > 1:
                counts["turns with wrong naive prelude"] += 1
            if z[0] == "-" and len(code[z]) > 1:
                counts["nontrivial reverse blocks"] += 1
        seen = set(actual)
        counts["insertions"] += len(actual) - len(word)
        composed = {k: [z for v in vs for z in code[v]] for k, vs in composed.items()}
        ev, word, cuts = lifted, actual, sp
    assert word == [z for v in expand(final)[0] for z in composed[v]]
    return word, cuts, composed


def path(term, addresses):
    result = []
    for r in addresses:
        nxt = contract(term, r)
        result.append((term, r, nxt))
        term = nxt
    return result


def compare_paths(s, ps, qs, counts, *, depth=0, moved=False):
    p, q = path(s, ps), path(s, qs)
    out = p[-1][2]
    assert out == q[-1][2]
    final = run(out, choices=["1"] * depth)
    w, cuts = expand(final)
    a, left, f = lift_run(p, final, counts)
    b, right, g = lift_run(q, final, counts)
    assert a == b and left == right
    i, j = 0, 0
    for n, z in enumerate(w, 1):
        earlier = i == j
        i += len(f[z])
        j += len(g[z])
        if n in cuts:
            assert i == j
        elif moved:
            assert i != j
            if z[0] == "-":
                assert not earlier
        if earlier and z[0] == "-":
            counts["fixed negative anchors"] += 1
        if i != j:
            counts["moved cuts"] += 1
    counts["compared pairs"] += 1
    return out, w, f, g


def random_term(rng, depth, scope=0):
    t = rng.randrange(10)
    if not depth or t == 0:
        return rng.randrange(scope) if scope and rng.randrange(6) else "f"
    if t < 5:
        return (random_term(rng, depth - 1, scope + 1),)
    return tuple(random_term(rng, depth - 1, scope) for _ in range(2))


def samples(rng, runs, counts):
    for _ in range(runs):
        t = random_term(rng, 6)
        script = []
        for _ in range(rng.randrange(1, 6)):
            rs = redexes(t)
            if not rs:
                break
            r = rng.choice(rs)
            u = contract(t, r)
            script.append((t, r, u))
            t = u
        if not script:
            counts["no step"] += 1
            continue
        local = Counter()
        try:
            final = run(t, rng=rng)
            lift_run(script, final, local)
        except Limit:
            counts["unfinished"] += 1
        else:
            counts.update(local)
            counts["scripts"] += 1
            counts["stops"] += sum(e.action == "s" for e in final)


def controls(counts):
    ident = (0,)
    leaf = ("f", "v")
    for n in range(1, 13):
        t = leaf
        for _ in range(n + 1):
            t = (ident, t)
        compare_paths(t, [""], ["1" * n], counts, moved=True)
    for n in range(1, 7):
        d = ((1, (0, 0)),)
        t = (d, d)
        for i in reversed(range(n + 1)):
            t = ((t,), ((1, 0),) if i else (("f", 0),))
        r = "00" * n
        compare_paths(t, ["", "10"], [r, r + "00", r + "10"], counts, depth=4)
    for s, r in [(((ident, ident), leaf), "0"), ((ident, (ident, leaf)), "")]:
        plan = path(s, [r])
        lift_run(plan, run(plan[-1][2]), counts)
    # The operand is only one variable. Its old binder survives.
    dup = ((0, 0),)
    s = ((((dup, 0), leaf),), ident)
    plan = path(s, ["000"])
    out = plan[-1][2]
    final = run(out)
    _, _, code = lift_run(plan, final, counts)
    w, _ = expand(final)
    x, y = ("-", "0000"), ("-", "0001")
    assert x in w and y in w
    assert code[x][0] == code[y][0] and code[x] != code[y]
    counts["open control"] += 1
    # In a closed copy the lambda is copied too. The two candidate
    # variables have different binders even though their origins coincide.
    s = ((dup, ident), leaf)
    plan = path(s, ["0"])
    out = plan[-1][2]
    lift_run(plan, run(out), counts)
    code = blocks(s, "0", out)
    nodes = dict(positions(out))
    assert code["-", "000"][0] == code["-", "010"][0]
    assert binder(nodes, "000") != binder(nodes, "010")
    counts["closed control"] += 1


def main():
    if not __debug__:
        raise SystemExit("assertions required")
    counts = Counter()
    controls(counts)
    print("controls", dict(sorted(counts.items())))
    assert counts["turns with wrong naive prelude"] and counts["nontrivial reverse blocks"]
    random_counts = Counter()
    samples(random.Random(251225), 12_000, random_counts)
    print("samples", dict(sorted(random_counts.items())))


if __name__ == "__main__":
    main()
