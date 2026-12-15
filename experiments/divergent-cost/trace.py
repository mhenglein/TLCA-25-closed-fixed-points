"""Match stack intervals across beta and check the gate tree arithmetic."""
from functools import lru_cache
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
lab = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, I, K, O, one, redex, walk, need = (
    lab[k] for k in ("app", "lam", "I", "K", "omega", "one", "redex", "walk", "need"))


def machine(t):
    # Events keep the position in the original term after an environment jump.
    stack, env, path = [], (), ()
    while True:
        if isinstance(t, int):
            yield "v", len(stack), path
            t, env, path = env[t]
        elif len(t) == 2:
            yield "+", len(stack), path
            stack.append((t[1], env, path+(1,)))
            t, path = t[0], path+(0,)
        elif not stack:
            yield "end", 0, path
            break
        else:
            yield "-", len(stack), path
            env = (stack.pop(),) + env
            t, path = t[0], path+(0,)


def interval_table(events):
    opened, result = [], {}
    for i, (op, h, _) in enumerate(events):
        need(h == len(opened), "stack accounting")
        if op == "+":
            opened.append((i, 1))
        if op == "-":
            start, peak = opened.pop()
            result[start] = i, peak, i+1-start
            if opened:
                parent, p = opened[-1]
                opened[-1] = parent, max(p, peak+1)
    return result


def compare(t, p, cap):
    after = one(t, p)
    r = t
    for index in p:
        r = r[index]
    marked = {p, p+(0,)}
    for path, node in walk(r[0][0]):
        if isinstance(node, int):
            a, depth = r[0][0], 0
            for i in path:
                depth += len(a) == 1
                a = a[i]
            if node == depth:
                marked.add(p+(0, 0)+path)
    orig = []
    for event in machine(t):
        orig.append(event)
        if len(orig) == cap:
            break
    keep = [i for i, e in enumerate(orig) if e[2] not in marked]
    need(keep and keep[0] < 4, "no surviving start")
    proj = []
    it = machine(after)
    for i in keep:
        a = next(it)
        need(a[:2] == orig[i][:2], "different projection")
        proj.append(a)
    for i, j in zip(keep, keep[1:]):
        need(j-i <= 4, "gap")
        need(min(e[1] for e in orig[i:j+1]) == min(orig[i][1], orig[j][1]),
             "changed minimum between surviving steps")
    source = interval_table(orig)
    target = interval_table(proj)
    checked = 0
    for k, (q, h, length) in target.items():
        v, s, size = source[keep[k]]
        need(v == keep[q] and h <= s <= h+1 and length <= size <= 4*length,
             "interval bounds")
        checked += 1
    active = set(keep)
    for i, (j, h, _) in source.items():
        need((i in active) == (j in active), "partial push")
        need(i in active or h == 1, "lost a tall interval")
    return checked, len(orig)


@lru_cache(maxsize=None)
def terms(n, d):
    if n == 1:
        return tuple(range(d))
    return (tuple((b,) for b in terms(n-1, d+1)) +
            tuple((x, y) for i in range(1, n-1)
                  for x in terms(i, d) for y in terms(n-1-i, d)))


@lru_cache(maxsize=None)
def trees(n):
    if n == 1:
        return (0,)
    return tuple((x, y) for i in range(1, n) for x in trees(i) for y in trees(n-i))


def shape(t):
    if t == 0:
        return 1, 0
    m, h = shape(t[0])
    n, k = shape(t[1])
    return m+n, max(h+1, k)


def program(t):
    d = lam(3, app(0, app(2, 2, 1, t)))
    return app(d, d, app(O, app(I, I)), I)

def gates():
    from collections import Counter
    count = visits = whole = inside = 0
    examples = []
    for m in range(2, 7):
        for tree in trees(m):
            _, r = shape(tree)
            terms_seen = []
            groups = []
            for e in machine(program(tree)):
                if e[:2] == ("+", 0):
                    if len(groups) == 12:
                        break
                    groups.append([])
                groups[-1].append(e)
                need(len(groups[-1]) < 100000, "gate cap")
            need(len(groups) == 12, "short run")
            sizes = [4]
            count += 1
            row = []
            for j in range(6):
                setup, block = groups[2*j:2*j+2]
                visits += len(setup)+len(block)
                need(max(s for _, s, _ in interval_table(setup).values()) == 3, "setup")
                table = interval_table(block)
                need(len(block) == sizes[j] and table.pop(0) == (
                    sizes[j]-2, 1+j*r, sizes[j]-1), "whole interval")
                whole += 1
                row.append([1+j*r, sizes[j]-1])
                # Each substitution of the tree makes m copies of the old state.
                want = Counter()
                for i in range(j):
                    for l, s in terms_seen:
                        want[1+s+r*i, l*sizes[i]-1] += m**(j-i-1)
                need(want == Counter((s, w) for _, s, w in table.values()),
                     "all internal heights and lengths")
                inside += len(table)
                sizes.append(m*sizes[-1]+1)
                if j == 0:
                    terms_seen = [shape(t[0]) for _, t in walk(tree) if isinstance(t, tuple)]
            if r == 1 or (m == 4 and r == 3):
                examples.append([m, r, row[-1]])
    return dict(trees=count, gates=whole, internal=inside,
                machine_visits=visits, generation_five=examples)


def checks():
    comparisons = intervals = visits = 0
    small = [t for n in range(2, 10) for t in terms(n, 0)]
    samples = [program(tree) for m in range(2, 6) for tree in trees(m)]
    # Also test these computations with one or two permanent pushes.
    samples += [app(t, K) for t in samples]
    samples += [app(t, O) for t in samples]
    for parent, cap in ((small, 250), (samples, 800)):
        for t in parent:
            for pos, u in walk(t):
                if redex(u):
                    n, b = compare(t, pos, cap)
                    intervals += n
                    visits += b
                    comparisons += 1
    # Equal endpoint heights need not preserve a frame.
    same = [1, 2, 1]
    replaced = [1, 0, 1]
    need(same[::2] == replaced[::2] and min(same) != min(replaced), "minimum")
    return dict(comparisons=comparisons, matched=intervals, replay_visits=visits)


def trace():
    return {**gates(), **checks()}


if __name__ == "__main__":
    out = root / "results/divergent-cost/trace.json"
    result = trace()
    print(json.dumps(result, sort_keys=True))
    need(result == json.loads(out.read_text()), "stored result differs")
