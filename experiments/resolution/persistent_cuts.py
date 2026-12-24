"""KAM controls for the old-argument test in persistent-cuts.md.

Finite traces of ordinary lambda terms, with no sharing or memoization.
Run with Python 3.12 without -O. These are tests of the argument, not
a fixed point counter or an algorithm for boundedness.
"""

from collections import defaultdict
from dataclasses import dataclass


def lam(names, term):
    for name in reversed(names.split()):
        term = ("abs", name, term)
    return term


def app(term, *args):
    for arg in args:
        term = ("app", term, arg)
    return term


@dataclass(frozen=True)
class Event:
    kind: str
    time: int           # displays before this event
    height: int         # pending stack before this event
    source: int = -1    # allocating push for a pop or a lookup
    label: str = ""     # binder name (for reading the examples)


def trace(term, path, limit=200_000):
    """Descend at free or neutral heads, with zero-based operand choices."""
    env, stack, events = {}, [], []
    displayed = 0
    while len(events) < limit:
        h = len(stack)
        if isinstance(term, str):
            if term in env:
                i, value = env[term]
                events.append(Event("use", displayed, h, i, term))
                term, env = value
            else:
                events.append(Event("show", displayed, h, label=term))
                if displayed == len(path):
                    return events
                i, (term, env) = stack[-1 - path[displayed]]
                stack = []
                displayed += 1
        elif term[0] == "app":
            stack.append((len(events), (term[2], env)))
            events.append(Event("push", displayed, h))
            term = term[1]
        else:
            _, name, term = term
            env = env.copy()
            if stack:
                i, value = stack.pop()
                env[name] = (i, value)
                events.append(Event("pop", displayed, h, i, name))
            else:
                env.pop(name, None)
                events.append(Event("fresh", displayed, h, label=name))
    raise RuntimeError("trace budget exhausted")


def bundles(events):
    """Index by push visit, not by syntax, binder name or value."""
    pops, reads = {}, defaultdict(list)
    for i, e in enumerate(events):
        if e.kind == "pop":
            assert e.source not in pops and events[e.source].kind == "push"
            pops[e.source] = i
        if e.kind == "use":
            assert e.source in pops
            reads[e.source].append(i)
    return {p: (p, l, *reads[p]) for p, l in pops.items()}


def projected_trace(events, delete):
    """Drop exactly the indicated bundles and reindex surviving references."""
    killed = {v for p in delete for v in bundles(events)[p]}
    ids = {v: i for i, v in enumerate(v for v in range(len(events)) if v not in killed)}
    return [(e.kind, e.time, e.height, -1 if e.source < 0 else ids[e.source])
            for i, e in enumerate(events) if i in ids]


def alias_test(n, r, s):
    # (lambda x0. (lambda x1. ... f x_last) x0) a.
    # Delete one stretch of the chain on either side.
    def aliases(indices):
        v = "a"
        pairs = []
        for i in indices:
            w = f"x{i}"
            pairs.append((w, v))
            v = w
        term = app("f", v)
        for w, v in reversed(pairs):
            term = app(lam(w, term), v)
        return term

    events = trace(aliases(range(n)), [0])
    groups = bundles(events)
    assert len(groups) == n
    assert [g[-1] for g in groups.values()] == sorted(
        [g[-1] for g in groups.values()], reverse=True)
    order = list(groups)
    left, right = set(range(r)), set(range(n - r, n))
    for side in (left, right):
        actual = trace(aliases(i for i in range(n) if i not in side), [0])
        assert projected_trace(events, [order[i] for i in side]) == projected_trace(actual, [])
    # Match the two identical projections in time order.
    def kept(side):
        gone = {v for i in side for v in groups[order[i]]}
        return [v for v in range(len(events)) if v not in gone]
    edges = dict(zip(kept(left), kept(right), strict=True))
    for src, dst in edges.items():
        if src in groups:
            assert tuple(edges[v] for v in groups[src]) == groups[dst]
            assert src > dst and groups[src][-1] < groups[dst][-1]
    # At every further projection, retain just the consecutive edges.
    for j in range(s):
        expected = max(0, n - (j + 1) * r)
        assert sum(v in groups for v in edges) == expected
        edges = {i: k for i, k in edges.items() if k in edges}


def longest(values):
    lengths = []
    for i, x in enumerate(values):
        lengths.append(1 + max((lengths[j] for j in range(i) if values[j] < x), default=0))
    return max(lengths, default=0)


def widths(events):
    """Maximum increasing and decreasing width for a single finite run."""
    stored = bundles(events)
    shapes = [(e.kind, e.time, e.height) for e in events]
    info = [(g, tuple(shapes[i] for i in g)) for g in stored.values() if len(g) > 2]
    result = (0, 0)
    for cut in range(len(events)):
        blocks = defaultdict(list)
        for g, sig in info:
            if g[1] < cut < g[-1] and cut not in g:
                k = next(i for i, t in enumerate(g) if t > cut)
                blocks[sig, k].append(g[k])
        for reads in blocks.values():
            result = (max(result[0], longest(reads)), max(result[1], longest(reads[::-1])))
    return result


def forward_test(n):
    # Removing a leading or trailing binder and reducing its supplied I
    # below f gives the same chain of n-1 calls to separately stored I's.
    def make(k):
        a = "z"
        for i in reversed(range(k)):
            a = app(f"x{i}", a)
        term = app("f", a)
        for i in reversed(range(k)):
            term = app(lam(f"x{i}", term), lam("w", "w"))
        return term

    run = trace(make(n), [0])
    groups = bundles(run)
    binders = [p for p, g in groups.items() if run[g[1]].label.startswith("x")]
    uses = [p for p, g in groups.items() if run[g[1]].label == "w"]
    assert len(binders) == len(uses) == n
    assert [groups[p][-1] for p in binders] == [p + 1 for p in uses]
    target = projected_trace(trace(make(n-1), [0]), [])
    for i in (0, n-1):
        assert projected_trace(run, [binders[i], uses[i]]) == target
    assert widths(run)[0] >= n


def examples(n):
    # A self-call uses the original binding again at every later display.
    d = lam("d s", app("f", app("d", "d", "s")))
    run = trace(app(d, d, "t"), [0] * n)
    old = min(i for i, e in enumerate(run) if e.kind == "pop" and e.label == "d")
    assert [e.time for e in run if e.source == run[old].source and e.kind == "use"] == list(range(1, n+1))
    w = widths(run)
    assert max(w) <= 2
    # In a *single* finite term, select n successor nodes and one side node.
    # Count down before showing f, passing a new alias of a every time.
    zero = lam("z s", "z")
    succ = lam("b z s", app("s", "b"))
    q = lam("q n a", app("n", app("f", "a"), lam("m", app("q", "q", "m", "a"))))
    g = lam("d n", app("g", app(q, q, "n", "z"), app("d", "d", app(succ, "n"))))
    run2 = trace(app(g, g, zero), [1] * n + [0, 0])
    assert [e.label for e in run2 if e.kind == "show"] == ["g"] * (n + 1) + ["f", "z"]
    v = widths(run2)
    assert v[1] >= n + 1
    return w, v


def main():
    checks = 0
    for n in range(2, 26):
        forward_test(n)
        for r in range(1, n):
            alias_test(n, r, n + 1)
            checks += 1
    print("alias comparisons", checks, "forward comparisons", 24)
    for n in (1, 2, 4, 8, 16, 32):
        a, b = examples(n)
        print(n, "late reuse", a, "countdown", b)


if __name__ == "__main__":
    main()
