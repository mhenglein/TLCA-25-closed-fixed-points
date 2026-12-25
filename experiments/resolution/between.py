"""What can intervene between ordered, matched uses?

Python 3.12 without -O. Raw execution uses De Bruijn indices. A second
test evaluates a saved closure with the original stack left opaque.
"""
from collections import Counter, defaultdict
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from first_choice import Walk, family
from earliest_call import paired
from walk_words import Limit, contract, kind, lift, random_term, run


def split():
    """Two calls to one copying redex, all ordinary actions move."""
    ident = (("f", 0),)

    def eta(v):
        return ((lift(v, 1), 0),)

    def send(i, z):
        return (((1 - i, lift(z, 2)),),)

    def choose(s, e):
        f, g = (((1, send(i, 0)),) for i in (0, 1))
        return ((((lift(s, 1), f), g),), e)

    def outer(v):
        return (((((1, eta(0)), eta(0)),), lift(v, 1)),)

    def calls():
        return (0, send(0, (0, send(1, "r"))))

    m = (((choose(1, outer(eta(0))),), ident),)
    n = (choose(0, 1),)
    x = ((((calls(),), n),), m)
    y = ((calls(),), (choose(0, outer(ident)),))

    def code(t):
        return t.translate(str.maketrans("lbr", "001"))

    p = "lbrb lb lb lbl lb lb lbrbbr lbrbbrl lbrbbr lbrbbr rb rbrbrb".split()
    q = ["", "rbrblb"]
    for r in ("rbrblblrb", "rbrblbrb"):
        q.extend((r, r, r + "l", r, r, r))
    return x, list(map(code, p)), list(map(code, q)), y


class Inputs:
    """Recover old environments along the lexical parent edges."""

    def __init__(self, w):
        uses = defaultdict(lambda: defaultdict(list))
        self.uses = uses
        envs = []
        self.saved = {}
        segment = 0
        for i, e in enumerate(w.ev):
            j = w.prev[i]
            env = () if not i else envs[j]
            if j >= 0:
                u = w.ev[j]
                if u.action == "l":
                    env = (u.owner,) + env
                if u.action == "s" and kind(w.nodes[u.address]) == "l":
                    env = (-1,) + env
            envs.append(env)
            if e.action == "a":
                self.saved[i] = (e.address + "1", env)
            if e.action == "x":
                assert env[w.nodes[e.address]] == e.owner
                uses[e.owner][segment].append(i)
            if e.action == "s":
                segment += 1

    def opaque(self, w, a, b, limit):
        # No information about the particular supplied stack.
        # Old owners are integers, local arguments are closures.
        r, env = self.saved[a]
        need = 0
        stack, steps = [], []
        for _ in range(limit):
            val = w.nodes[r]
            act = kind(val)
            steps.append((act, r))
            if act == "a":
                stack.append((r + "1", env))
                r += "0"
            elif act == "l":
                if stack:
                    u = stack.pop()
                else:
                    u = None
                    need += 1
                env = (u,) + env
                r += "0"
            else:
                if isinstance(val, str):
                    break
                x = env[val]
                if x == b:
                    return steps, need, len(stack)
                if x is None or x == -1:
                    break
                r, env = self.saved[x] if isinstance(x, int) else x
        return None


def audit(w, counts):
    state = Inputs(w)
    uses = state.uses
    for a, by_segment in uses.items():
        for b, other in uses.items():
            if w.pop[b] >= a:
                continue
            pool = []
            for j, xs in by_segment.items():
                ys = other.get(j, [])
                for x, y in zip(xs, ys):
                    if x >= y:
                        continue
                    visits = [z for z in range(x + 1, y)
                              if w.ev[z].action == "x" and w.ev[z].owner in w.pending[x]]
                    pool.append((x, y, visits))
            if not pool:
                continue
            probe = state.opaque(w, a, b, len(w.ev))
            if len(pool) > 1:
                counts["more than one pair"] += 1
            for x, y, visits in pool:
                if visits:
                    assert probe is None
                    counts["input first"] += 1
                    if x in w.selected[y].values():
                        z = visits[0]
                        ws = [w.selected[y][p] for p in w.pending[z] if p in w.selected[y]]
                        assert len(ws) == 1
                        u, = ws
                        r = w.ev[u].owner
                        assert x < r < z < w.pop[r] < u < y
                        counts["new frame"] += 1
                    continue
                counts["old reference first"] += 1
                assert probe is not None
                steps, consumed, fresh = probe
                assert [(e.action, e.address) for e in w.ev[x + 1:y + 1]] == steps
                if not set(w.pending[x]) & set(w.pending[y]):
                    assert consumed == len(w.pending[x])
                    assert fresh == len(w.pending[y])
                    if fresh == consumed > 0:
                        counts["equal positive disjoint"] += 1


def alternative():
    x, p, q, y = split()
    w, paths = paired(x, p, q, "1", Counter())
    assert len(w.ev) == 107
    t, u = [i for i, e in enumerate(w.ev) if e.action == "s"]
    assert (t, u) == (52, 106)
    assert w.fork(t, u) == ((0, 19, 73), (2, 5, 59))
    out, ids = paths[0][-1]
    assert out.nodes[""] == y and out.fork(31, 64) == ((0, 3, 36),)
    for (steps, triple) in zip(paths, w.fork(t, u)):
        a, b = steps[-1]
        assert a.ev == out.ev
        assert tuple(b[i] for i in (0, 3, 36)) == triple
        assert [b[i] for i in (31, 64)] == [t, u]
    after, kept = paths[0][1]
    labels = [after.ev[kept.index(i)].address for i in (19, 73)]
    assert labels[0] != labels[1] and 2 in kept
    assert w.ev[19].address == w.ev[73].address
    assert w.ev[18].owner == 7 and w.ev[72].owner == 61
    assert w.ev[7].address == w.ev[61].address == p[0]
    assert w.ev[18].address != w.ev[72].address
    for first, later in [(5, 19), (59, 73)]:
        assert first in w.selected[later].values()
        z = next(i for i in range(first + 1, later) if w.ev[i].action == "x"
                 and w.ev[i].owner in w.pending[first])
        arg = next(j for j in w.pending[z] if j in w.selected[later])
        print("call, demand, new frame, use, partner", first, z, arg,
              w.selected[later][arg], later)
    counts = Counter()
    for steps in paths:
        for v, _ in steps:
            audit(v, counts)
    print("both scripts, including both endpoints", dict(counts))


def dropped_inspection():
    """Deleting an inspected application changes ordinals between retained uses."""
    ident = (0,)
    # let b = I in let a = b in b (I (a r))
    body = (1, (ident, (0, "r")))
    term = ((((body,), 0),), ident)
    root = "00001"

    class InspectOnce:
        # Keep the b and a lets and the call of b ordinary, then choose
        # the operand at I (a r). No other application is inspected.
        def __init__(self):
            self.pushes = 0

        def randrange(self, n):
            if n == 2:
                return 1
            assert n == 5
            self.pushes += 1
            return 0 if self.pushes == 4 else 1

    def trace(visits):
        segment, calls = 0, []
        for e in visits:
            if e.action == "s":
                segment += 1
            if e.action == "x" and e.owner in (0, 2):
                calls.append((e.owner, segment))
        return calls

    before = run(term, rng=InspectOnce())
    assert [e.address for e in before if e.action == "s" and e.child] == [root]
    after = run(contract(term, root))
    assert trace(before) == [(0, 0), (2, 1), (0, 1)]
    assert trace(after) == [(0, 0), (2, 0), (0, 0)]
    assert run(term, target=after, deleted=root) == run(term)
    print("inspection lost", trace(before), trace(after))


def forwards():
    counts = Counter()
    for d in range(1, 4):
        for n in range(1, 5):
            w, _ = paired(*family(d, n, 2), "1" * 40, Counter())
            audit(w, counts)
    print("forwarders", dict(counts))


def random_checks():
    rng = random.Random(251225)
    counts = Counter()
    for _ in range(18000):
        t = random_term(rng, 6)
        try:
            w = Walk(t, run(t, rng=rng))
        except Limit:
            counts["unknown"] += 1
            continue
        counts["completed"] += 1
        audit(w, counts)
    print("sample", dict(counts))


if __name__ == "__main__":
    assert __debug__
    alternative()
    dropped_inspection()
    forwards()
    random_checks()
