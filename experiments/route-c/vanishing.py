"""Finite controls for notes/route-c-vanishing.md. No beta decision oracle."""
from itertools import product


def schedule(times, stale=False):
    """0 means absent. At a tie, process smaller machine indices first."""
    dead = set()
    for s, i in sorted((s, i) for i, s in enumerate(times) if s):
        earlier = [t for t in times[:i] if t <= s]
        base = 1 + max([i] + ([] if stale else earlier))
        dead.update(range((i + 1) * base + 1, s + 1))
    return dead


def clock():
    cases = 0
    for times in product((0, 1, 2, 4, 7, 11, 19, 34, 50), repeat=5):
        dead = schedule(times)
        recovered = []
        for i, s in enumerate(times):
            start = 1 + max([i] + recovered)
            b = (i + 1) * start
            assert dead.isdisjoint(range(start, b + 1))
            end = b + 1
            while end in dead:
                end += 1
            # This search only returns a bound, not a designated live row.
            end += (i + 1) % 3
            recovered.append(s if s <= end else 0)
        assert tuple(recovered) == times
        cases += 1
    # Frozen cutoffs can lose an entire protected interval after a late halt.
    assert 5 in schedule((4, 10), stale=True)
    assert 5 not in schedule((4, 10))
    return cases


class Links:
    def __init__(self):
        self.parent = {}

    def root(self, x):
        while x in self.parent:
            x = self.parent[x]
        return x

    def link(self, x, y):
        x, y = self.root(x), self.root(y)
        if x != y:
            self.parent[x] = y

    def same(self, x, y):
        return self.root(x) == self.root(y)


def graph(answers, dead, hooks, fresh=True):
    # Three transcript lists with overlapping negative queries.
    # An answer is true exactly when the corresponding pair agrees.
    lists = [(0,), (0, 1), (1, 0, 1)]
    collisions = [any(answers[j] for j in js) for js in lists]
    code, bridge = Links(), Links()
    for i, js in enumerate(lists):
        for k, j in enumerate(js):
            for bit in (0, 1):
                value = 0 if answers[j] else bit
                code.link(("a", i, bit), ("test", i, k, value))
    for i, collision in enumerate(collisions):
        assert code.same(("a", i, 0), ("a", i, 1)) == collision

    def label(i, bit):
        return ("base", code.root(("a", i, bit)))

    for t, (i, n) in enumerate(hooks):
        for bit in (0, 1):
            value = 0 if dead[n] else bit
            bridge.link(label(i, bit), ("via", t if fresh else n, value))
    ok = all(bridge.same(label(i, b), label(j, c)) == (label(i, b) == label(j, c))
             for i, b, j, c in product(range(3), range(2), range(3), range(2)))
    return ok, all(not dead[n] or collisions[i] for i, n in hooks)


def bridges():
    cases = 0
    for bits in product((False, True), repeat=10):
        hooks = [divmod(t, 2) for t, on in enumerate(bits[4:]) if on]
        ok, sound = graph(bits[:2], bits[2:4], hooks)
        assert ok == sound
        cases += 1
    # One shared bridge for two transcripts can connect two distinct labels.
    assert graph((0, 0), (0, 0), [(0, 0), (1, 0)], False) == (False, True)
    # Checking only one negative query can reject a sound transcript rule.
    assert graph((0, 1), (1, 0), [(1, 0)]) == (True, True)
    assert graph((0, 1), (1, 0), [(0, 0)]) == (False, False)
    return cases


def supports():
    # A serial chain can require all rows in a block.
    cases = 0
    for bits in product((False, True), repeat=6):
        for support in product((False, True), repeat=6):
            g = Links()
            for n, (dead, used) in enumerate(zip(bits, support)):
                if dead or used:
                    g.link(n, n + 1)
            if g.same(0, 6) and not all(bits):
                assert any(used and not dead for dead, used in zip(bits, support))
            cases += 1
    return cases


if __name__ == "__main__":
    print(f"{clock()} schedules, {bridges()} bridge diagrams, {supports()} supports")
