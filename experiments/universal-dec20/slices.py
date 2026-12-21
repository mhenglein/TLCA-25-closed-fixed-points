"""Small independent controls for §§228–233.

Use abstract equivalence classes for the packet graph and the word register.
Actual finite wait examples below are de Bruijn terms. Neither model computes
an unbounded waiting time, β-inequality, or a program fixed point.
"""
from collections import Counter
from itertools import product

from cuts import I, O, app, lam
from recurrent import count, fire

stats = Counter()


def partitions(xs):
    if not xs:
        yield ()
        return
    for p in partitions(xs[:-1]):
        for i in range(max(p, default=-1)+2):
            yield p+(i,)


def packets(p, same):
    """Use equality of every field, including the last, to build a graph."""
    adj = {}
    for i, j in product(p, repeat=2):
        for x, z in ((i, 0), (j, 0 if same else 1)):
            a, b = (0, x), (1, i, j, z)
            adj.setdefault(a, set()).add(b)
            adj.setdefault(b, set()).add(a)
    def reaches(x):
        todo, seen = [(0, x)], set()
        while todo:
            u = todo.pop()
            if u not in seen:
                seen.add(u)
                todo.extend(adj[u])
        return frozenset(seen)
    return [reaches(x) for x in p]


def classify():
    for p in partitions(range(5)):
        raw, merged = packets(p, False), packets(p, True)
        assert len(set(merged)) == 1
        for i, j in product(range(len(p)), repeat=2):
            assert (raw[i] == raw[j]) == (p[i] == p[j])
            stats["packet_pairs"] += 1
        stats["partitions"] += 1
        if len(set(raw)) > 1:
            stats["collision_control"] += 1
        # A positive test in the larger theory sees the entire class.
        # Count genuine names separately, with duplicate prints.
        for flags in product(range(2), repeat=len(p)):
            accepted = {raw[i] for i, flag in enumerate(flags) if flag}
            lifted = {merged[i] for i, flag in enumerate(flags) if flag}
            actual = {t for t, u in zip(raw, merged)
                      if u == merged[0] and t in accepted}
            assert len(actual) == len({x for x, f in zip(p, flags) if f})
            assert (merged[0] in lifted) == bool(actual)
            stats["subsets"] += 1
            if actual and raw[0] not in actual:
                stats["spurious"] += 1


def word(t):
    # A finite prefix followed by infinitely many copies of its last letter.
    while len(t) > 1 and t[-2] == t[-1]:
        t = t[:-1]
    return t


def check_words():
    domain = {word(t) for t in product(range(2), repeat=7)}
    for table in range(256):
        def letter(t):
            a, b, c = (t + (t[-1],)*2)[:3]
            return table >> (4*a+2*b+c) & 1
        for h, x in product(range(2), domain):
            y = x
            for _ in range(7):
                y = word((letter(y), h)+y)
                assert (y == x) == (x == (h,) and letter(x) == h)
                stats["periods"] += 1
                stats["returns"] += int(x == y)
    # A cyclic four-letter tail with a phase. This control is outside
    # the eventually constant promise. Use the same two-cell step.
    def rotate(t):
        assert t[-2:] == (t[2], 0)
        return (t[2], 0)+t[:2]
    x = (1, 0, 0, 0)
    assert rotate(x) != x and rotate(rotate(x)) == x


def replay_switch():
    # Delayed success by I redexes. O itself has just one step to O.
    assert fire(O, ()) == O
    k = lam(2, 1)
    assert I != k
    for delay in range(13):
        for size in range(2, 8):
            reply = lam(1, I)
            for _ in range(delay):
                reply = app(I, reply)
            args = [lam(i, 0) for i in range(1, size+1)]
            initial = [app(reply, arg) for arg in args]
            reached = set()
            for u in initial:
                for _ in range(delay):
                    u = fire(u, (0,))
                reached.add(fire(u, ()))
            assert reached == {I}
            backups = set(args[1:])
            assert len(reached | backups) == size
            # Replacing the reply with the exact loop gives literal
            # terms with no possible reduct other than themselves.
            waiting = {app(O, arg) for arg in args}
            assert len(waiting) == size
            assert all(fire(u, (0,)) == u for u in waiting)
            stats["schedules"] += 1


def cover_test():
    for stop in (False, True):
        # I, the wait, a repeated spelling of I, the backup K.
        vals = (0, int(not stop), 0, 2)
        prints = range(4 if stop else 3)
        seen = {vals[i] for i in prints}
        assert len(seen) == 2
        for length in range(1, 6):
            for ls in product(prints, repeat=length):
                ans = {vals[i] for i in ls}
                match = ans <= set(vals[:2])
                if ans == seen:
                    assert match != stop
                    stats["complete"] += 1
                elif match == stop:
                    stats["unsound_without_cover"] += 1
        # A common operation, even chosen separately for each pair,
        # cannot have two unequal returns after collapse.
        for dim in (1, 2):
            tuples = set(product((0, 1), repeat=dim))
            indexes = {tpl: i for i, tpl in enumerate(sorted(tuples))}
            for vector in product(range(3), repeat=len(indexes)):
                for t, u in product(tuples, repeat=2):
                    def out(v):
                        return vector[indexes[tuple(vals[i] for i in v)]]
                    m, n = out(t), out(u)
                    if {m, n} == {0, 1}:
                        assert not stop
                        stats["would_trigger"] += 1
                    elif m != n:
                        assert not stop and 2 in (m, n)
                        stats["third"] += 1
                    stats["return_cases"] += 1


if __name__ == "__main__":
    classify()
    check_words()
    replay_switch()
    cover_test()
    assert min(stats[k] for k in ("returns", "spurious", "collision_control",
                                  "unsound_without_cover", "would_trigger",
                                  "third")) > 0
    print(dict(sorted(stats.items())), "named", count["named"])
