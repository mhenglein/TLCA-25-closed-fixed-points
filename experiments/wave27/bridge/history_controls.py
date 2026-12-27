"""Finite controls for W27. No simulation of beta conversion is assumed."""
from itertools import combinations, product


def roots(edges, vertices):
    # Recompute reachability independently rather than incrementally merging.
    def component(x):
        seen = {x}
        while True:
            new = seen | {b for e in edges if e and seen.intersection(e) for b in e}
            if new == seen:
                return min(seen)
            seen = new
    return tuple(map(component, vertices))


def reply_checks():
    vertices = range(4)
    pairs = list(combinations(vertices, 2))
    options = [None] + pairs
    schedules = compared = pinned = unsettled = 0
    # The first three points are fixed. The rest are transient or cyclic.
    f = [0, 1, 2, 4, 3, 5]
    for schedule in product(options, repeat=4):
        schedules += 1
        table = [roots(schedule[:t], vertices) for t in range(5)]
        n = len(table)-1
        last = table[n]

        def at(i, time, reply):
            # Execute only a finite prefix, starting at an arbitrary depth.
            j, label = max(-time, 0), i
            while j < n:
                label = table[j][label]
                if not label:
                    return 0
                label = table[j+1][label]
                j += 1
            y = reply.get(table[n][label], 0)
            for _ in range(n+time):
                y = f[y]
            return y

        for i, j in pairs:
            if last[i] == last[j]:
                # Test even an uncontrolled future that is not fixed.
                for t in range(-n, 3):
                    future = {k: 3 for k in vertices if k}
                    assert at(i, t, future) == at(j, t, future)
                    pinned += 1
                continue
            reply = {last[i]: 0, last[j]: 1} if last[j] else {last[i]: 1, 0: 0}
            for t, s in product(range(-n, 3), repeat=2):
                assert at(i, t, reply) != at(j, s, reply)
                compared += 1
        for i, v, t in product(vertices, range(3), range(-n, 3)):
            if last[i]:
                reply = {last[i]: int(v == 0)}
                assert at(i, t, reply) != v
                unsettled += 1
    print("schedules", schedules, "separated", compared, "merged", pinned,
          "fixed-list exclusions", unsettled)


def pump_checks():
    # Exhaust every transition table of size at most five, not just
    # permutations. A repeated state can lie behind a transient prefix.
    checked = 0
    early = None
    for size in range(1, 6):
        for f in product(range(size), repeat=size):
            for start in range(size):
                path = [start]
                for _ in range(3*size):
                    path.append(f[path[-1]])
                for n in range(size, 2*size+1):
                    assert path[n] in path[n+1:n+1+size]
                    checked += 1
                if size > 1 and path[0] not in path[1:] and early is None:
                    early = (f, start)
    assert early is not None
    print("pump bounds", checked, "negative control at depth zero", early)


if __name__ == "__main__":
    reply_checks()
    pump_checks()
