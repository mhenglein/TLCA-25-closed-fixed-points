"""Count commuting pairs and invariant f-cycles by subsets and explicit powers."""
from itertools import combinations, product


def audit():
    count = 0
    for n in range(1, 5):
        points = range(n)
        maps = list(product(points, repeat=n))
        subsets = [frozenset(s) for k in range(1, n+1) for s in combinations(points, k)]
        for f in maps:
            powers = [tuple(points)]
            for _ in points:
                powers.append(tuple(f[x] for x in powers[-1]))
            cycles = [s for s in subsets if all(
                powers[len(s)][x] == x and {p[x] for p in powers[:len(s)]} == s
                for x in s)]
            for g in maps:
                if tuple(f[x] for x in g) != tuple(g[x] for x in f):
                    continue
                for s in cycles:
                    if {g[x] for x in s} <= s:
                        assert sum(all(p[x] == g[x] for x in s)
                                   for p in powers[:len(s)]) == 1
                        count += 1
    print("Distinct commuting map pair and invariant cycle cases", count)


if __name__ == "__main__":
    audit()
