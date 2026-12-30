"""Finite control separating historical starts from surviving marks.

This is deliberately an abstract residual graph, not a lambda-calculus
counterexample.  It checks the important distinction in the saturated case:
one historical old opening can be counted even when a later neutral step
changes the displayed residual lineage.  The historical count and literal
depth are the relevant quantities; final-mark survival is stronger and is
not needed here.
"""

from collections import defaultdict, deque
from itertools import product


states = ("x", "R", "U", "pending", "bad", "good", "join", "P")
edges = {
    "x": ("R", "U"),          # shortest x-reading and B0
    "R": ("join",),           # x's reading can join after projection
    "U": ("pending", "good"), # old-opening branch and independent U minimum
    "pending": ("bad",),      # neutral completion replaces the mark
    "bad": ("join",),
    "good": ("join",),
    "join": (),
    "P": (),
}

# A2 is reached by the independent shortest U branch and by `bad`; `bad`
# is intentionally not itself the marked old opening.  It has the same
# height as A2 because the neutral step changes lineage, not depth.
levels = {"x": 1, "R": 1, "U": 2, "pending": 2, "bad": 2,
          "good": 2, "join": 2, "P": 0}
A = {0: {"P"}, 1: {"R"}, 2: {"good", "bad", "join"}}


def reach(src):
    seen = {src}
    todo = deque([src])
    while todo:
        u = todo.popleft()
        for v in edges[u]:
            if v not in seen:
                seen.add(v)
                todo.append(v)
    return seen


def common_descendant(a, b):
    return bool(reach(a) & reach(b))


def height(src):
    hits = [n for n, targets in A.items() if reach(src) & targets]
    return min(hits) if hits else None


def main():
    # Height is exactly the declared minimum and is nondecreasing on edges.
    assert {s: height(s) for s in states} == levels
    for u, vs in edges.items():
        for v in vs:
            assert levels[u] <= levels[v], (u, v)

    # Every pair of reducts has a common reduct: this finite graph is
    # Church-Rosser at the abstract residual level.
    for s in states:
        rs = sorted(reach(s))
        for a, b in product(rs, repeat=2):
            assert common_descendant(a, b), (s, a, b)

    q, h = 8, levels["x"]
    d = levels["U"] - h
    assert d == 1 == (q + 7) // 8  # q <= 8 and saturated

    # The unique shortest x-reading is x -> R.  Its chosen residual
    # projection across B0 is U -> pending -> bad.  The first edge is one
    # historical old start, but the neutral completion leaves no old-origin
    # mark; `bad` is nevertheless a shortest-depth A2 endpoint.
    assert reach("x") & A[h] == {"R"}
    projected = ("U", "pending", "bad")
    assert levels[projected[-1]] == h + d
    assert projected[-1] in A[h + d]
    historical_starts = 1
    surviving_old_marks = 0
    assert historical_starts == d
    assert surviving_old_marks < historical_starts

    # Independently, U has a shortest reading U -> good at the same depth.
    assert "good" in A[h + d]
    assert height("U") == h + d
    print("PASS saturated historical-start control")
    print({"q": q, "h": h, "d": d, "ceil_q_over_8": (q + 7) // 8,
           "projected_endpoint": projected[-1],
           "historical_starts": historical_starts,
           "surviving_old_marks": surviving_old_marks,
           "u_shortest_endpoint": "good"})


if __name__ == "__main__":
    main()
