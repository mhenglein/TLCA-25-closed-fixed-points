"""Finite checks of the tagged call, prefix cut and deferred split.

Uses the actual D and two-pass SKI tree with a small body a e (a x).
There is no list generator in that test. Emit focused Lean with --stdin.
"""
from pathlib import Path
import json
import runpy
import sys

base = Path(__file__).resolve().parents[1]
lib = runpy.run_path(str(base / "regular-separation/probe.py"))
app, lam, walk, one, redex, need, I, K = (
    lib[k] for k in "app lam walk one redex need I K".split())
J = lam(2, app(1, 0))
C = lam(3, app(2, 0, app(1, 0)))
D = lam(2, app(0, J, I, I, I, app(0, J, C, K, I, 1, app(1, 1, 0))))
double = app(D, D)
body = lam(3, app(0, 2, app(0, 1)))


def bracket(x):
    if isinstance(x, tuple):
        return app("s", bracket(x[0]), bracket(x[1]))
    if isinstance(x, int):
        return "i" if x == 0 else app("k", x-1)
    return app("k", x)


def tree(x):
    if isinstance(x, int):
        return x
    if len(x) == 1:
        return bracket(tree(x[0]))
    return app(tree(x[0]), tree(x[1]))


def encode(x):
    if isinstance(x, str):
        return {"s": 2, "k": 1, "i": 0}[x]
    return app(3, encode(x[0]), encode(x[1]))


Q = lam(4, encode(app("s", "i", "i", "i", app("k", "i", "i"), tree(body))))
P = app(double, Q)
payload = (0, 1, 1)
tag = (0, 0, 1)


def nest(t, n):
    for _ in range(n):
        t = lam(1, app(0, D, app(0, t)))
    return t


def get(t, p):
    for j in p:
        t = t[j]
    return t


def backward(u, p, pos, widths):
    """Project a node, not merely an initial segment of its path."""
    if pos[:len(p)] != p:
        return pos, widths
    v = get(u, p)[0][0]
    depth = 0
    j = len(p)
    while True:
        if v == depth:   # the variable was replaced by this operand
            return (p + (1,) + pos[j:],
                    widths[:len(p)] + (sum(widths[len(p):j]),) + widths[j:])
        if j == len(pos):
            return (p + (0, 0) + pos[len(p):],
                    widths[:len(p)] + (0, 0) + widths[len(p):])
        depth += len(v) == 1
        v = v[pos[j]]
        j += 1


def display(n, early):
    t, steps = P, []
    target = nest(P, n)
    todo = n

    def fire(p):
        nonlocal t, todo
        steps.append((t, p))
        if get(t, p) == double:
            todo -= 1
        t = one(t, p)  # checks against independent fresh-name substitution

    while t != target and len(steps) < 3000:
        if todo and (early or t == nest(P, n-todo)):
            hits = [p for p, u in walk(t) if u == double]
            need(len(hits) == 1, "lost unique waiting call")
            fire(hits[0])
        else:
            fire(next(p for p, u in walk(t) if u != double and redex(u)))
    need(t == target and todo == 0, "display limit or wrong endpoint")
    # Trace the last tag with (i) unit widths, (ii) unequal widths.
    for val in (1, 3):
        pos = payload * (n-1) + tag
        init = tuple(val+i for i in range(n-1))
        widths = tuple(j for x in init for j in (0, 0, x)) + (0, 0, 0)
        need(get(t, pos) == D, "missing tag")
        for u, p in reversed(steps):
            pos, widths = backward(u, p, pos, widths)
            need(get(u, pos) == D, "tag binder moved to another term")
            need(all(k == 1 or not w for k, w in zip(pos, widths, strict=True)),
                 "positive weight on a left edge")
        need(pos == (0, 1) and widths == (0, sum(init)), "wrong old edge")
    return len(steps)


def arithmetic(limit):
    count = short = strict = 0
    for m in range(2, 10):
        for M in range(0, 12):
            for d in range(limit+1):
                # Smallest violating j by enumeration independently of formula.
                j = next(w for w in range(d, 2*d+1) if (m-1)*(w-d) >= d-M)
                need(j == d + max(0, (d-M+m-2)//(m-1)), "threshold")
                need((m-1)*j <= m*d+(m-2), "weak threshold")
                count += 1
                if d <= M:
                    need(j == d, "walk covers threshold")
                    continue
                need(j > d, "tag not shared")
                for e in range(d, d+2):
                    short += 1
                    if e < m:
                        need(e <= j, "exposed binder overlooked")
                    else:
                        need(e-m < d and j >= e, "lost descent")
                        need((m-1)*(j-e) >= (e-m)-M, "lost violation")
                for w in range(j):
                    need((m-1)*w < m*d, "weaker strict corollary")
                    strict += 1
    return dict(parameters=count, projections=short, strict=strict)


def late():
    data = []
    for N, n in [(11, 24), (53, 87), (123, 4096)]:
        cost = [k+21+max(2*n-2*k, 0) for k in range(2*n+1)]
        d = min(cost)
        need(cost.index(d) == n and cost.count(d) == 1 and d == n+21, "split")
        need(N+d < 10+2*n, "seed wins")
        data.append(dict(padding=N, first_split=n, depth=d, threshold=N+d))
    return data


def run():
    need([p for p, u in walk(P) if redex(u)] == [(0,)], "initial redex")
    steps = {mode: [display(n, early) for n in range(1, 4)]
             for mode, early in [("successive", False), ("under_binders", True)]}
    return dict(call_nodes=sum(1 for _ in walk(P)), reductions=steps,
                arithmetic=arithmetic(50), late=late())


if __name__ == "__main__" and not sys.argv[1:]:
    print(json.dumps(run(), indent=2))

LEAN = r"""
import Std
namespace MeetingPrefix
-- b = m-1. D d j means existence of a display with at least j matches.
variable (D : Nat → Nat → Prop) (b M : Nat)

theorem sharedPrefix (hb : 0 < b)
    (walk : ∀ d j, D d j → d ≤ j → d ≤ M → False)
    (cut : ∀ d j, D d j → M < d → d < j →
      d ≤ M ∨ ∃ e, e ≤ d+1 ∧ b+1 ≤ e ∧ D (e-(b+1)) (j-(b+1))) :
    ∀ d j, D d j → d ≤ j → M + b*(j-d) < d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro j h hj
    have hd : M < d := Nat.lt_of_not_ge (walk d j h hj)
    by_cases h0 : d = j
    · subst j
      simpa using hd
    rcases cut d j h hd (by omega) with hc | ⟨e, he, he', h'⟩
    · omega
    have small := ih (e-(b+1)) (by omega) (j-(b+1)) h' (by omega)
    have c : j-d ≤ (j-(b+1) - (e-(b+1))) + 1 := by omega
    have c' := Nat.mul_le_mul_left b c
    rw [Nat.mul_succ] at c'
    omega

theorem weak {d j : Nat} (walk : d ≤ j → M + b*(j-d) < d) (hd : 0 < d) :
    b*j < (b+1)*d := by
  rw [Nat.add_mul, Nat.one_mul]
  by_cases h : d ≤ j
  · have hh := walk h
    rw [Nat.mul_sub] at hh
    omega
  · have h' := Nat.mul_le_mul_left b (show j ≤ d by omega)
    omega

-- A direct sequence of k old choices and one departure, A = 1 + c.
inductive Exit (h c : Nat) : Nat → Nat → Prop where
  | raw {d} : h ≤ d+c → Exit h c d 0
  | old {d e k} : e ≤ d+c → Exit h c e k → Exit h c d (k+1)

theorem firstExit {h c d k : Nat} (p : Exit h c d k) :
    h ≤ d + c*(k+1) := by
  induction p with
  | raw h => simpa using h
  | old h _ ih =>
    rw [Nat.mul_succ]
    omega

#print axioms sharedPrefix
#print axioms weak
#print axioms firstExit
end MeetingPrefix
"""

if __name__ == "__main__" and sys.argv[1:]:
    need(sys.argv[1:] == ["--stdin"], "arguments")
    print(LEAN, end="")
