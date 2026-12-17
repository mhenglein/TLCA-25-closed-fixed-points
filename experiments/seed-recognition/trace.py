"""Project a terminal operand after openings beneath pending code binders."""

from pathlib import Path
from runpy import run_path
import json
import sys

repo = Path(__file__).resolve().parents[2]
e = run_path(str(repo / "experiments/gate-intervals/trace.py"))
at, walk, redex, labelled, project, crossing, app, I, K = (
    e[key] for key in "at walk redex labelled project crossing app I K".split()
)
J = e["e"]["J"]
S = (((app(2, 0, app(1, 0)),),),)
T = ((app(0, J, I, I, I, app(0, J, S, K, I, app(1, I, 1, 0))),),)


def node(x, *ys):
    for y in ys:
        x = app(3, x, y)
    return x


# S (K (S I)) K supplies the rigid layer λs.s x.
Q = ((((node(2, 0, 0, 0, node(1, 0, 0), node(2, node(1, node(2, 0)), 1)),),),),)


def trace(h, n, early):
    D = (app(*([0]*h), T),)
    call = app(T, D, Q)
    target = call
    for _ in range(n):
        target = (app(0, target),)
    t = call
    weights = dict.fromkeys((p for p, _ in walk(t)), 0)
    steps = []

    def advance(p):
        nonlocal t, weights
        t, weights, edge = labelled(t, weights, p)
        steps.append(edge)

    # Before supplying even the first Q, do n whole recursive openings.
    if early:
        for r in range(n):
            site, = [p for p, v in walk(t) if v == app(T, D)]
            advance(site)
            site, = [p for p, v in walk(t) if v == app(D, I, D)]
            for _ in range(h+1):
                p, = [p for p, v in walk(at(t, site)) if redex(v)]
                advance(site+p)
            assert at(t, site) == app(T, D)
        assert at(t, (1,)) == Q
    while t != target:
        assert len(steps) <= 400*n
        advance(next(p for p, sub in walk(t) if redex(sub)))
    end = (0, 1)*(n+1)
    assert at(t, end) == D
    # Each observed layer gets width one, the terminal edge zero.
    (src, widths), intervals = project(steps, end, (1,)*n+(0,))
    assert src == (0, 1) and widths == (n,)
    assert not crossing(intervals)
    return weights, intervals, len(steps)


def controls():
    output = []
    for h in (1, 4):
        for n in (1, 2, 3):
            u, a, left = trace(h, n, False)
            v, b, right = trace(h, n, True)
            assert u == v and not crossing(a | b)
            output.append(dict(h=h, depth=n, ordinary=left, delayed_feed=right,
                               width=n, intervals=len(a | b)))
    return output


LEAN = r"""import Std

namespace SeedRecognition

-- If a chosen orbit hits an input, transfer of the actual proof
-- gives "cost" with one unknown additive overhead a.
theorem cutoff {m s h c a : Nat} (hm : 0 < m) (hs : 0 < s)
    (period : m ∣ s)
    (cost : ∀ n : Nat, n * (s*h) ≤ n * (m*c) + a) :
    m ≤ s ∧ s*h ≤ m*c ∧ h ≤ c := by
  have ms := Nat.le_of_dvd hs period
  have p : s*h ≤ m*c := by
    apply Classical.byContradiction
    intro bad
    have lo : m*c+1 ≤ s*h := by omega
    have one := Nat.mul_le_mul_left (a+1) lo
    rw [Nat.mul_add, Nat.mul_one] at one
    have upper := cost (a+1)
    omega
  have small := Nat.mul_le_mul_right h ms
  exact ⟨ms,p,Nat.le_of_mul_le_mul_left (Nat.le_trans small p) hm⟩

-- Widths before the surviving edge repeat with shift s.
def crosses (a b c d : Nat) : Prop := a < c ∧ c < b ∧ b < d

theorem sumBound (s : Nat) (pos : 0 < s) (widths : List Nat)
    (nc : ∀ w ∈ widths, ∃ a, ¬ crosses a (a+w) (a+s) (a+s+w)) :
    widths.sum ≤ s * widths.length := by
  induction widths with
  | nil => simp
  | cons w ws ih =>
    obtain ⟨a,ok⟩ := nc w (by simp)
    unfold crosses at ok
    have hw : w ≤ s := by omega
    have rest := ih (fun v h => nc v (List.mem_cons_of_mem _ h))
    rw [List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

#print axioms cutoff
#print axioms sumBound
end SeedRecognition
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        assert __debug__ and not sys.argv[1:]
        print(json.dumps(controls(), indent=2))
