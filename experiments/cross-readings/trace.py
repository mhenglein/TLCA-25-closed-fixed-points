"""An actual binary collision in a list lift, plus a selection check on stdin."""
from pathlib import Path
from runpy import run_path
import json
import sys

probe = run_path(str(Path(__file__).resolve().parents[1] /
                     "regular-separation/probe.py"))
app, lam, one, walk, need, redex, I = (
    probe[k] for k in "app lam one walk need redex I".split())
lift = probe["old"]["lift"]
R = lam(7, app(5, 5, I, 0))
zero = lam(2, 0)


def numeral(n):
    term = 0
    for _ in range(n):
        term = app(1, term)
    return lam(2, term)


def succ(t):
    return lam(2, app(1, app(lift(t, 2), 1, 0)))


def half(j, h):
    return lam(1, app(0, R, lift(h, 1), numeral(j + 2), app(0, 0)))


def emit(j, t, h):
    v = half(j, h)
    return app(t, I, I, v, v)


def generators(h):
    s = succ(2)
    f = lam(5, app(4, 4, 3, 2, app(5, emit(0, 2, lift(h, 5))),
                   app(4, 4, 3, s, 1, app(3, 4, 3, s), 0)))
    s = succ(0)
    g = lam(3, app(2, 2, 1, s, app(3, emit(1, 0, lift(h, 3))),
                   app(1, 2, 1, s), app(1, 2, 1, 0)))
    return f, g


f, g = generators(4)
D = lam(4, app(0, I, lam(1, app(3, f, f, g, zero, app(0, 2),
                               app(3, g, f, g, zero)))))
H = app(D, D, I)
F, G = generators(D)
U = [app(half(j, D), half(j, D)) for j in range(5)]


def node(k, x, tail):
    return app(F, F, G, numeral(k), app(0, x), tail)


def last(k):
    return app(G, F, G, numeral(k))


def pair(body):
    return lam(1, app(0, I, lam(1, body)))


def at(t, p):
    for i in p:
        t = t[i]
    return t


def marks(t):
    return [p for p, u in walk(t) if redex(u)]


def probe_join():
    need(not marks(D) and not marks(R), "guards")
    for u in U:
        need(marks(u) == [()], "single redex")
    body = (0, 1, 0)
    lengths = []
    target = pair(node(0, U[0], app(node(1, U[1], last(1)), last(0))))
    for j, u in enumerate(U):
        t = u
        path = []

        def fire(p):
            nonlocal t
            path.append("".join(map(str, p)))
            t = one(t, p)

        def spine(p, n):
            for _ in range(n):
                r = p
                while not redex(at(t, r)):
                    need(len(at(t, r)) == 2, "stopped early")
                    r += (0,)
                fire(r)

        # Stop at H first. Both substitutions are checked at every redex.
        spine((), 9)
        need(t == app(H, u), "wrong unfolding")
        spine((), 3)
        spine(body, 1)
        spine(body + (1,), 1)
        need(t == pair(node(0, u, last(0))), "wrong initial display")
        if j > 1:
            continue
        if j == 0:
            spine(body + (1,), 3)
            printed = body + (1, 0, 0, 1, 1)
        else:
            spine(body, 5)
            printed = body + (0, 1, 1)
        spine(printed, 3)
        for entry in ((0, 0, 1), (1, 1)):
            p = body + (1, 0) + entry
            need(at(t, p) == succ(zero), "bad index")
            spine(p + (0, 0, 1), 2)
        need(t == target, "different eventual forests")
        lengths.append(path)
    # Replace the recursive call by an open variable before the remaining
    # head steps. This tests which of the *two* positions comes from it.
    for j, path in enumerate(lengths):
        hs = one(U[j], ())
        need(hs[1] == U[j], "unfolded tail")
        for v in [0, *U[2:]]:
            hs1 = app(hs[0], v)
            for k, digits in enumerate(path[1:], 2):
                hs1 = one(hs1, tuple(map(int, digits)))
                if k == 9:
                    need(hs1 == app(H, v), "open head trace")
            x, y = U[0], U[1]
            if j == 0:
                x = lift(v, 2)
            else:
                y = lift(v, 2)
            need(hs1 == pair(node(0, x, app(node(1, y, last(1)), last(0)))),
                 "wrong single change")
    locations = [(p, U.index(u)) for p, u in walk(target) if u in U]
    need(locations == [((0, 1, 0, 0, 1, 1), 0),
                       ((0, 1, 0, 1, 0, 0, 1, 1), 1)], "residual addresses")
    for x in U:
        for y in U:
            def change(u):
                if u == U[0]:
                    return x
                if u == U[1]:
                    return y
                if isinstance(u, int):
                    return u
                return tuple(change(v) for v in u)
            need(change(target) == pair(node(0, x, app(node(1, y, last(1)),
                                                      last(0)))), "crossed sites")
    return {"common_nodes": sum(1 for _ in walk(target)), "arms": lengths,
            "addresses": locations, "open_and_changed_arms": 8,
            "fixed_unfoldings": len(U), "edit_pairs": 25}


LEAN = r"""
import Std
namespace CrossReadings
variable {A : Type} [DecidableEq A]

-- The input at each selected leaf can be arbitrary.
inductive Read (p : A) (D : A → A → Int) : A → List A → Prop where
  | terminal (t : A) : Read p D t [t]
  | inactive : Read p D p []
  | node (t : A) (cs : List (A × List A))
    (branches : ∀ c ∈ cs, Read p D c.1 c.2)
    (scores : ∀ a, a ≠ p → D t a = ↑((cs.map Prod.fst).count a)) :
      Read p D t (cs.flatMap Prod.snd)

theorem assemble {cs : List (A × List A)} {a : A}
    (each : ∀ c ∈ cs, c.2.count a = [c.1].count a) :
    (cs.flatMap Prod.snd).count a = (cs.map Prod.fst).count a := by
  induction cs with
  | nil => rfl
  | cons c tail ih =>
    have one := each c (by simp)
    have rest := ih (fun v hv => each v (List.mem_cons_of_mem _ hv))
    rw [List.flatMap_cons, List.count_append, one, rest, List.map_cons,
      List.count_singleton, List.count_cons, Nat.add_comm]

theorem select {p q x : A} {D : A → A → Int} {leaves : List A}
    (tree : Read p D x leaves)
    (base : ∀ a, a ≠ p → D p a = 0)
    (fixed : ∀ a, a ≠ p → D q a = ↑([q].count a))
    (root : x = p ∨ x = q) :
    ∀ a, a ≠ p → leaves.count a = [x].count a := by
  induction tree with
  | terminal x => intro a _; rfl
  | inactive =>
    intro a ha
    simp [Ne.symm ha]
  | node t cs _ scores ih =>
    have key : ∀ a, a ≠ p → (cs.map Prod.fst).count a = [t].count a := by
      intro a ha
      apply Int.ofNat_inj.mp
      rw [← scores a ha]
      rcases root with rfl | rfl
      · simp [base a ha, Ne.symm ha]
      · exact fixed a ha
    intro a ha
    rw [← key a ha]
    apply assemble
    intro c hc
    have child : c.1 = t ∨ c.1 = p := by
      by_cases h : c.1 = p
      · exact .inr h
      left
      have mem : c.1 ∈ cs.map Prod.fst := List.mem_map_of_mem hc
      have pos := List.count_pos_iff.mpr mem
      rw [key _ h, List.count_pos_iff, List.mem_singleton] at pos
      exact pos
    apply ih c hc _ a ha
    rcases child with e | e
    · rw [e]; exact root
    · exact .inl e

#print axioms select
end CrossReadings
"""

if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN)
    else:
        print(json.dumps(probe_join(), indent=2))
