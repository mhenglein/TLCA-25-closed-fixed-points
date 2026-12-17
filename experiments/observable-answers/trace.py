"""Finite exposure and equal-time checks. Also emits the Lean test with --stdin."""
from collections import Counter
from itertools import product
import json
from pathlib import Path
import runpy
import sys

root = Path(__file__).resolve().parents[2]
base = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, need, one, redex, I, omega = (
    base[n] for n in ("app", "lam", "need", "one", "redex", "I", "omega"))
stats = Counter()
delta = lam(2, app(0, I, 1, 0))
lead = lam(5, app(4, 4, I, I, I, I))
slot = (0,) * 4 + (1,) + (0,) * 5 + (0, 1, 0)
states = tuple(lam(3, i) for i in (2, 1, 0))


def code(g):
    # e v q r outside f g i y w. Use the input g at the name slot as well.
    receiver = app(7, 7, 6, app(g, 5))
    copied = lam(5, app(4, 4, I, I, app(receiver, I), I))
    return lam(4, app(3, lead, copied, g, I, I, I))


def call(g, packet):
    return app(delta, delta, code(g), packet)


def stage(g, terminal):
    # Independently build the right side of the one-step equation.
    copied = lam(5, app(4, 4, I, I, app(terminal, I), I))
    return app(lead, copied, g, I, I, I)


def steps(t, pos, arities):
    for arity in arities:
        path = pos + (0,) * (arity - 1)
        s = t
        for i in path:
            s = s[i]
        need(redex(s), "wrong head or binder count")
        t = one(t, path)
        stats["contractions"] += 1
    return t


def expose(g, packet):
    t = steps(call(g, packet), (), (3, 2, 4, 3, 2, 1, 6))
    need(t == stage(g, call(g, app(g, packet))), "one-step equation")
    u = steps(t, (), (5, 4, 3, 2, 1))
    need(u[0][0][0][0][1] == t[0][0][0][0][1], "copied front")
    stats["exposures"] += 1
    return t


def meet(f, a, b):
    seen = set()
    while (a, b) not in seen:
        if a == b:
            return len(seen)
        seen.add((a, b))
        a, b = f[a], f[b]
    return None


def orbit(f, a):
    seen = set()
    while a not in seen:
        seen.add(a)
        a = f[a]
    return seen


def checks():
    for f in product(range(3), repeat=3):
        stats["maps"] += 1
        g = lam(1, app(0, *(states[i] for i in f)))
        readings = []
        for a, packet in enumerate(states):
            row = [call(g, packet)]
            t = expose(g, packet)
            t = steps(t, slot + (1,), (1, 3, 2, 1))
            need(t == stage(g, call(g, states[f[a]])), "first update")
            row.append(t)
            t = steps(t, slot, (3, 2, 4, 3, 2, 1, 6))
            t = steps(t, slot + slot + (1,), (1, 3, 2, 1))
            top = call(g, states[f[f[a]]])
            need(t == stage(g, stage(g, top)), "second update")
            row.append(t)
            readings.append(row)
        for a, b in product(range(3), repeat=2):
            n = meet(f, a, b)
            first = next((k for k in range(3) if readings[a][k] == readings[b][k]), None)
            need(first == n, "equal-time comparison")
            if n is not None:
                stats[f"first_{n}"] += 1
            elif orbit(f, a) & orbit(f, b):
                stats["only_different_times"] += 1
            else:
                stats["disjoint_orbits"] += 1
    for g in (omega, app(I, I)):
        for r in (omega, I):
            expose(g, r)
    print(json.dumps(stats, sort_keys=True))


STDIN = r"""import FrontierResearch.Injective
namespace FrontierResearch.Answers
open T Injective
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app
abbrev Row := Closed × Closed

def liftMap (G K : Closed) : Nat → Closed
  | 0 => K
  | n+1 => lam (ren some G ·ₗ (ren some (liftMap G K n) ·ₗ var none))

theorem evalLift (G K : Closed) (n : Nat) (X : Closed) :
    Beta (liftMap G K n ·ₗ X) (it G n (K ·ₗ X)) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [liftMap]
    apply Beta.trans .root
    simp only [sub,cancel,plug,it]
    exact .app .refl ih

def Hits (C H : Closed) (r : Row) := Beta (H ·ₗ r.1) (C ·ₗ r.2)

def Reads (C G : Closed) (s : List Row) :=
  ∀ H, (∃ r ∈ s, Hits C H r) →
    ∃ K d, ∀ r ∈ s, Hits C H r →
      ∃ j, Beta (it G j (K ·ₗ r.1)) (it G (d+j) r.2)

variable {C D G : Closed}

theorem align (K : Closed) (d : Nat) (s : List Row)
    (h : ∀ r ∈ s, ∃ j, Beta (it G j (K ·ₗ r.1)) (it G (d+j) r.2)) :
    ∃ m, ∀ r ∈ s, Beta (it G m (K ·ₗ r.1)) (it G (d+m) r.2) := by
  induction s with
  | nil => exact ⟨0,by simp⟩
  | cons r rs ih =>
    obtain ⟨j,e⟩ := h r (List.Mem.head _)
    obtain ⟨k,p⟩ := ih (fun x u => h x (List.Mem.tail _ u))
    refine ⟨j+k, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with eq | q
    · subst x
      rw [← Nat.add_assoc, itAdd G j k, itAdd G (d+j) k]
      exact itCongr .refl k e
    · rw [Nat.add_comm j k, ← Nat.add_assoc, itAdd G k j, itAdd G (d+k) j]
      exact itCongr .refl j (p x q)

theorem unwind (law : ∀ t, Beta (C ·ₗ t) (D ·ₗ (C ·ₗ (G ·ₗ t))))
    (n : Nat) (t : Closed) : Beta (it D n (C ·ₗ it G n t)) (C ·ₗ t) := by
  induction n generalizing t with
  | zero => exact .refl
  | succ n ih =>
    have e : it G (n+1) t = it G n (G ·ₗ t) := by
      rw [Nat.add_comm n 1, itAdd G 1 n]
      rfl
    rw [e]
    exact (Beta.app .refl (ih (G ·ₗ t))).trans (law t).symm

theorem finiteTable (s : List Row)
    (readout : Reads C G s)
    (law : ∀ t, Beta (C ·ₗ t) (D ·ₗ (C ·ₗ (G ·ₗ t)))) :
    (∃ H, ∀ r ∈ s, Hits C H r) ↔
    (∃ K n, ∀ r ∈ s, Beta (K ·ₗ r.1) (it G n r.2)) := by
  constructor
  · rintro ⟨H,h⟩
    cases s with
    | nil => exact ⟨H,0,by simp⟩
    | cons a l =>
      obtain ⟨K,d,p⟩ := readout H ⟨a,List.Mem.head _,h a (List.Mem.head _)⟩
      obtain ⟨m,q⟩ := align (G := G) K d (a::l) (fun r u => p r u (h r u))
      exact ⟨liftMap G K m,d+m,fun r u => (evalLift _ _ _ _).trans (q r u)⟩
  · rintro ⟨K,n,h⟩
    refine ⟨liftMap D (liftMap C K 1) n, ?_⟩
    intro r u
    have b : Beta (liftMap C K 1 ·ₗ r.1) (C ·ₗ it G n r.2) :=
      (evalLift _ _ _ _).trans (.app .refl (h r u))
    exact (evalLift _ _ _ _).trans ((itCongr .refl n b).trans (unwind law n r.2))

#print axioms finiteTable
end FrontierResearch.Answers"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(STDIN)
    elif not sys.argv[1:]:
        checks()
    else:
        raise SystemExit("usage: trace.py [--stdin]")
