"""Check the two-slot preparation and the one-round anchor."""
from pathlib import Path
from runpy import run_path
import json
import sys

old = run_path(str(Path(__file__).resolve().parents[1] / "proof-order/trace.py"))
(d, app, need, redex, walk, I, at, subst, field, generator, Z, Q, gate,
 anchor, controller, index, parallel, spine, initial) = (
    old[key] for key in ("d app need redex walk I at subst field generator Z Q gate "
                         "anchor controller index parallel spine initial").split()
)


def trial(i):
    f, g = generator(-1, 3)
    m = controller(f, g, -1, 3)
    z = app(Z, Z, (field(f, g, 0),), app(Q, gate(f, g)))
    a = anchor(f, g)
    s = app(a, a, I)
    seed = d["head"](s, (), 1)
    need(parallel(seed, [(), (0, 0, 0, 0, 1, 1, 0)]) == field(f, g, seed),
         "one round from the seed")

    def call(j):
        return app(m, m, z, index(j))

    # In the new frame take one back on the unrestricted side.
    site = (0,) + (1, 0)*i
    slot = (0, 1, 1)
    t = initial(field(f, g, call(i)), i)
    left = d["head"](t, site+(1,), 4)
    left = d["reach"](left, site+(1, 0)+slot, s)
    if i:
        d["reach"](call(i-1), (), field(f, g, call(i)))

    # On the open side take a front. Only the leading address is normalized.
    right = initial(field(f, g, 0), i+1)
    front = site+slot
    arg = front+(0,)*4
    places = [arg+v for v, sub in walk(at(right, arg)) if redex(sub)]
    count = i+1+5
    if places:
        right = parallel(right, places)
        count += 1
    while at(right, front) != call(i):
        need(count < 2*(i+1)+11, "over budget")
        places = [spine(right, front)]
        if redex(at(right, front+(0,)*3)):
            if at(right, front+(0,)*4) == I and at(right, front+(0, 0, 1)) == m:
                guard = front+(0, 1)
                places.extend((spine(right, guard), spine(right, guard+(1,))))
        right = parallel(right, places)
        count += 1
    need(left == subst(right, s), "two slots")
    return count


LEAN = r"""import FrontierResearch.FastestPoint.Development

namespace SharedEndpoint
open FrontierResearch FrontierResearch.Directed.Budget
open FrontierResearch.FastestPoint.Development
variable {A : Type} {x y z : T A} {a b n : Nat}

def wave : Nat → T A → T A
  | 0, t => t
  | i+1, t => wave i (dev t)

theorem carry (i : Nat) (p : Par x y) : Par (wave i x) (wave i y) := by
  induction i generalizing x y with
  | zero => exact p
  | succ i ih => exact ih (finish (finish p))

theorem catchUp (p : Rounds n x z) : Red z (wave n x) := by
  induction p with
  | done => exact .refl
  | @more i x y z edge _ ih =>
    exact ih.trans (.step (carry i (finish edge)) .refl)

variable (C : Nat → T A → T A)
variable (keep : ∀ i, ∀ {s t}, Par s t → Par (C i s) (C i t))
variable (next : ∀ i, ∀ {s t}, Par s t → Par (C i s) (C (i+1) t))
variable (split : ∀ i t, dev (C i t) = C (i+1) (dev t))

def ramp (k : Nat) : Nat → T A → T A
  | 0, t => t
  | m+1, t => C (k+1) (ramp (k+1) m t)

def layers : Nat → T A → T A
  | 0, t => t
  | m+1, t => C 0 (layers m t)

include keep in
theorem wraps (k m : Nat) (p : Par x y) :
    Par (ramp C k m x) (ramp C k m y) := by
  induction m generalizing k with
  | zero => exact p
  | succ _ ih => exact keep _ (ih (k+1))

include next in
theorem sweep (k m : Nat) (x : T A) :
    Par (C k (ramp C k m x)) (ramp C k m (C (k+m+1) x)) := by
  induction m generalizing k with
  | zero => exact next k (.refl _)
  | succ m ih =>
    rw [ramp, ramp, show k+(m+1)+1 = k+1+m+1 by omega]
    exact next k (ih (k+1))

include keep next in
theorem prepare (k m : Nat) (p : Red y x) :
    Red (layers C m y) (ramp C k m x) := by
  induction m generalizing k with
  | zero => exact p
  | succ m ih =>
    have kstep (i : Nat) (t : T A) : Red (C 0 t) (C i t) := by
      induction i with
      | zero => exact .refl
      | succ i earlier => exact earlier.trans (.step (next i (.refl _)) .refl)
    obtain ⟨_,q⟩ := count (ih (k+1))
    exact (kstep (k+1) _).trans (erase (map _ (keep (k+1)) q))

include split in
theorem commute (i k : Nat) (t : T A) :
    wave i (C k t) = C (k+i) (wave i t) := by
  induction i generalizing k t with
  | zero => rfl
  | succ i ih =>
    rw [wave, split, ih, wave, show k+1+i = k+(i+1) by omega]

include keep next split in
theorem transfer (s : Rounds a x z) (t : Rounds b (C 0 x) z)
    (h : Compare (n+1) x y) :
    ∃ w r, Red (layers C n y) w ∧ Rounds a w r ∧ Rounds (1+b) (C 0 w) r := by
  obtain ⟨v,l,r⟩ := h
  have q := r.trans (catchUp l)
  have u := map (wave (n+1)) (carry _) s
  have e := map (wave (n+1)) (carry _) t
  rw [commute C split, Nat.zero_add] at e
  have f := sweep C next 0 n (wave (n+1) x)
  rw [Nat.zero_add] at f
  exact ⟨_,_,prepare C keep next 0 n q, map _ (wraps C keep 0 n) u,
    append (Steps.more f .done) (map _ (wraps C keep 0 n) e)⟩

def inner : Nat → T A → T A
  | 0, s => s
  | k+1, s => C k (inner k s)

include next in
theorem inside (p : Par x (C 0 x)) (k : Nat) :
    Par (inner C k x) (C k (inner C k x)) := by
  induction k with
  | zero => exact p
  | succ k ih => exact next k ih

include next in
theorem down (p : Par x (C 0 x)) (k : Nat) : Red x (inner C k x) := by
  induction k with
  | zero => exact .refl
  | succ k ih => exact ih.trans (.step (inside C next p k) .refl)

include keep next in
theorem center (p : Par x (C 0 x)) (k : Nat) :
    ∃ w, Red (C k x) w ∧ Par w (C k w) := by
  obtain ⟨_,t⟩ := count (down C next p k)
  exact ⟨_,erase (map _ (keep k) t),keep k (inside C next p k)⟩

variable {c : Nat}
variable (block : ∀ i, ∀ {s t}, Rounds c s t → Rounds c (C i s) (C (i+1) t))

include block in
theorem blocks (k m : Nat) (x : T A) :
    Rounds c (C k (ramp C k m x)) (ramp C k m (C (k+m+1) x)) := by
  induction m generalizing k with
  | zero => exact block k (pad .done (Nat.zero_le _))
  | succ m ih =>
    rw [ramp, ramp, show k+(m+1)+1 = k+1+m+1 by omega]
    exact block k (ih (k+1))

include keep block in
theorem simultaneous (h : Par x (C (n+1) x)) :
    ∃ w r, Red (layers C n x) w ∧ Par w r ∧ Rounds c (C 0 w) r := by
  have f := blocks C block 0 n x
  rw [Nat.zero_add] at f
  have prep (k m : Nat) : Red (layers C m x) (ramp C k m x) := by
    induction m generalizing k with
    | zero => exact .refl
    | succ m ih =>
      have kstep (i : Nat) (t : T A) : Red (C 0 t) (C i t) := by
        induction i with
        | zero => exact .refl
        | succ i earlier =>
          exact earlier.trans (erase (block i (pad .done (Nat.zero_le _))))
      obtain ⟨_,q⟩ := count (ih (k+1))
      exact (kstep (k+1) _).trans (erase (map _ (keep (k+1)) q))
  exact ⟨_,_,prep 0 n, wraps C keep 0 n h, f⟩

#print axioms transfer
#print axioms center
#print axioms simultaneous
end SharedEndpoint
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        rounds = [trial(i) for i in range(5)]
        print(json.dumps(dict(rounds=rounds, steps=d["totals"]["beta"]), indent=2))
