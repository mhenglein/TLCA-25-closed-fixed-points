# Packet.lean

Historical Lean input for coordinator/key-packet. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
-- Question: if a full child applied to a tail meets an unexpanded back,
-- must the back pass its last supply at the same endpoint, keeping both
-- left projections at the original price? What if the right is P?
-- Prepend Stages import and the first 158 lines of printed-half/Factor.lean.
namespace Packet
open FrontierResearch.Stages
def Never (x : T A) := ∀ b, ¬ Red x (lam b)

theorem project (hz : Never m) (h : Path k i (app m p) n) :
    ∃ v t, n = app v t ∧ Path k i m v ∧ Path k i p t := by
  generalize e : app m p = x at h
  induction h generalizing m p with
  | done => exact ⟨_,_,e.symm,.done,.done⟩
  | zero a _ ih =>
    cases e
    cases a with
    | root => exact (hz _ .refl).elim
    | app f g =>
      obtain ⟨_,_,eq,l,r⟩ := ih (fun _ s => hz _ (.step f.plain s)) rfl
      exact ⟨_,_,eq,.zero f l,.zero g r⟩
  | pay a _ ih =>
    cases e
    cases a with
    | root => exact (hz _ .refl).elim
    | app f g =>
      obtain ⟨_,_,eq,l,r⟩ := ih (fun _ s => hz _ (.step f s)) rfl
      exact ⟨_,_,eq,.pay f l,.pay g r⟩

theorem force {b : T (Option A)} {s t : T A}
    (hz : Never m) (l : Path k i (app m p) n)
    (waits : WeakHead.Path s (lam b)) (r : Red (app s t) n) :
    (∃ v u, n = app v u ∧ Path k i m v ∧ Path k i p u) ∧ Red (sub (plug t) b) n := by
  have split := project hz l
  refine ⟨split,?_⟩
  obtain ⟨_,f,g⟩ := WeakHead.factor r
  obtain ⟨_,d⟩ := count f
  rcases cut waits d with ⟨u,rfl,_,a⟩ | ⟨_,_,tr⟩
  · cases g with
    | app h _ =>
      obtain ⟨_,_,e,j,_⟩ := split
      obtain ⟨rfl,rfl⟩ := T.app.inj e
      obtain ⟨_,x,y⟩ := h.red.confluent a.red
      obtain ⟨_,rfl,_⟩ := Shorten.binder y
      exact (hz _ (j.red.trans x)).elim
  · have erase : ∀ {x y : T A} {j}, Trace j x y → Red x y := by
      intro _ _ _ trace
      induction trace with
      | refl => exact .refl
      | step a _ ih => exact .step a.par ih
    exact (erase tr).trans g.red

theorem restore {b : T (Option A)} {s t : T A}
    (hz : Never m) (l : Path k i (app m p) n)
    (waits : WeakHead.Path s (lam b)) (r : Red (app s t) n)
    (safe : Path k 0 (sub (plug t) b) q) : Meet k i (app m p) q := by
  obtain ⟨_,u,v⟩ := safe.rectangle (force hz l waits r).2
  exact ⟨_,by simpa using l.add u,v⟩

#print force
#print restore
#print axioms force
#print axioms restore
end Packet
end PaidMarker

```
