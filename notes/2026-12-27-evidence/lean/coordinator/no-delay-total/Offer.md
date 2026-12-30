# Offer.lean

Historical Lean input for coordinator/no-delay-total. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Directed.Budget

-- Does a closed observed pair from an unfinished raw give an earlier-index
-- certificate using only literal delivery, with no computation by Z?
namespace Offer
open FrontierResearch FrontierResearch.T FrontierResearch.Directed.Budget
set_option autoImplicit false

def pair (e z : Closed) : Closed :=
  lam (app (app (var none) (ren some e)) (ren some z))

theorem second {e z : Closed} {i : Nat} {t : Closed}
    (h : Rounds i (pair e z) t) :
    ∃ a b : T (Option Empty), t = lam (app a b) ∧ Rounds i z (sub (plug ident) b) := by
  obtain ⟨_,rfl,u⟩ := binder h
  obtain ⟨_,w,v⟩ := factor u
  cases w with
  | step g =>
    cases g with
    | left j => cases j with
      | left d => cases d
  | refl =>
    obtain ⟨_,b,rfl,_,r⟩ := innerApp v
    have d := Directed.Budget.map (sub (plug ident))
      (fun p => p.subst (fun x => Par.refl (plug ident x))) r
    rw [cancel] at d
    exact ⟨_,b,rfl,d⟩

theorem delivered {e z d y raw : Closed}
    (obs : Red raw (pair e z)) (out : Red raw (pair d y)) : Beta z y := by
  obtain ⟨_,l,r⟩ := obs.confluent out
  obtain ⟨_,a⟩ := count l
  obtain ⟨_,b⟩ := count r
  obtain ⟨_,_,rfl,h⟩ := second a
  obtain ⟨_,_,eq,g⟩ := second b
  cases eq
  exact (erase h).sound.trans (erase g).sound.symm

theorem special {e z K raw : Closed} {Z : Nat → Closed} {m n : Nat}
    (obs : Red raw (pair e z)) (out : Red raw (pair K (Z m)))
    (link : m = 0 ∨ m = 1) (start : 1 ≤ n) :
    ∃ j, j < n+1 ∧ Beta z (Z j) :=
  ⟨m,by omega,delivered obs out⟩

theorem noFiller {e z raw : Closed}
    (obs : Red raw (pair e z)) (out : Red raw ident) : False := by
  obtain ⟨_,l,r⟩ := obs.confluent out
  obtain ⟨_,a⟩ := count l
  obtain ⟨_,_,rfl,_⟩ := second a
  have rigid : ∀ {i} {t : Closed}, Rounds i ident t → ident = t := by
    intro i t h
    induction i generalizing t with
    | zero => cases h; rfl
    | succ i ih =>
      cases h with
      | more a c =>
        cases a with
        | lam v =>
          cases v
          exact ih c
  obtain ⟨_,b⟩ := count r
  cases rigid b

#check second
#check special
#check noFiller
#print axioms second
#print axioms special
#print axioms noFiller
end Offer

```
