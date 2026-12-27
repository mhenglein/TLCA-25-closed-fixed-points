# scope.lean

Historical Lean input for coordinator/pattern. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean

namespace R1Pattern
open FrontierResearch FrontierResearch.T
variable {A B C : Type}

-- Reconstruct any scoped argument by β at a literal lambda, not by η.
theorem restore (m : T (Option A)) :
    Par (app (ren some (lam m)) (var none)) m := by
  have eq : sub (plug (var (none : Option A))) (ren (Option.map some) m) = m := by
    rw [subRen]
    have same : (fun x : Option A => plug (var (none : Option A)) (Option.map some x)) = var := by
      funext x
      cases x <;> rfl
    rw [same,subId]
  have h := (show Par (app (ren some (lam m)) (var none))
      (sub (plug (var none)) (ren (Option.map some) m)) from .root (.refl _) (.refl _))
  rw [eq] at h
  exact h

theorem restoreTwo (m : T (Option (Option A))) :
    Red (app (app (ren some (ren some (lam (lam m)))) (var (some none))) (var none)) m :=
  .step (.app ((restore (lam m)).rename some) (.refl _)) (.step (restore m) .refl)

-- An old row remains an instance after replacing the previous template.
theorem regroup {row : T A} {old : T B} {newH : T C}
    (a : B → T A) (c : C → T B)
    (givenRow : Beta row (sub a old)) (change : Beta old (sub c newH)) :
    Beta row (sub (fun x => sub a (c x)) newH) := by
  rw [← subSub]
  obtain ⟨_,u,v⟩ := churchRosser.mp change
  apply givenRow.trans
  apply churchRosser.mpr
  exact ⟨_, u.map (f := sub a) (fun h => h.subst (fun _ => .refl _)),
    v.map (f := sub a) (fun h => h.subst (fun _ => .refl _))⟩
#print axioms restoreTwo
#print axioms regroup
#check restoreTwo
#check regroup
end R1Pattern

```
