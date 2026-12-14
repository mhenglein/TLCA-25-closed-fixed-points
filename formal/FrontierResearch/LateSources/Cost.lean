import FrontierResearch.LateSources.Probe
import FrontierResearch.LateSources.Tail

/-! A positive certificate excludes all literal outputs at one budget.
The first abstraction is free. The output parameters are unrestricted. -/
namespace FrontierResearch.LateSources.Cost
open T Stages InnerDelay.Paths Directed.Budget Probe FrontierResearch.LateSources.Tail
set_option autoImplicit false
variable {c : Data} {X Y Z R : Closed} {u v : Body} {b i j : Nat}

def Cert (X : Closed) (b : Nat) : Prop :=
  ∃ t, WeakHead.Path X (lam t) ∧ Loose (peak b (lam t))

theorem ready (z : Zero R) (e : Beta X (wrap R)) (b : Nat) : Cert X b := by
  obtain ⟨u,h⟩ := Probe.head e
  exact ⟨u,h,reaches z ((h.red.trans (erase (toward b _))).sound.symm.trans e)⟩

theorem unique (p : WeakHead.Path X (lam u)) (q : WeakHead.Path X (lam v)) : u = v := by
  generalize e : lam u = Y at p
  induction p with
  | refl => rw [←e] at q; exact T.lam.inj (already q)
  | step a _ ih =>
    cases q with
    | refl => cases a
    | step h s => cases a.det h; exact ih s e

theorem lower (d : Cert X b) (p : Price c i X Y) : b < i := by
  obtain ⟨_,f,z⟩ := d
  obtain ⟨_,h,t,q,r⟩ := p
  cases unique f h
  apply Nat.lt_of_not_ge
  intro le
  have k := exactCost.mp (show Compare b _ _ from ⟨_,pad q le,r⟩)
  obtain ⟨w,a⟩ := z
  exact excludes c Y ⟨w,k.trans a⟩

theorem raw (d : Cert X b) (p : Compare i X (InnerDelay.Paths.output c Y)) : b < i := by
  obtain ⟨_,h,_⟩ := show Cert X b from d
  exact lower d (c := c) (Y := Y) ⟨_,h,p.left h.red⟩

/-- A budget cannot be split between reaching a second implementation
and one further step from its own first abstraction. -/
theorem through (d : Cert X b) (p : WeakHead.Path X (lam u))
    (q : Compare i (lam u) Y) (w : Price c j Y Z) : b < i+j := by
  obtain ⟨_,h,t⟩ := w
  obtain ⟨_,g,r⟩ := q
  obtain ⟨_,rfl,_⟩ := binder g
  have a : Compare i (lam u) _ := ⟨_,g,first h r⟩
  exact lower d (c := c) (Y := Z) ⟨_,p,a.right t⟩

end FrontierResearch.LateSources.Cost
