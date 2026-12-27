# private-test.lean

Historical Lean input for swarm/X1. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Canonical
import FrontierResearch.AllPoints

namespace X1
open FrontierResearch T Factor AllPoints
local infixl:70 " ·ₗ " => T.app

theorem duoEq {a b c d : Closed} (h : Beta (duo a b) (duo c d)) :
    Beta a c ∧ Beta b d := by
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  obtain ⟨u,v,lu,lv,rfl⟩ := duoRed l
  obtain ⟨u',v',ru,rv,e⟩ := duoRed r
  have g := T.app.inj (T.lam.inj e)
  have f : u = u' := Generator.renInj some (fun _ _ => Option.some.inj) (T.app.inj g.1).2
  have k : v = v' := Generator.renInj some (fun _ _ => Option.some.inj) g.2
  subst u'
  subst v'
  exact ⟨lu.sound.trans ru.sound.symm,lv.sound.trans rv.sound.symm⟩

theorem fields (F a b : Closed) :
    Fixed (transform F) (duo a b) ↔ Beta U a ∧ Fixed F b := by
  have h : Beta (take F (duo a b)) (F ·ₗ b) := by
    unfold take duo
    apply Beta.trans Beta.root
    rw [sub,sub,cancel,cancel]
    exact .app (constApply _ _) .refl
  have g := (putTake F (duo a b)).trans (putCongr h)
  constructor
  · intro r
    exact duoEq (g.symm.trans r)
  · rintro ⟨e,f⟩
    exact g.trans (.lam (.app (.app .refl (weaken e some)) (weaken f some)))

open Canonical
def raw (c : Stages.Data) (t : Closed) := Head.tagged (lam (dual c)) t
def E (c : Stages.Data) (t : Closed) := box (raw c t)

theorem tagFixed (c : Stages.Data) (t : Closed) : Fixed (outer c) (E c t) := by
  have h : Beta (inner c (E c t)) (raw c t) := by
    unfold E
    rw [← dualOut]
    exact Beta.root.symm.trans (Head.taggedFixed _ _)
  exact (expose c _).par.sound.trans (.lam (.app .refl (weaken h some)))

theorem test (c : Stages.Data) (a t : Closed) :
    Fixed (transform (outer c)) (duo a (E c t)) ↔ Beta U a :=
  (fields _ _ _).trans ⟨And.left,fun h => ⟨h,tagFixed c t⟩⟩

theorem apartTags (m : Choices.Menu) (i j : Nat)
    (h : Beta (put (E (data m) (witness i))) (put (E (data m) (witness j)))) : i = j :=
  distinct m i j (duoEq h).2
#print axioms test
#print axioms apartTags
end X1

```
