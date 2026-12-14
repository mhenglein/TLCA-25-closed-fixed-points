import FrontierResearch.AnchoredTags.Pool

/-! Give every positive tag of a chosen family the diagonal class. Prove
agreement at actual endpoints, allowing a strict descent for the hidden readers. -/
namespace FrontierResearch.AnchoredTags.Tags
open T Recurrence Stages LiteralReturn Slots SwapLabels Probe Pool
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {c : Stages.Data} {X Y P Q R u v x y : Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (box project)
open TwoClasses.Return (encSmaller)
variable (a : Family c)

inductive Tag : Closed → Closed → Closed → Prop where
  | plain (u v : Closed) : Tag (raw u v) u v
  | extra {X : Closed} {i : Nat} : 0 < i → a.good X →
      Tag (box X (witness i)) ident ident

inductive Stop : Closed → Closed → Closed → Prop where
  | old {u v P : Closed} : Exposed c u v P → Stop P u v
  | extra {X P : Closed} {i : Nat} : 0 < i → a.good X →
      Red (box X (witness i)) P → Stop P ident ident

def Smaller (n : Nat) :=
  ∀ {u v x y R X Y}, Tag a X u v → Tag a Y x y →
    Red (J c X) R → Red (J c Y) R → nodes R < n → PairRel 1 u v x y

theorem old (p : Exposed c u v R) (q : Exposed c x y R)
    (h : Smaller a (nodes R)) : PairRel 1 u v x y := by
  cases p <;> cases q <;> rename_i l r <;>
    obtain ⟨e,_,b,d,t⟩ := joinBox l r <;> try contradiction
  · exact .inl (project (b.sound.trans d.sound.symm))
  · obtain ⟨_,i,j,k⟩ := encSmaller b d
    exact h (.plain _ _) (.plain _ _) i j (Nat.lt_trans k t)
  · obtain ⟨_,i,j,k⟩ := encSmaller b d
    exact pairRelReverse (h (.plain _ _) (.plain _ _) i j (Nat.lt_trans k t))

theorem cross (pos : 0 < i) (g : a.good X) (p : Red (box X (witness i)) R)
    (q : Exposed c u v R) (h : Smaller a (nodes R)) : PairRel 1 ident ident u v := by
  cases q with
  | plain r =>
    have := (joinBox p r).1
    omega
  | forward r =>
    obtain ⟨_,l,b,t⟩ := (joinBox p r).2
    obtain ⟨_,d,_,s,z,w⟩ := against a g l b
    exact pairRelReverse (h (.extra (i := 1) (by decide) d) (.plain _ _) s z (Nat.lt_trans w t))
  | backward r =>
    obtain ⟨_,l,b,t⟩ := (joinBox p r).2
    obtain ⟨_,d,_,s,z,w⟩ := against a g l b
    exact h (.extra (i := 1) (by decide) d) (.plain _ _) s z (Nat.lt_trans w t)

theorem agree (p : Stop a R u v) (q : Stop a R x y) (h : Smaller a (nodes R)) :
    PairRel 1 u v x y := by
  cases p <;> cases q
  · exact old a ‹_› ‹_› h
  · apply flipE
    exact cross a (by assumption) (by assumption) (by assumption) (by assumption) h
  · exact cross a (by assumption) (by assumption) (by assumption) (by assumption) h
  · exact .inl ⟨.refl,.refl⟩

end FrontierResearch.AnchoredTags.Tags
