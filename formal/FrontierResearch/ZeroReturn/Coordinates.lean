import FrontierResearch.ZeroReturn.Sequence
import FrontierResearch.RawChange.Ground

/-! An adverse pair for the two-input test. Quotienting by all slots,
    and then identifying inputs and one raw coordinate, can still
    leave the other coordinate distinct. -/
namespace FrontierResearch.ZeroReturn.Coordinates
open T SwapLabels Slots Projection RawChange.Ground
open _root_.FrontierResearch.ZeroReturn.Probes
open Injective (box)
local infixl:70 " ·ₗ " => T.app
variable {s t u v u' v' C M N H a b d : Closed} {i j : Nat}

def link (s t v v' : Closed) : Rel :=
  fun x y => AnySlot x y ∨ (x = s ∧ y = t) ∨ (x = v ∧ y = v')

abbrev Joined (s t v v' : Closed) := Gen (link s t v v')

theorem lift (e : Passive a b) : Joined s t v v' a b :=
  least (generated _) (fun g => .add (.inl g)) e

theorem impliesJoin (p : Passive (H ·ₗ s ·ₗ v) u) (q : Passive (H ·ₗ t ·ₗ v') u') :
    Joined s t v v' u u' :=
  .chain (.flip (lift p)) (.chain (.apply (context (generated _) H (.add (.inr (.inl ⟨rfl,rfl⟩))))
    (.add (.inr (.inr ⟨rfl,rfl⟩)))) (lift q))

theorem contained (h : Passive s t) (k : Passive v v') (e : Joined s t v v' u u') :
    Passive u u' := by
  apply least (generated _) _ e
  rintro _ _ (m | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact .add m
  · exact h
  · exact k

def source (C a b : Closed) := box (label C a b) (label C b a)

def answers (C a b s u v : Closed) :=
  ∃ M, Beta (M ·ₗ out C a b) (label C a b) ∧ Beta (M ·ₗ probe s) (label C u v)

theorem correct (r : Realizes 1 C) (m : answers C a b (source C a b) u v) :
    PairRel 1 a b u v := by
  obtain ⟨M,h,e⟩ := m
  have k : Beta (probe (source C a b)) (out C a b) := cover _ _
  exact (r _ _ _ _).mp (h.symm.trans ((Beta.app .refl k.symm).trans e))

theorem separatePair (k : PairRel 1 (witness i) (witness 4) u v) (d : i < 4) :
    Beta (witness i) u ∧ Beta (witness 4) v := by
  rcases k with k | k | ⟨j,k,_⟩
  · exact k
  · have e := witnessDistinct _ _ k.1
    omega
  · rcases k with k | k <;> have e := witnessDistinct _ _ k.2 <;> omega

def collision (C s t : Closed) :=
  ∃ u v u' v', answers C (witness 2) (witness 4) s u v ∧
    answers C (witness 3) (witness 4) t u' v' ∧ Joined s t v v' u u'

theorem adverse (r : Realizes 1 C) (f : ∀ a b, Beta (M ·ₗ out C a b) (label C a b)) :
    ¬ collision C (source C (witness 2) (witness 4)) (source C (witness 3) (witness 4)) := by
  rintro ⟨x,y,z,w,p,q,e⟩
  obtain ⟨a,b⟩ := separatePair (correct r p) (by decide)
  obtain ⟨c,d⟩ := separatePair (correct r q) (by decide)
  have h := boxEq (generated AnySlot) (passiveLabels f (witness 2) (witness 4)
      (witness 3) (witness 4)) (passiveLabels f (witness 4) (witness 2)
      (witness 4) (witness 3))
  have k := contained h (.base (b.symm.trans d)) e
  have t := separate (along (generated _) k a.symm c.symm)
  cases t

/-- A single pair of late positions rules out every candidate H, even
    with the second raw input. The passage from the adverse tuple to
    eventual exclusion is the ordinary two-place argument in the note. -/
theorem noMap (h : ¬ collision C s t)
    (a : answers C (witness 2) (witness 4) s u v)
    (b : answers C (witness 3) (witness 4) t u' v')
    (p : Passive (H ·ₗ s ·ₗ v) u) (q : Passive (H ·ₗ t ·ₗ v') u') : False :=
  h ⟨_,_,_,_,a,b,impliesJoin p q⟩

end FrontierResearch.ZeroReturn.Coordinates
