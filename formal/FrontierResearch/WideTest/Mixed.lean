import FrontierResearch.WideTest.Two
import FrontierResearch.ZeroReturn.Probes

/-! No numerical index is supplied to the search. Closed coordinate
    functions derive all the indexed tests from the same two-value test. -/
namespace FrontierResearch.WideTest.Mixed
open T Factor Slots Projection SwapLabels Two
open CycleInputs (Guard testInput raw)
open FeedbackReturn.General
open FeedbackReturn.Cutoff (FixPair powersAnchor)
open ZeroReturn.Probes (compose comp)
open EquationStreams (coord fill reads)
open Injective (it fst snd box subBox fstBox sndBox boxCongr)
open OpenLabels.Wait (Zero)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {n i : Nat} {C X Z A B : Closed}

def select : Nat → Closed
  | 0 => lam (fst (var none))
  | i+1 => lam (ren some (select i) ·ₗ snd (var none))

theorem selectAt (i : Nat) (t : Closed) : Beta (select i ·ₗ t) (coord i t) := by
  induction i generalizing t with
  | zero => exact Beta.root
  | succ i ih =>
    apply Beta.trans Beta.root
    rw [sub,cancel]
    exact ih (snd t)

def duplicate (C : Closed) : Closed :=
  let u := ren some C ·ₗ box (fst (var none)) (snd (var none))
  lam (enc u u)

theorem dupAt (C t : Closed) :
    let u := label C (fst t) (snd t)
    Beta (duplicate C ·ₗ t) (enc u u) := by
  apply Beta.trans Beta.root
  rw [encSub,sub,subBox,cancel]
  exact .refl

def family (C : Closed) (i : Nat) := compose (duplicate C) (select i)

theorem atZ (C : Closed) (i : Nat) (z : Closed) :
    Beta (family C i ·ₗ z) (testInput C z i) :=
  (comp _ _ _).trans ((Beta.app .refl (selectAt _ _)).trans (dupAt _ _))

theorem covers (C : Closed) (i : Nat) (a : Fin (n+1)) :
    ∃ t, Beta (family C i ·ₗ t) (pointAt C a) := by
  let t := fill C (i+1) (fun _ => raw a)
  have eq : Beta (select i ·ₗ t) (raw a) :=
    (selectAt i t).trans (reads C (fun _ => raw a) (Nat.lt_succ_self i))
  have d : Beta (label C (fst (raw a)) (snd (raw a))) (rep C a) :=
    .app .refl (boxCongr (fstBox _ _) (sndBox _ _))
  exact ⟨t,(comp _ _ _).trans ((Beta.app .refl eq).trans
    ((dupAt _ _).trans (encCongr d d)))⟩

theorem indexed {a b : Fin (n+1)} (h : TestAt C (pointAt C a) (pointAt C b) Z X)
    (i : Nat) (G K : Closed) (hit : InRange C (G ·ₗ X))
    (u : Beta (G ·ₗ (K ·ₗ pointAt C a)) (pointAt C a))
    (v : Beta (G ·ₗ (K ·ₗ pointAt C b)) (pointAt C b)) :
    ¬ Fixed L (G ·ₗ (K ·ₗ testInput C Z i)) := by
  obtain ⟨t,p⟩ := covers C i a
  obtain ⟨s,q⟩ := covers C i b
  have eq := Beta.app (Beta.refl (m := G)) ((comp K (family C i) Z).trans
    (.app .refl (atZ _ _ _)))
  intro f
  exact h G (compose K (family C i)) t s hit
    ((Beta.app .refl ((comp _ _ _).trans (.app .refl p))).trans u)
    ((Beta.app .refl ((comp _ _ _).trans (.app .refl q))).trans v)
    ((Beta.app .refl eq).trans (f.trans eq.symm))

/-- One test works even when i and K depend on the current step k. -/
theorem cutoff (r : Realizes n C) :
    ∃ Z, Guard n C Z ∧ ∀ a b : Fin (n+1), a ≠ b →
      ∃ X, Zero X ∧ ∀ H sign, Acts C H sign → ∀ m, InRange C (it H m X) →
        ∀ k, m ≤ k → ∀ i K, FixPair C K a b →
          ¬ Fixed L (it H k (K ·ₗ testInput C Z i)) := by
  obtain ⟨Z,g⟩ := CycleInputs.guard r
  refine ⟨Z,g,fun a b d => ?_⟩
  obtain ⟨X,z,h⟩ := choose r g d
  refine ⟨X,z,fun H sign u m w k l i K f s => ?_⟩
  have v := (advanceRange u w l).transport (powerApply H X k)
  have e := powerApply H (K ·ₗ testInput C Z i) k
  exact indexed h i (power H k) K v ((Beta.app .refl f.1).trans (powersAnchor r u a k))
    ((Beta.app .refl f.2).trans (powersAnchor r u b k))
    ((Beta.app .refl e).trans (s.trans e.symm))

/-- With G = K = I the hit premise really is necessary. -/
theorem outside {a b : Fin (n+1)}
    (h : TestAt C (pointAt C a) (pointAt C b) Z X) : ¬ InRange C X := by
  intro m
  have id₂ (t : Closed) := (identFixed (ident ·ₗ t)).trans (identFixed t)
  have e := id₂ (testInput C Z 0)
  exact indexed h 0 ident ident (m.transport (identFixed X)) (id₂ _) (id₂ _)
    ((Beta.app .refl e).trans ((CycleInputs.inputFixed _ _ _).trans e.symm))

/-- With G the actual data map and K = I, both value witnesses exist. -/
theorem proper {a b : Fin (n+1)} (r : Realizes n C)
    (h : TestAt C (pointAt C a) (pointAt C b) Z X) :
    InRange C (P C ·ₗ Z) ∧ ¬ Fixed L (P C ·ₗ Z) := by
  have gets (j : Fin (n+1)) : ∃ w, Beta (P C ·ₗ (ident ·ₗ w)) (pointAt C j) := by
    obtain ⟨w,e⟩ := ((restrictedIff r _).mpr ⟨j,.refl⟩).1
    exact ⟨w,(Beta.app .refl (identFixed _)).trans e.symm⟩
  obtain ⟨u,p⟩ := gets a
  obtain ⟨v,q⟩ := gets b
  have e := Beta.app (Beta.refl (m := P C)) (identFixed Z)
  exact ⟨⟨Z,.refl⟩,fun f => h (P C) ident u v ⟨X,.refl⟩ p q
    ((Beta.app .refl e).trans (f.trans e.symm))⟩

theorem constant {a b : Fin (n+1)} (r : Realizes n C) (d : a ≠ b) (t u v : Closed)
    (e : Beta (const t ·ₗ u) (pointAt C a)) :
    ¬ Beta (const t ·ₗ v) (pointAt C b) := by
  intro f
  exact d (pointAtDistinct r a b (e.symm.trans
    ((constApply _ _).trans ((constApply _ _).symm.trans f))))

end FrontierResearch.WideTest.Mixed
