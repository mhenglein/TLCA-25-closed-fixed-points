import FrontierResearch.GeneralReturn.Probes

/-! The ordinary list construction supplies First and Second.
    In particular Second asks for the exchange links only after the tag
    test on both states. It makes no reference to the resulting gate. -/
namespace FrontierResearch.GeneralReturn.Tests
open T Slots TwoClasses.Return TwoClasses.Range TwoClasses.Gate
open Local Isolation _root_.FrontierResearch.GeneralReturn.Probes SwapLabels
open Injective (box boxCongr subBox project)
open Stages (classifier Listed)
local infixl:70 " ·ₗ " => T.app
variable {i : Nat} {s : Stages.Data} {J K X Y u v x y : Closed} {xs : List Closed}

def tagged (i : Nat) (J : Closed) : Closed :=
  lam (box (BohmSeed.tag i) (ren some J ·ₗ var none))

theorem tagApply (i : Nat) (J X : Closed) :
    Beta (tagged i J ·ₗ X) (box (witness i) (J ·ₗ X)) := by
  apply Beta.trans Beta.root
  simp only [subBox,BohmSeed.tagSub,sub,cancel]
  exact .refl

theorem stamped (i : Nat) (J K X : Closed) :
    Stamp i (gate J (tagged i K) ·ₗ X) :=
  ⟨_,_,(gateApply _ _ _).trans (boxCongr .refl (tagApply _ _ _))⟩

def Safe (xs : List Closed) (i : Nat) : Prop :=
  ∀ X ∈ xs, ¬ Seen i X ∧ ¬ Seen i (L ·ₗ X)

theorem findTag (xs : List Closed) : ∃ k, ∀ i, k ≤ i → Safe xs i := by
  obtain ⟨k,t⟩ := avoid (xs ++ xs.map (fun X => L ·ₗ X))
  refine ⟨k,fun i hi X hx => ⟨t i hi _ ?_, t i hi _ ?_⟩⟩
  · exact List.mem_append_left _ hx
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨X,hx,rfl⟩)

structure First (xs : List Closed) (s : Stages.Data) : Prop where
  only : ∀ X, Listed s (tag0 X) → ∃ Z ∈ xs, Beta X Z ∨ Beta X (L ·ₗ Z)
  common : ∀ u v x y, Beta (classifier s ·ₗ dataTag (box u v))
    (classifier s ·ₗ dataTag (box x y))
  test : ∀ X ∈ xs, ∀ u v, Beta (classifier s ·ₗ tag0 X)
    (classifier s ·ₗ dataTag (box u v)) ∧
    Beta (classifier s ·ₗ tag0 (L ·ₗ X)) (classifier s ·ₗ dataTag (box v u))

structure Second (xs : List Closed) (i : Nat) (K u v : Closed) : Prop where
  data : ∀ a b c d, Beta (K ·ₗ dataTag (box a b)) (K ·ₗ dataTag (box c d)) ↔
    PairRel 1 a b c d
  turn : ∀ h a b, Stamp i (h ·ₗ showPair h a b) → Stamp i (h ·ₗ showPair h b a) →
    Beta (K ·ₗ tagAt 3 h (showPair h a b)) (K ·ₗ tagAt 2 h (showPair h b a))
  test : ∀ X ∈ xs, ∀ h, Beta (K ·ₗ tagAt 2 h X) (K ·ₗ dataTag (box u v)) ∧
    Beta (K ·ₗ tagAt 3 h X) (K ·ₗ dataTag (box v u))

theorem localOff (p : Safe xs i) (l : First xs s) (K : Closed) :
    Avoids s (gate (classifier s) (tagged i K)) := by
  intro a b X e w
  obtain ⟨Z,h,z | z⟩ := l.only X w
  · exact (p Z h).1 ⟨_,_,_,z.symm.trans e,stamped _ _ _ _⟩
  · exact (p Z h).2 ⟨_,_,_,z.symm.trans e,stamped _ _ _ _⟩

theorem separate (t : Avoids s (gate (classifier s) K)) : Separate (classifier s) K := by
  intro u v a b e
  have w := (project (e.trans (gateApply _ _ _))).1.symm
  obtain ⟨_,l,r⟩ := churchRosser.mp w
  obtain ⟨_,p,q,_⟩ := classifierSmaller (t a b _ .refl) l r
  exact TwoClasses.Data.pairNotWitness _ _ 0 (project (p.sound.trans q.sound.symm)).1

theorem taggedIff :
    Beta (tagged i K ·ₗ X) (tagged i K ·ₗ Y) ↔ Beta (K ·ₗ X) (K ·ₗ Y) :=
  ⟨fun e => (project ((tagApply _ _ _).symm.trans (e.trans (tagApply _ _ _)))).2,
   fun e => (tagApply _ _ _).trans ((boxCongr .refl e).trans (tagApply _ _ _).symm)⟩

theorem keyKernel (l : First xs s) (r : Second xs i K u v) :
    Kernel (classifier s) (tagged i K) :=
  fun _ _ _ _ => ⟨fun e => (r.data _ _ _ _).mp (taggedIff.mp (project e).2),
    fun e => boxCongr (l.common _ _ _ _) (taggedIff.mpr ((r.data _ _ _ _).mpr e))⟩

theorem turnLinks (r : Second xs i K u v) (J : Closed) :
    TwoClasses.Gate.Links (tagged i K) (gate J (tagged i K)) :=
  fun a b => taggedIff.mpr (r.turn _ a b (stamped _ _ _ _) (stamped _ _ _ _))

theorem tests (l : First xs s) (r : Second xs i K u v) :
    ∀ X ∈ xs, On (classifier s) (tagged i K) X u v := by
  intro X hx
  obtain ⟨a,b⟩ := l.test X hx u v
  obtain ⟨c,d⟩ := r.test X hx (gate (classifier s) (tagged i K))
  exact onProbe ((gateApply _ _ _).trans (boxCongr a (taggedIff.mpr c)))
    ((companionApply _ _ _).trans (boxCongr b (taggedIff.mpr d)))

theorem combined (p : Safe xs i) (l : First xs s) (r : Second xs i K u v) :
    let J := classifier s
    let B := tagged i K
    let C := GeneralReturn.Probes.code J B
    Realizes 1 C ∧ (∀ x y, On J B (Projection.out C x y) x y) ∧
    (∀ X ∈ xs, On J B X u v) ∧
    (∀ X a b, ¬ On J B (outside (gate J B) X) a b) ∧
    Infinite (candidate s B) := by
  have t := localOff p l K
  have h := turnLinks r (classifier s)
  exact ⟨exactKernel (keyKernel l r) (separate t) t,onData h,tests l r,
    failRange (separate t) t h,(fullCount t h).1⟩

theorem noncommuting (p : Safe xs i) (l : First xs s)
    (r : Second xs i K (witness 0) (witness 2)) (h : enc ident ident ∈ xs) :
    let H := gate (classifier s) (tagged i K)
    let G := companion (classifier s) (tagged i K)
    ¬ Fixed L (retract H G ·ₗ enc ident ident) := by
  have a := (onIff.mp (tests l r _ h))
  have t := localOff p l K
  have z := exactKernel (keyKernel l r) (separate t) t
  intro H G f
  have e := (z _ _ _ _).mp ((Projection.fixedIff a).mp f)
  rcases e with e | e | ⟨j,e,_⟩
  · exact witnessNe (by omega) e.1
  · exact witnessNe (by omega) e.1
  rcases e with e | e
  · have w := witnessDistinct _ _ e.2
    omega
  · exact witnessNe (by omega) e.1

end FrontierResearch.GeneralReturn.Tests
