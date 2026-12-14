import FrontierResearch.OrdinaryLimits.Switch

/-! Interpolate the combined operation. Take both components back by closed precomposition. -/
namespace FrontierResearch.OrdinaryLimits.Transfer
open T Factor Slots SwapLabels Projection Histories FiniteInterpolation Thin Sequence Ground Switch
open Injective (box fst snd fstBox sndBox)
open OneContext.Local (Hit stable)
open RepresentedActions
open TestPair (Find Code lit first second both each)
open DeedBox.Missed (ClosedUnder)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C h g w x y t : Closed} {A : Closed → Prop} {n i j : Nat}
variable {G H U V : Closed → Closed} {q : Nat → Closed}

open DeedBox.Missed (post applyPost)

theorem compose (a : Local H) (b : Local U) : Local (fun x => H (U x)) := by
  intro l
  obtain ⟨u,f⟩ := b l
  obtain ⟨h,d⟩ := a (l.map U)
  exact ⟨post h u,fun x e => (applyPost _ _ _).trans
    ((Beta.app .refl (f _ e)).trans (d _ (List.mem_map.mpr ⟨x,e,rfl⟩)))⟩

theorem insert (b : Local U) : Local (input U) := by
  intro l
  obtain ⟨u,f⟩ := b (l.map extract)
  exact ⟨write u,fun x e => writeApply (f _ (List.mem_map.mpr ⟨x,e,rfl⟩))⟩

theorem combine (a : Acts C H) (b : Local U) : Acts C (add H U) := by
  refine ⟨compose (H := H) (U := input U) a.1 (insert b),fun _ => a.2.1 _,?_⟩
  exact fun x d => (Ground.congr a.1 (Switch.fixed _ b d)).trans (a.2.2 _ d)

theorem old (a : Local H) (U : Closed → Closed) (x : Closed) :
    Beta (add H U (put K ·ₗ x)) (H x) :=
  Ground.congr a (Switch.left U x)

theorem fresh (a : Acts C H) (b : Local U) (d : ∀ x, InRange C (U x)) (x : Closed) :
    Beta (add H U (put L ·ₗ x)) (U x) :=
  (Ground.congr a.1 (Switch.right b x)).trans (a.2.2 _ (d x))

theorem realizes (a : Realizer H h) (b : Realizer U g) :
    Realizer (add H U) (post h (write g)) :=
  fun _ => (applyPost _ _ _).trans
    ((Beta.app .refl (writeApply (b _))).trans (a _))

theorem split (a : Acts C H) (b : Local U) (d : ∀ x, InRange C (U x))
    (e : Realizer (add H U) h) :
    Realizer H (post h (put K)) ∧ Realizer U (post h (put L)) :=
  ⟨fun _ => (applyPost _ _ _).trans ((e _).trans (old a.1 _ _)),
    fun _ => (applyPost _ _ _).trans ((e _).trans (fresh a b d _))⟩

theorem iffBoth (a : Acts C H) (b : Local U) (d : ∀ x, InRange C (U x)) :
    (∃ h, Realizer (add H U) h) ↔ (∃ h, Realizer H h) ∧ ∃ g, Realizer U g := by
  constructor
  · rintro ⟨_,e⟩
    have m := split a b d e
    exact ⟨⟨_,m.1⟩,⟨_,m.2⟩⟩
  rintro ⟨⟨_,u⟩,⟨_,v⟩⟩
  exact ⟨_,realizes u v⟩


theorem preserve (a : Retracts C h) (g : Closed) : Retracts C (post h (write g)) := by
  have e : Realizer (fun x => h ·ₗ x) h := fun _ => .refl
  have f : Realizer (fun x => g ·ₗ x) g := fun _ => .refl
  exact Ground.apply (combine ⟨real e,a⟩ (real f)).2 (realizes e f)

theorem converge (a : Realizer H h) (s : Settles q U) :
    Settles (fun i => post h (write (q i))) (add H U) := by
  intro x
  obtain ⟨k,d⟩ := s (extract x)
  exact ⟨k,fun i e => (applyPost _ _ _).trans
    ((Beta.app .refl (writeApply (d i e))).trans (a _))⟩


end FrontierResearch.OrdinaryLimits.Transfer
