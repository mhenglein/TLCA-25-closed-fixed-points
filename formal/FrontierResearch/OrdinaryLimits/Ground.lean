import FrontierResearch.OrdinaryInterpolation.Main

/-! A return as an operation on ordinary closed classes can admit finite
    interpolation without any assumed closed term representing the operation. -/
namespace FrontierResearch.OrdinaryLimits.Ground
open T Factor Slots SwapLabels Projection Histories FiniteInterpolation Thin Sequence ZeroReturn.Sequence
open Injective (box fst snd fstBox sndBox)
open OneContext.Local (Hit stable)
open RepresentedActions
open TestPair (Find Code lit first second both each)
open DeedBox.Missed (ClosedUnder)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C h g w x y t : Closed} {A : Closed → Prop} {n i j : Nat}
variable {G H U V : Closed → Closed} {q : Nat → Closed}

def Matches (H : Closed → Closed) (l : List Closed) (h : Closed) :=
  ∀ x ∈ l, Beta (h ·ₗ x) (H x)

def Local (H : Closed → Closed) := ∀ l : List Closed, ∃ h, Matches H l h

def Realizer (H : Closed → Closed) (h : Closed) :=
  ∀ x, Beta (h ·ₗ x) (H x)

def Settles (q : Nat → Closed) (H : Closed → Closed) :=
  ∀ x, Late fun i => Beta (q i ·ₗ x) (H x)

def Return (C : Closed) (H : Closed → Closed) :=
  (∀ x, InRange C (H x)) ∧ ∀ x, InRange C x → Beta (H x) x

def Acts (C : Closed) (H : Closed → Closed) := Local H ∧ Return C H

theorem congr (l : Local H) (e : Beta x y) : Beta (H x) (H y) := by
  obtain ⟨h,m⟩ := l [x,y]
  exact (m x (by simp)).symm.trans ((Beta.app .refl e).trans (m y (by simp)))

theorem real (e : Realizer H h) : Local H := fun _ => ⟨h,fun x _ => e x⟩

theorem apply (a : Return C H) (e : Realizer H h) : Retracts C h :=
  ⟨fun x => (a.1 x).transport (e x),fun x b => (e x).trans (a.2 x b)⟩

theorem approximate (b : Settles q H) : Local H := by
  intro l
  obtain ⟨k,m⟩ := Thin.finite (T := fun x i => Beta (q i ·ₗ x) (H x)) l
    (fun x _ => b x)
  exact ⟨q k,m k (Nat.le_refl k)⟩

theorem fromRun (u : Runs C q) (b : Settles q H) : Acts C H := by
  refine ⟨approximate b,?_,?_⟩
  · intro x
    obtain ⟨k,m⟩ := bothLate (constant u x) (b x)
    obtain ⟨d,e⟩ := m k (Nat.le_refl k)
    exact d.1.1.transport e.symm
  rintro x ⟨w,h⟩
  obtain ⟨k,m⟩ := bothLate (constant u w) (b x)
  obtain ⟨d,e⟩ := m k (Nat.le_refl k)
  exact e.symm.trans ((Beta.app .refl h).trans (d.1.2.trans h.symm))

theorem closed (H : Closed → Closed) (l : List Closed) : ClosedUnder (Matches H l) :=
  fun {_ _} e a x m => (Beta.app e.symm .refl).trans (a x m)

theorem find (H : Closed → Closed) (l : List Closed) :
    Histories.Search (Matches H l) := by
  induction l with
  | nil =>
    exact ⟨fun _ _ => Data.D.z,.fixed _,fun x =>
      ⟨fun _ => ⟨Data.D.z,rfl⟩,fun _ i h => (List.not_mem_nil h).elim⟩⟩
  | cons x l ih =>
    have t : Histories.Search (fun h => Beta (h ·ₗ x) (H x)) := by
      let a := Data.syntaxOf x
      let b := Data.syntaxOf (H x)
      exact ⟨fun w r => Histories.comparison.verify (Data.D.p (Data.D.p (Data.D.p w a) b) r),
        Histories.comparison.build.after (.pair
          (.pair (.pair (.left .input) (.fixed _)) (.fixed _)) (.right .input)),
        fun _ => Histories.comparison.correct _ _⟩
    have e : Matches H (x::l) = fun h => Beta (h ·ₗ x) (H x) ∧ Matches H l h := by
      funext h
      exact propext List.forall_mem_cons
    rw [e]
    exact ZeroReturn.Interpolation.bothTest t ih

theorem sufficient (a : Acts C H) (l : List Closed) : Trial.All C (Matches H l) := by
  intro s
  obtain ⟨h,m⟩ := a.1 (l ++ s ++ s.map (fun x => P C ·ₗ x))
  refine ⟨h,fun x b => m x (List.mem_append_left _ (List.mem_append_left _ b)),?_⟩
  intro x u
  exact ⟨(a.2.1 x).transport (m _ (List.mem_append_left _ (List.mem_append_right _ u))),
    (m _ (List.mem_append_right _ (List.mem_map.mpr ⟨x,u,rfl⟩))).trans
      (a.2.2 _ ⟨x,.refl⟩)⟩

theorem toRun (a : Acts C H) : ∃ q, Stable q ∧ Runs C q ∧ Settles q H := by
  let l := fun i : Nat => (List.range (i+1)).map prog
  let ok := fun i => Trial.self (find H (l i)) (closed H (l i)) (sufficient a (l i)) (l i)
  let f := fun i => Classical.choose (ok i)
  obtain ⟨s,h,g⟩ := settle f
  have mem (i k : Nat) (b : i ≥ k) : prog k ∈ l (s i) :=
    List.mem_map.mpr ⟨k,List.mem_range.mpr (by have := h i; omega),rfl⟩
  refine ⟨_,g,?_,?_⟩
  · intro t
    obtain ⟨k,e⟩ := FiniteInterpolation.Sequence.listed t
    exact ⟨k,fun i u => Trial.transport .refl (.app e .refl)
      ((Classical.choose_spec (ok _)).2 _ (mem i k u))⟩
  intro x
  obtain ⟨k,e⟩ := FiniteInterpolation.Sequence.listed x
  exact ⟨k,fun i u => (Beta.app .refl e.symm).trans
    (((Classical.choose_spec (ok _)).1 _ (mem i k u)).trans (congr a.1 e))⟩

theorem criterion : Acts C H ↔ ∃ q, Stable q ∧ Runs C q ∧ Settles q H :=
  ⟨toRun, fun ⟨_,_,u,b⟩ => fromRun u b⟩

end FrontierResearch.OrdinaryLimits.Ground
