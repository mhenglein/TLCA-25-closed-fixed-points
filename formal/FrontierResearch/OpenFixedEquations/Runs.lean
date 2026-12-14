import FrontierResearch.OpenFixedEquations.Evaluate
import FrontierResearch.FiniteSections.Menu

/-! A single waiting argument for the data. At every sufficiently late
stage of any run a whole family of solutions misses all but one anchor. -/
namespace FrontierResearch.OpenFixedEquations.Runs
open T Factor BohmSeed Bohm Probes Engine Compact Evaluate FiniteInterpolation Projection SwapLabels
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Thin Sequence DeedBox.Missed
open FiniteSections.Codes (operator driven driver)
variable {h t : Closed} {p : Key}

def names (C : Closed) (n : Nat) := (List.finRange (n+1)).map (pointAt C)

def Lands (C : Closed) (n : Nat) (H : Closed) (i : Fin (n+1)) :=
  ∃ u : Closed, Beta (H ·ₗ u) (pointAt C i)

def Center (C : Closed) (n : Nat) (h : Closed) (i : Fin (n+1)) :=
  Lands C n h i ∧ ∀ j, Lands C n h j → i = j

def ask (h w : Closed) := lam (ren some h ·ₗ var none ·ₗ ren some w)

theorem askAt (h w Q : Closed) : Beta (ask h w ·ₗ Q) (h ·ₗ Q ·ₗ w) := by
  apply Beta.trans .root
  rw [sub,sub,cancel,cancel]; exact .refl

theorem test (r : Realizes n C) :
    ∃ w : Closed, ∀ h Q : Closed, Trial.Good C Q (h ·ₗ Q ·ₗ w) →
      Fixed (after Q) (h ·ₗ Q ·ₗ w) → ∃ i, Center C n (h ·ₗ Q) i := by
  obtain ⟨w,v⟩ := FiniteSections.Menu.wait (names C n)
  refine ⟨w,?_⟩
  intro h Q g f
  obtain ⟨i,a⟩ := (restrictedIff r _).mp (Count.one g f)
  have m (i : Fin (n+1)) : pointAt C i ∈ names C n :=
    List.mem_map_of_mem (List.mem_finRange i)
  refine ⟨i,⟨w,a⟩,?_⟩
  rintro j ⟨u,b⟩
  exact pointAtDistinct r _ _ (a.symm.trans ((v (h ·ₗ Q) u
    ⟨_,m i,a⟩ ⟨_,m j,b⟩).trans b))

theorem uniform (r : Realizes n C) (a : Runs C q) :
    ∃ w : Closed, ∀ h : Closed, Late fun j =>
      Fixed (after (q j)) (h ·ₗ q j ·ₗ w) → ∃ i, Center C n (h ·ₗ q j) i := by
  obtain ⟨w,u⟩ := test r
  refine ⟨w,?_⟩
  intro h
  obtain ⟨k,v⟩ := a (ask h w)
  exact ⟨k,fun j d => u _ _ (Trial.transport .refl (askAt _ _ _) (v j d))⟩

def family : Closed := lam (closedIn Uniform.classifier ·ₗ (closedIn driver ·ₗ var none))

theorem familyAt (Q : Closed) : Beta (family ·ₗ Q) (picker (direct (after Q))) := by
  apply Beta.trans .root
  simp only [sub,closedSub,closedSelf,plug]
  exact (Beta.app .refl (driven _)).trans (Uniform.classEq _)

theorem familyFixed (Q t : Closed) : Fixed (after Q) (family ·ₗ Q ·ₗ t) :=
  Image.stable ((Beta.app (familyAt _) .refl).trans (pick _ _)).symm
    (Compact.fixed (directWorks _) _)

theorem anchors (r : Realizes n C) (a : Runs C q) :
    Late fun j => ∀ i : Fin (n+1), Fixed (after (q j)) (pointAt C i) := by
  have v (i : Fin (n+1)) : Late fun j => Fixed (after (q j)) (pointAt C i) := by
    obtain ⟨d,e⟩ := (restrictedIff r _).mpr ⟨i,.refl⟩
    obtain ⟨k,b⟩ := Count.agrees a d
    exact ⟨k,fun j u => (afterApply _ _).trans ((Beta.app .refl (b j u)).trans e)⟩
  obtain ⟨k,b⟩ := Thin.finite (T := fun i j => Fixed (after (q j)) (pointAt C i))
    (List.finRange (n+1)) (fun i _ => v i)
  exact ⟨k,fun j u i => b j u i (List.mem_finRange i)⟩

def Isolated (C : Closed) (n : Nat) (F : Closed) :=
  (∀ i : Fin (n+1), Fixed F (pointAt C i)) ∧
  ∃ i : Fin (n+1), ∀ j : Fin (n+1), Admits (direct F) (pointAt C j) ↔ i = j

theorem isolates (r : Realizes n C) (a : Runs C q) :
    Late fun j => Isolated C n (after (q j)) := by
  obtain ⟨w,v⟩ := uniform r a
  obtain ⟨k,b⟩ := bothLate (anchors r a) (v family)
  refine ⟨k,?_⟩
  intro j u
  obtain ⟨f,g⟩ := b j u
  obtain ⟨i,⟨t,h⟩,l⟩ := g (familyFixed _ _)
  have e (x : Closed) := (Beta.app (familyAt (q j)) (show Beta x x from .refl)).trans (pick _ _)
  refine ⟨f,i,?_⟩
  intro y
  constructor
  · rintro ⟨x,d⟩
    exact l y ⟨x,(e x).trans d⟩
  rintro rfl
  exact ⟨t,(e t).symm.trans h⟩


theorem gap (h : Isolated C n F) (d : 0 < n) :
    ∃ X, Fixed F X ∧ ¬ Admits (direct F) X := by
  obtain ⟨a,i,b⟩ := h
  let j : Fin (n+1) := if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  refine ⟨pointAt C j,a j,?_⟩
  intro v
  have m := congrArg Fin.val ((b j).mp v)
  unfold j at m
  split at m <;> dsimp at m <;> omega

theorem excluded (u : Implements p F) (h : Fixed F X) (b : ¬ Admits p X) :
    (¬ Two p) ∧ ¬ ∃ D, At p X D omegaTerm ∧ At p X D (UniformViews.Spine.pad omegaTerm 2) := by
  constructor
  · intro v
    obtain ⟨K,k⟩ := twoIff.mp v
    exact b ⟨_,onFixed u k h⟩
  rintro ⟨_,a,g⟩
  exact b (extract a g)

theorem late (r : Realizes n C) (d : 0 < n) (a : Runs C q) :
    Late fun j => ¬ Two (direct (after (q j))) := by
  obtain ⟨k,u⟩ := isolates r a
  refine ⟨k,?_⟩
  intro j m
  obtain ⟨_,f,b⟩ := gap (u j m) d
  exact (excluded (directWorks _) f b).1

theorem prescribed (r : Realizes n C) (a : Trial.FiniteTests C) (l : List Closed) :
    ∃ Q, (∀ w ∈ l, OneContext.Local.Hit C Q w) ∧ Isolated C n (after Q) := by
  obtain ⟨q,_,v⟩ := Sequence.forward a
  obtain ⟨k,b⟩ := bothLate (Thin.finite (T := fun w i => Trial.Good C (q i) w) l
    (fun w _ => Sequence.constant v w)) (isolates r v)
  obtain ⟨t,g⟩ := b k (Nat.le_refl k)
  exact ⟨q k,fun w e => (t w e).1,g⟩

theorem represented (r : Realizes n C) (a : Runs C q) (b : Main.Represents q F)
    (u : Implements p F) :
    (∀ i : Fin (n+1), Fixed F (pointAt C i)) ∧
    ∃ i : Fin (n+1), ∀ j : Fin (n+1), Admits p (pointAt C j) ↔ i = j := by
  obtain ⟨g,v⟩ := Main.recovery a b
  have m (X : Closed) : Fixed F X ↔ ∃ i : Fin (n+1), Beta X (pointAt C i) :=
    (show Fixed F X ↔ Fixed (after (after F)) X from
      ⟨fun w => (v X).trans w,fun w => (v X).symm.trans w⟩).trans
        ((afterIff g X).trans (restrictedIff r X))
  obtain ⟨z,k⟩ := FiniteSections.Menu.wait (names C n)
  have e (x : Closed) : Listed (names C n) (picker p ·ₗ x) := by
    obtain ⟨j,t⟩ := (m _).mp (Compact.fixed u x)
    exact ⟨_,List.mem_map_of_mem (List.mem_finRange j),(pick _ _).trans t⟩
  obtain ⟨i,c⟩ := (m _).mp (Compact.fixed u z)
  refine ⟨fun i => (m _).mpr ⟨i,.refl⟩,i,?_⟩
  intro j
  constructor
  · rintro ⟨x,h⟩
    exact pointAtDistinct r _ _ (((pick _ _).trans c).symm.trans
      ((k _ x (e z) (e x)).trans ((pick _ _).trans h)))
  rintro rfl
  exact ⟨z,c⟩

end FrontierResearch.OpenFixedEquations.Runs
