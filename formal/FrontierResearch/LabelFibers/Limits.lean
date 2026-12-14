import FrontierResearch.LabelFibers.Probe

/-! On any fixed finite set, the two slot equations through a late probe have exactly the effect of the one direct equation. -/
namespace FrontierResearch.LabelFibers.Limits
open T Slots RawChange.Ground RawChange.Patterns SuffixReturn.Rules Fiber
open ZeroReturn.Sequence (Universal)
open ZeroReturn.Probes (probe)
open Injective (box)
open Equations (Extend)
local infixl:70 " ·ₗ " => T.app

variable {w : Nat → Closed} {X Y S T₀ U V a b : Closed} {r : Rel} {p q : Pair}

def duplicate : Closed := lam (box (var none) (var none))
def wrapProbe := plugArg duplicate ZeroReturn.Probes.form
abbrev Double (x S T₀ : Closed) := Extend (wrapProbe ·ₗ x) (box S T₀)

theorem wrapped (x : Closed) : Beta (wrapProbe ·ₗ x) (box (probe x) (probe x)) := by
  apply (argEq _ _ _).trans
  apply (Beta.app .refl (ZeroReturn.Probes.formApply x)).trans
  apply Beta.trans Beta.root
  rw [Injective.subBox,sub]
  exact .refl

theorem contains {x : Closed} (t : r (probe x) S) (d : Theory r) (v : r (probe x) T₀)
    (h : Double x S T₀ X Y) : r X Y := by
  refine least d ?_ h
  rintro _ _ ⟨rfl,rfl⟩
  exact d.chain (d.base (wrapped x)) (boxEq d t v)

theorem included {x : Closed} (S T₀ : Closed) :
    Double x S T₀ (probe x) S ∧ Double x S T₀ (probe x) T₀ := by
  have z : Double x S T₀ (box (probe x) (probe x)) (box S T₀) :=
    .chain (.base (wrapped x).symm) (.add ⟨rfl,rfl⟩)
  exact ⟨along (generated _) (.apply z (.base .refl)) (Injective.fstBox _ _) (Injective.fstBox _ _),
    along (generated _) (.apply z (.base .refl)) (Injective.sndBox _ _) (Injective.sndBox _ _)⟩

theorem mono (d : Theory r) (t : r S T₀) (e : Extend S T₀ X Y) : r X Y := by
  refine least d ?_ e
  rintro _ _ ⟨rfl,rfl⟩
  exact t

theorem back (x : Closed) (e : Extend S T₀ X Y) : Double x S T₀ X Y :=
  mono (generated _) (.chain (.flip (included S T₀).1) (included S T₀).2) e

theorem passive (x a b u v : Closed) : BelowP (Double x (enc a b) (enc u v)) :=
  fun t => contains (allSlots _ _ _ _) (generated _) (allSlots _ _ _ _) t

open Data Histories in
theorem canSearch (S T₀ X Y : Closed) : Histories.Search (fun z => Double z S T₀ X Y) := by
  let runAt := fun i d => TheoryReturn.Search.verify (D.p (syntaxOf wrapProbe) i)
    (syntaxOf (box S T₀)) (syntaxOf X) (syntaxOf Y) d
  exact ⟨runAt,TheoryReturn.Search.build (.pair (.fixed _) (.left .input)) (.fixed _) (.fixed _)
    (.fixed _) (.right .input),fun _ => TheoryReturn.Search.verifyIff⟩

theorem here (e : Beta X (box a b)) (t : Double X (enc a b) T₀ U V) :
    Extend (enc a b) T₀ U V := by
  have h : Beta (probe X) (enc a b) := (ZeroReturn.Probes.cong e).trans (ZeroReturn.Probes.cover _ _)
  exact contains (.base h) (generated _) (.chain (.base h) (.add ⟨rfl,rfl⟩)) t

theorem eventually (m : Universal w) (a b T₀ X Y : Closed) :
    ∃ N, ∀ i ≥ N, Double (w i) (enc a b) T₀ X Y ↔ Extend (enc a b) T₀ X Y := by
  by_cases e : Extend (enc a b) T₀ X Y
  · exact ⟨0,fun _ _ => ⟨fun _ => e,back _⟩⟩
  obtain ⟨N,h⟩ := m.2.2 _ ⟨canSearch (enc a b) T₀ X Y,box a b,fun _ u t => e (here u t)⟩
  exact ⟨N,fun i j => ⟨fun v => (h i j v).elim,back _⟩⟩

theorem finite (m : Universal w) (a b T₀ : Closed) (l : List Closed) :
    ∃ N, ∀ i ≥ N, ∀ x ∈ l, ∀ y ∈ l,
      Double (w i) (enc a b) T₀ x y ↔ Extend (enc a b) T₀ x y := by
  have one (x : Closed) : ∃ N, ∀ i ≥ N, ∀ y ∈ l,
      Double (w i) (enc a b) T₀ x y ↔ Extend (enc a b) T₀ x y := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons y t ih =>
      obtain ⟨k,u⟩ := ih
      obtain ⟨j,v⟩ := eventually m a b T₀ x y
      refine ⟨max k j,?_⟩
      intro i h z g
      rcases List.mem_cons.mp g with rfl|r
      · exact v i (by omega)
      · exact u i (by omega) _ r
  suffices ∀ t : List Closed, ∃ N, ∀ i ≥ N, ∀ x ∈ t, ∀ y ∈ l,
      Double (w i) (enc a b) T₀ x y ↔ Extend (enc a b) T₀ x y from this l
  intro t
  induction t with
  | nil => exact ⟨0,by simp⟩
  | cons x s ih =>
    obtain ⟨k,u⟩ := ih
    obtain ⟨j,v⟩ := one x
    refine ⟨max k j,?_⟩
    intro i h z g
    rcases List.mem_cons.mp g with rfl|r
    · exact v i (by omega)
    · exact u i (by omega) _ r

theorem pairLimit (m : Universal w) (a b T₀ : Closed) (p q : Pair) :
    ∃ N, ∀ i ≥ N, Fiber (Double (w i) (enc a b) T₀) p q ↔ Fiber (Extend (enc a b) T₀) p q := by
  obtain ⟨N,u⟩ := finite m a b T₀ [p.1,p.2,q.1,q.2,witness 0,witness 1]
  refine ⟨N,fun i j => ⟨?_,Fiber.widen (fun e => back _ e)⟩⟩
  have v := u i j
  unfold Fiber Kernel Special
  rintro (e|e|⟨x,y⟩)
  · exact .inl ⟨(v _ (by simp) _ (by simp)).mp e.1,(v _ (by simp) _ (by simp)).mp e.2⟩
  · exact .inr (.inl ⟨(v _ (by simp) _ (by simp)).mp e.1,(v _ (by simp) _ (by simp)).mp e.2⟩)
  · right; right
    constructor
    · rcases x with x|x
      · exact .inl ⟨(v _ (by simp) _ (by simp)).mp x.1,(v _ (by simp) _ (by simp)).mp x.2⟩
      · exact .inr ⟨(v _ (by simp) _ (by simp)).mp x.1,(v _ (by simp) _ (by simp)).mp x.2⟩
    · rcases y with y|y
      · exact .inl ⟨(v _ (by simp) _ (by simp)).mp y.1,(v _ (by simp) _ (by simp)).mp y.2⟩
      · exact .inr ⟨(v _ (by simp) _ (by simp)).mp y.1,(v _ (by simp) _ (by simp)).mp y.2⟩

end FrontierResearch.LabelFibers.Limits
