import FrontierResearch.TheoryReturn.Search

/-! Strip off the input encoding. For a classifier with the two anchor
    equations, a single zero argument can test both separate extensions. -/
namespace FrontierResearch.TheoryReturn.Scalar
open T Factor Slots SwapLabels Projection Anchors
open SuffixReturn.Rules (Pair)
open Search (Answers Scalar)
open RawChange.Ground (generated along context)
open ZeroReturn.Sequence (Universal)
local infixl:70 " ·ₗ " => T.app
variable {C U X Y A B D E : Closed} {w : Nat → Closed}

theorem move (e : Beta X Y) (h : Answers C A B X) : Answers C A B Y := by
  have keep {M t r : Closed} (m : Equations.Extend X M t r) : Equations.Extend Y M t r := by
    refine RawChange.Ground.least (generated _) ?_ m
    rintro _ _ ⟨rfl,rfl⟩
    exact .chain (.base e) (.add ⟨rfl,rfl⟩)
  obtain ⟨_,l,r⟩ := h
  exact ⟨_,keep l,keep r⟩

theorem pull (l : Equations.Extend X A Y D) (r : Equations.Extend X B Y E)
    (h : Answers C D E Y) : Answers C A B X := by
  obtain ⟨p,m,n⟩ := h
  refine ⟨p,RawChange.Ground.least (generated _) ?_ m,
    RawChange.Ground.least (generated _) ?_ n⟩
  · rintro _ _ ⟨rfl,rfl⟩
    exact l
  · rintro _ _ ⟨rfl,rfl⟩
    exact r

theorem applyPins (x : Beta (U ·ₗ A) D) (y : Beta (U ·ₗ B) E)
    (h : Answers C D E (U ·ₗ X)) : Answers C A B X :=
  pull (along (generated _) (context (generated _) U (.add ⟨rfl,rfl⟩)) .refl x)
    (along (generated _) (context (generated _) U (.add ⟨rfl,rfl⟩)) .refl y) h

theorem diagonal (k : Realizes 1 C) (h : Anchors.Hit C (enc X X)) : Scalar C X := by
  have sym : Beta (name C transposed) (name C transposed.swap) :=
    (k _ _ _ _).mpr (pairRelSwapSelf (1 : Fin 2))
  refine pull ?_ ?_ h
  · exact RawChange.Ground.slots (generated _) (.add ⟨rfl,rfl⟩) (.add ⟨rfl,rfl⟩)
  · exact RawChange.Ground.slots (generated _) (.add ⟨rfl,rfl⟩)
      (.chain (.add ⟨rfl,rfl⟩) (.base sym))

def Pins (C U : Closed) :=
  Beta (U ·ₗ Anchors.point C diag) (name C diag) ∧
  Beta (U ·ₗ Anchors.point C transposed) (name C transposed)

theorem allIff (k : Realizes 1 C) (f : Pins C U) :
    (∀ X, Anchors.Hit C X) ↔ ∀ X, Scalar C X :=
  ⟨fun h _ => diagonal k (h _),fun h _ => applyPins f.1 f.2 (h _)⟩

theorem labelAnswers (p : Pair) : Scalar C (name C p) :=
  ⟨p,.add ⟨rfl,rfl⟩,.add ⟨rfl,rfl⟩⟩

theorem isSearch (C A B : Closed) : Histories.Search (Answers C A B) := by
  have e : Answers C A B = fun x => Answers C A B (ident ·ₗ x) := by
    funext x
    exact propext ⟨move (Beta.symm Beta.root),move Beta.root⟩
  rw [e]
  exact Search.test _ _ _ _

theorem missing (s : Universal w) (m : ¬ ∀ X, Answers C A B X) :
    ∃ n, ∀ i ≥ n, ¬ Answers C A B (w i) := by
  obtain ⟨x,g⟩ := Classical.not_forall.mp m
  exact s.2.2 _ ⟨isSearch C A B,x,fun _ e a => g (move e a)⟩

theorem criterion (s : Universal w) (k : Realizes 1 C) (f : Pins C U) :
    (∀ X, Anchors.Hit C X) ↔ ∀ n, ∃ i ≥ n, Scalar C (w i) := by
  rw [allIff k f]
  constructor
  · exact fun h n => ⟨n,Nat.le_refl _,h _⟩
  · intro o
    apply Classical.byContradiction
    intro m
    obtain ⟨n,v⟩ := missing s m
    obtain ⟨i,t,a⟩ := o n
    exact v i t a

/-- At every sufficiently late argument, no label passes both tests.
    The doubled argument is L-fixed and outside the whole image. -/
theorem eventual (s : Universal w) (k : Realizes 1 C) (f : Pins C U)
    (m : ¬ ∀ X, Anchors.Hit C X) :
    ∃ n, ∀ i ≥ n, ¬ Scalar C (w i) ∧
      (∀ p, ¬ Beta (w i) (name C p)) ∧
      ¬ Anchors.Hit C (enc (w i) (w i)) ∧ ¬ InRange C (enc (w i) (w i)) := by
  obtain ⟨n,h⟩ := missing s (fun g => m ((allIff k f).mpr g))
  refine ⟨n,fun i t => ?_⟩
  have a : ∀ p, ¬ Beta (w i) (name C p) := fun p e => h i t (move e.symm (labelAnswers p))
  refine ⟨h i t,a,fun g => h i t (diagonal k g),?_⟩
  intro g
  obtain ⟨p,q,e⟩ := rangeIff.mp g
  exact a (p,q) (recover e).1

end FrontierResearch.TheoryReturn.Scalar
