import FrontierResearch.JointImages.Test

/-! A path can use a new closed control at every step. The search
    certificate is a tree of control codes and one conversion. -/
namespace FrontierResearch.TwoCoordinate.Paths
open T Stages Recurrence
open Injective (box fst snd boxCongr fstBox sndBox project it itCongr subBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {U V X Y Z A B F P Q R H : Closed} {i j n : Nat} {c : Stages.Data}
open Data D Histories
open JointImages.Test (firstD secondD fstBuild sndBuild)

def run (U : Closed) : D → Closed → Closed
  | z, X => X
  | p a b, X => U ·ₗ Interpret.term a ·ₗ run U b X

def can (U X Y : Closed) := ∃ d, Beta (run U d X) Y

theorem runCongr (g : Beta U V) (h : Beta X Y) (d : D) :
    Beta (run U d X) (run V d Y) := by
  induction d with
  | z => exact h
  | p a b _ ih => exact .app (.app g .refl) ih

theorem canCongr (g : Beta U V) (h : Beta X Y) (k : Beta A B) (e : can U X A) :
    can V Y B := by
  obtain ⟨d,r⟩ := e
  exact ⟨d,(runCongr g h d).symm.trans (r.trans k)⟩

theorem same (U : Closed) (h : Beta X Y) : can U X Y := ⟨z,h⟩

theorem more (l : can U X Y) (P : Closed) (h : Beta (U ·ₗ P ·ₗ Y) Z) : can U X Z := by
  obtain ⟨d,b⟩ := l
  obtain ⟨a,f⟩ := Interpret.covers P
  exact ⟨p a d,(Beta.app (.app .refl f) b).trans h⟩

theorem edge (U P X : Closed) : can U X (U ·ₗ P ·ₗ X) :=
  more (same U (.refl (m := X))) P .refl

theorem follow (l : can U X Y) (r : can U Y Z) : can U X Z := by
  obtain ⟨d,q⟩ := r
  induction d generalizing Z with
  | z => exact canCongr .refl .refl q l
  | p a b _ ih => exact more (ih (Z := run U b Y) .refl) (Interpret.term a) q

def code : D → D → D
  | z, e => r e
  | p a b, e => p (p (l e) (syntaxOf (Interpret.term a))) (code b e)

theorem codeBuild : Build (pack2 code) := by
  apply Build.tree _ r r (fun t =>
    p (p (l (r (l t))) (syntaxOf (Interpret.term (l (l (l t)))))) (r (r t)))
  · exact .right .input
  · exact .right .input
  · exact .right .input
  · exact .pair (.pair (.left (.right (.left .input)))
      (Interpret.codeBuild.after (.left (.left (.left .input))))) (.right (.right .input))
  · intro _ _ _
    rfl

theorem codeCorrect (U X : Closed) (d : D) :
    code d (p (syntaxOf U) (syntaxOf X)) = syntaxOf (run U d X) := by
  induction d with
  | z => rfl
  | p a b _ ih => rw [code,ih]; rfl

def next (t : Closed) := fst (fst t) ·ₗ snd (fst t) ·ₗ snd t
def keeps (t : Closed) := Beta (fst (next t)) (fst (snd t))
def returns (t : Closed) := can (fst (fst t)) (next t) (snd t)
def accept (t : Closed) := keeps t ∧ returns t

theorem nextCongr (h : Beta X Y) : Beta (next X) (next Y) :=
  .app (.app (.app (.app h .refl) .refl) (.app (.app h .refl) .refl)) (.app h .refl)

theorem stable : DeedBox.Missed.ClosedUnder accept := by
  intro x y e a
  exact ⟨(Beta.app (nextCongr e.symm) .refl).trans (a.1.trans (.app (.app e .refl) .refl)),
    canCongr (.app (.app e .refl) .refl) (nextCongr e) (.app e .refl) a.2⟩

theorem reads (U P X : Closed) :
    accept (box (box U P) X) ↔
    Beta (fst (U ·ₗ P ·ₗ X)) (fst X) ∧ can U (U ·ₗ P ·ₗ X) X := by
  have a := fstBox (box U P) X
  have b := sndBox (box U P) X
  have d := (Beta.app a .refl).trans (fstBox U P)
  have e : Beta (next (box (box U P) X)) (U ·ₗ P ·ₗ X) :=
    .app (.app d ((Beta.app a .refl).trans (sndBox U P))) b
  exact ⟨fun ⟨g,h⟩ => ⟨(Beta.app e.symm .refl).trans (g.trans (.app b .refl)),canCongr d e b h⟩,
    fun ⟨g,h⟩ => ⟨(Beta.app e .refl).trans (g.trans (.app b.symm .refl)),
      canCongr d.symm e.symm b.symm h⟩⟩

theorem search : Search accept := by
  have a := fstBuild (fstBuild .input)
  have b := sndBuild (fstBuild .input)
  have x := sndBuild .input
  have f := Build.pair (.pair a b) x
  apply ZeroReturn.Interpolation.bothTest
  · exact JointImages.Test.compare (fstBuild f) (fstBuild x) (fun _ => rfl) (fun _ => rfl)
  let verify := fun t d => comparison.verify
    (p (p (code (l d) (p (firstD (firstD t))
      (p (p (firstD (firstD t)) (secondD (firstD t))) (secondD t)))) (secondD t)) (r d))
  refine ⟨verify,comparison.build.after (.pair (.pair
    (codeBuild.two (.left (.right .input)) (.pair (a.after (.left .input)) (f.after (.left .input))))
    (x.after (.left .input))) (.right (.right .input))),?_⟩
  intro t
  have spec (d : D) :
      verify (syntaxOf t) d = comparison.verify (p (p
        (syntaxOf (run (fst (fst t)) (l d) (next t))) (syntaxOf (snd t))) (r d)) := by
    rw [← codeCorrect]
    rfl
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨s,v⟩ := (comparison.correct _ _).mp h
    exact ⟨p d s,(spec _).trans v⟩
  rintro ⟨d,h⟩
  exact ⟨l d,(comparison.correct _ _).mpr ⟨r d,(spec d).symm.trans h⟩⟩

theorem inhabited : accept (box (box (const ident) ident) ident) := by
  have h : Beta (const ident ·ₗ ident ·ₗ ident) ident :=
    (Beta.app (constApply _ _) .refl).trans .root
  exact (reads _ _ _).mpr ⟨.app h .refl,same _ h⟩

end FrontierResearch.TwoCoordinate.Paths
