import FrontierResearch.ChoiceOrbits.Stream
import FrontierResearch.ChoiceOrbits.Delay

/-! Requests for stored periodic histories, with the operator
    itself chosen in the request. -/
namespace FrontierResearch.ChoiceOrbits.Bridge
open T Histories Equations RawChange.Ground ChoiceOrbits.Stream TailAssignments Data D
open Injective (it itCongr box fst snd fstBox sndBox subBox boxCongr Periodic periodicCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F G A B X Y a b x y u v : Closed} {P : TailAssignments.Test} {s : Nat → Closed}

def iterCode (d e : D) := power (l e) d (r e)

theorem iterBuild : Build (pack2 iterCode) := by
  apply Build.tree _ r r (fun t => p (l (r (l t))) (r (r t)))
  · exact .right .input
  · exact .right .input
  · exact .right .input
  · exact .pair (.left (.right (.left .input))) (.right (.right .input))
  · intro _ _ _
    rfl

def verify (f t d : D) :=
  comparison.verify (p (p (power (p (syntaxOf link) f) (ns (l d)) t) t) (r d))

theorem periodBuild {a b d : D → D} (h : Build a) (g : Build b) (k : Build d) :
    Build (fun w => verify (a w) (b w) (d w)) :=
  comparison.build.after (.pair (.pair (iterBuild.two (.pair (.fixed z) (.left k))
    (.pair (.pair (.fixed _) h) g)) g) (.right k))

theorem verifies (F t : Closed) :
    Periodic (StreamGap.step F) t ↔ ∃ d, verify (syntaxOf F) (syntaxOf t) d = z := by
  constructor
  · intro u
    obtain ⟨i,e⟩ := periodicCongr (linkAt F).symm .refl u
    obtain ⟨d,h⟩ := (comparison.correct _ _).mp e
    refine ⟨p (unary i) d,?_⟩
    unfold verify
    change comparison.verify (p (p (power (syntaxOf (link ·ₗ F)) (ns (unary i))
      (syntaxOf t)) _) d) = _
    simp only [powerCode,ns,depth,depthUnary]
    exact h
  rintro ⟨d,w⟩
  change comparison.verify (p (p (power (syntaxOf (link ·ₗ F)) (ns (l d))
    (syntaxOf t)) _) (r d)) = z at w
  simp only [powerCode,ns,depth] at w
  exact periodicCongr (linkAt F) .refl
    ⟨_,(comparison.correct _ _).mpr ⟨_,w⟩⟩

def op (d : D) := Interpret.term (l (l d))
def goal (d : D) := Interpret.term (r (l d))

theorem opBuild : Build (fun d => syntaxOf (op (r d))) :=
  Interpret.codeBuild.after (.left (.left (.right .input)))

theorem goalBuild : Build (fun d => syntaxOf (goal (r d))) :=
  Interpret.codeBuild.after (.right (.left (.right .input)))

def turn : Closed := lam (lam (var none ·ₗ var (some none)))

theorem turnAt (F u : Closed) : Beta (turn ·ₗ F ·ₗ u) (u ·ₗ F) := by
  apply (Beta.app Beta.root .refl).trans
  simp only [sub,up,plug]
  apply Beta.trans Beta.root
  simp only [sub,plug,cancel]
  exact .refl

def book : Scan.Requests where
  check d := verify (syntaxOf (op (r d))) (syntaxOf (goal (r d))) (l d)
  op d := turn ·ₗ op (r d)
  target d := goal (r d)
  testBuild := periodBuild opBuild goalBuild (.left .input)
  opBuild := .pair (.fixed _) opBuild
  targetBuild := goalBuild

theorem deep : Scan.Deep book roll := by
  intro d h n
  have q : Periodic (StreamGap.step (op (r d))) (goal (r d)) :=
    (verifies _ _).mpr ⟨l d,h⟩
  obtain ⟨b,e⟩ := Tail.once (Tail.periodDeep q) n
  refine ⟨const b,(turnAt _ _).trans ((commute _ _ _).trans ?_)⟩
  exact (itCongr .refl n (constApply _ _)).trans e

theorem cover {t : Closed} (pd : Periodic (StreamGap.step F) t) :
    ∃ d, book.check d = z ∧ (∀ u, Beta (book.op d ·ₗ u) (u ·ₗ F)) ∧ Beta (book.target d) t := by
  obtain ⟨i,r₀⟩ := Interpret.covers F
  obtain ⟨j,r₁⟩ := Interpret.covers t
  have p' := periodicCongr (linkAt F).symm .refl pd
  have w := periodicCongr (.app .refl r₀.symm) r₁.symm p'
  obtain ⟨l',q⟩ := (verifies _ _).mp (periodicCongr (linkAt _) .refl w)
  exact ⟨p l' (p (p i j) z),q,fun u => (turnAt _ u).trans (.app .refl r₀),r₁⟩

end FrontierResearch.ChoiceOrbits.Bridge
