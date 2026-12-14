import FrontierResearch.JointImages.Block
import FrontierResearch.ZeroReturn.Interpolation
import FrontierResearch.Spectrum

/-! A single fixed search suffices for every parameter. The tag
    distinguishes copies and supplies a pair of functions to compare. -/
namespace FrontierResearch.JointImages.Test
open T Data D Histories Block
open Injective (box fst snd fstBox sndBox project)
open DeedBox.Missed (ClosedUnder)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {t x y h f g : Closed}

def test (t x : Closed) :=
  Beta (fst (snd t) ·ₗ fst x) (snd (snd t) ·ₗ fst x)

def accept (u : Closed) :=
  Fixed (fst (snd u)) (snd (snd u)) ∧ test (fst u) (snd (snd u))

def raw (t h x : Closed) := box t (box h x)
def tag (i : Nat) (a b : Closed) := box (witness i) (box a b)
def base := tag 0 ident ident

theorem iffOf (l : Beta f g) (r : Beta x y) : Beta f x ↔ Beta g y :=
  ⟨fun p => l.symm.trans (p.trans r),fun p => l.trans (p.trans r.symm)⟩

theorem testIff (d : Beta t h) (e : Beta x y) : test t x ↔ test h y :=
  iffOf (.app (.app (.app d .refl) .refl) (.app e .refl))
    (.app (.app (.app d .refl) .refl) (.app e .refl))

theorem stable : ClosedUnder accept := by
  intro x y e p
  have j : Beta (fst (snd x)) (fst (snd y)) := .app (.app e .refl) .refl
  have k : Beta (snd (snd x)) (snd (snd y)) := .app (.app e .refl) .refl
  exact ⟨(Spectrum.fixedCongr j k).mp p.1,(testIff (.app e .refl) k).mp p.2⟩

theorem reads (t h x : Closed) : accept (raw t h x) ↔ Fixed h x ∧ test t x := by
  have d : Beta (fst (raw t h x)) t := fstBox _ _
  have e : Beta (snd (raw t h x)) (box h x) := sndBox _ _
  have l : Beta (fst (snd (raw t h x))) h := (Beta.app e .refl).trans (fstBox _ _)
  have r : Beta (snd (snd (raw t h x))) x := (Beta.app e .refl).trans (sndBox _ _)
  exact and_congr (Spectrum.fixedCongr l r) (testIff d r)

theorem checks (i : Nat) (a b x : Closed) :
    test (tag i a b) x ↔ Beta (a ·ₗ fst x) (b ·ₗ fst x) := by
  have e : Beta (snd (tag i a b)) (box a b) := sndBox _ _
  have l : Beta (fst (snd (tag i a b))) a := (Beta.app e .refl).trans (fstBox _ _)
  have r : Beta (snd (snd (tag i a b))) b := (Beta.app e .refl).trans (sndBox _ _)
  exact iffOf (.app l .refl) (.app r .refl)

theorem always (x : Closed) : test base x := (checks _ _ _ _).mpr .refl
theorem different (a b : Closed) : ¬ Beta base (tag 1 a b) :=
  fun e => Nat.zero_ne_one (witnessDistinct _ _ (project e).1)

theorem compare {M N : Closed → Closed} {m n : D → D} (u : Build m) (v : Build n)
    (l : ∀ x, m (syntaxOf x) = syntaxOf (M x)) (r : ∀ x, n (syntaxOf x) = syntaxOf (N x)) :
    Search (fun x => Beta (M x) (N x)) := by
  refine ⟨fun x s => comparison.verify (p (p (m x) (n x)) s),
    comparison.build.after (.pair (.pair (u.after (.left .input)) (v.after (.left .input)))
      (.right .input)),fun x => ?_⟩
  dsimp only
  rw [l,r]
  exact comparison.correct _ _

def firstD (x : D) := p x (syntaxOf Factor.K)
def secondD (x : D) := p x (syntaxOf (const ident))
theorem fstBuild {m : D → D} (u : Build m) : Build (fun x => firstD (m x)) :=
  .pair u (.fixed _)
theorem sndBuild {m : D → D} (u : Build m) : Build (fun x => secondD (m x)) :=
  .pair u (.fixed _)

theorem search : Search accept := by
  have tagD := sndBuild (fstBuild .input)
  have argD := sndBuild (sndBuild .input)
  apply ZeroReturn.Interpolation.bothTest
  · exact compare (.pair (fstBuild (sndBuild .input)) argD) argD (fun _ => rfl) (fun _ => rfl)
  exact compare (.pair (fstBuild tagD) (fstBuild argD))
    (.pair (sndBuild tagD) (fstBuild argD)) (fun _ => rfl) (fun _ => rfl)

theorem classifier : ∃ C, Exact accept C :=
  partition search stable ((reads base ident ident).mpr ⟨identFixed _,always _⟩)

end FrontierResearch.JointImages.Test
