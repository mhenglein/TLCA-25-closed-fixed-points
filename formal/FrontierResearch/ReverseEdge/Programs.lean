import FrontierResearch.ReverseEdge.Powers

/-! The two permitted writings, with the outer constant kept literal in the candidate computation. -/
namespace FrontierResearch.ReverseEdge.Programs
open T Factor Data D Histories FiniteSections RawChange.Ground BohmSeed Generator Menu Powers
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

def source (J : Closed) (d : D) := compile (pad (J ·ₗ Interpret.term d) AllPoints.U)

theorem bodyBuild (J : Closed) (σ : A → D) (a s k e : T A) :
    Build (fun d => enc σ (fold a s k e (source J d))) := by
  let b : Program := bracket (compile (ren some J))
  let ac := enc σ a
  let left := p ac (p (p ac (enc σ s)) (enc σ (fold a s k e b)))
  exact Build.pair (.pair (.fixed ac) (.pair (.fixed left) (Codes.branchBuild σ a s k e)))
    (.fixed (enc σ (fold a s k e (compile AllPoints.U))))

theorem wordBuild (J : Closed) :
    Build (fun d => syntaxOf (dataTerm (source J d))) := by
  simp only [syntaxOf,dataTerm,enc]
  exact Build.pair (.fixed _) (.pair (.fixed _) (.pair (.fixed _)
    (.pair (.fixed _) (bodyBuild _ _ _ _ _ _))))

theorem halfBuild (J t : Closed) : Coded (fun d => Tag.wing (source J d) t) := by
  simp only [Coded,syntaxOf,Tag.wing,const,emit,ren,dataTerm,renFold,enc]
  repeat' first | exact Build.fixed _ | exact bodyBuild _ _ _ _ _ _ | apply Build.pair

def op (J : Closed) (d : D) := J ·ₗ Interpret.term (l d)
def a (d : D) := Interpret.term (l (r d))
def b (d : D) := Interpret.term (r (r d))

theorem asked (J t : Closed) : Coded fun d => Tag.call (pad (op J d) AllPoints.U) t :=
  Build.after (.pair (.pair (.pair (.pair (halfBuild J t) (halfBuild J t)) (.fixed (syntaxOf t)))
    (.fixed (syntaxOf run))) (wordBuild J)) (.left .input)

def Correct (J : Closed) (ts : List Closed) (d : D) :=
  SameOn (pad (op J d) AllPoints.U) (tag 1 :: ts) ∧
  Injective.Periodic (op J d) (a d) ∧ Injective.Periodic (op J d) (b d)

theorem leftCode : Coded a := Interpret.codeBuild.after (.left (.right .input))
theorem rightCode : Coded b := Interpret.codeBuild.after (.right (.right .input))

theorem check (J : Closed) (ts : List Closed) : Check (Correct J ts) := by
  have o : Coded (op J) :=
    .pair (.fixed (syntaxOf J)) (Interpret.codeBuild.after (.left .input))
  exact Batch.both (Batch.every
    (T := fun t d _ => Beta (Tag.call (pad (op J d) AllPoints.U) t)
      (Tag.call (pad (op J d) AllPoints.U) (tag 0))) (tag 1 :: ts)
    (fun t => Powers.eq (asked J t) (asked J _)))
    (Batch.both (period o leftCode) (period o rightCode))

end FrontierResearch.ReverseEdge.Programs
