import FrontierResearch.FiniteInterpolation.Main
import FrontierResearch.DeedBox.Collision
import FrontierResearch.FiniteSections.Tag

/-! A searchable batch of tests at the written fixed point candidates.
Use application trees for the varying map so only one bracket step is needed. -/
namespace FrontierResearch.FiniteSections.Codes
open T Factor Data D BohmSeed FiniteIterates Projection
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

def driver : Closed := lam (lam (Slots.L ·ₗ (var (some none) ·ₗ var none)))
def operator (Q : Closed) := driver ·ₗ Q

theorem driven (Q : Closed) : Beta (operator Q) (after Q) := .root

def padded (Q : Closed) := Generator.pad (operator Q) AllPoints.U
def ask (t : Closed) (d : D) := Tag.call (padded (Interpret.term d)) t

theorem literalAsk (i : Nat) (d : D) :
    ask (tag i) d = candidate (operator (Interpret.term d)) i := Tag.literal _ _

def branch (d : D) : Program :=
  bracket (compile (ren some (Interpret.term d)))

theorem branchBuild (σ : A → D) (a s k e : T A) :
    Build (fun d => enc σ (fold a s k e (branch d))) := by
  let f := fun d (_ : D) => enc σ (fold a s k e (branch d))
  have h : Build (pack2 f) := by
    let g := fun t => p (p (enc σ a)
      (p (p (enc σ a) (enc σ s)) (l (r t)))) (r (r t))
    apply Build.tree _ (fun _ => z) (fun _ => z) g
    · exact .fixed _
    · exact .fixed _
    · exact .fixed _
    · exact .pair (.pair (.fixed _) (.pair (.fixed _) (.left (.right .input))))
        (.right (.right .input))
    · intro _ _ _; rfl
  exact h.two .input (.fixed z)

def source (d : D) := compile (Generator.pad (operator (Interpret.term d)) AllPoints.U)

theorem bodyBuild (σ : A → D) (a s k e : T A) :
    Build (fun d => enc σ (fold a s k e (source d))) := by
  let b : Program := bracket (compile (ren some driver))
  let ac := enc σ a
  let left := p ac (p (p ac (enc σ s)) (enc σ (fold a s k e b)))
  exact Build.pair (.pair (.fixed ac) (.pair (.fixed left) (branchBuild σ a s k e)))
    (.fixed (enc σ (fold a s k e (compile AllPoints.U))))

theorem wordBuild (σ : A → D) : Build (fun d => enc σ (dataTerm (source d))) := by
  simp only [dataTerm,enc]
  exact Build.pair (.fixed _) (.pair (.fixed _) (.pair (.fixed _)
    (.pair (.fixed _) (bodyBuild _ _ _ _ _))))

theorem halfBuild (t : Closed) : Build (fun d => syntaxOf (Tag.wing (source d) t)) := by
  simp only [syntaxOf,Tag.wing,const,emit,ren,dataTerm,renFold,enc]
  repeat' first | exact Build.fixed _ | exact bodyBuild _ _ _ _ _ | apply Build.pair

theorem askBuild (t : Closed) : Build (fun d => syntaxOf (ask t d)) :=
  .pair (.pair (.pair (.pair (halfBuild t) (halfBuild t)) (.fixed (syntaxOf t)))
    (.fixed (syntaxOf run))) (wordBuild Empty.elim)

end FrontierResearch.FiniteSections.Codes
