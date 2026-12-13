import FrontierResearch.EnumData

/-! Iota gives a single leaf for an application tree. We compute both the
    syntax of its interpretation and the interpretation itself. -/
namespace FrontierResearch.Interpret
open T Data D E
local infixl:70 " ·ₗ " => T.app
local infixl:70 " ⬝ " => E.ap

def iota : Closed := lam (var none ·ₗ Factor.S ·ₗ Factor.K)

def term : D → Closed
  | z => iota
  | p a b => term a ·ₗ term b

def ci := p z z
def ck := p z (p z ci)
def cs := p z ck

theorem useIota (t : Closed) : Beta (iota ·ₗ t) (t ·ₗ Factor.S ·ₗ Factor.K) := .root

theorem getI : Beta (term ci) Factor.I := by
  apply (useIota iota).trans
  apply (Beta.app (useIota Factor.S) .refl).trans
  apply (Beta.app (Beta.app Beta.root .refl) .refl).trans
  apply (Beta.app Beta.root .refl).trans
  apply Beta.root.trans
  apply (Beta.app Beta.root .refl).trans
  apply Beta.root.trans
  apply Beta.lam
  apply (Beta.app Beta.root .refl).trans
  exact Beta.root

theorem getK : Beta (term ck) Factor.K := by
  have u : Beta (term (p z ci)) (Factor.S ·ₗ Factor.K) := by
    apply (Beta.app .refl getI).trans
    apply (useIota Factor.I).trans
    exact .app .root .refl
  apply (Beta.app .refl u).trans
  apply (useIota _).trans
  apply (Beta.app (Beta.app Beta.root .refl) .refl).trans
  apply (Beta.app Beta.root .refl).trans
  apply Beta.root.trans
  apply (Beta.app Beta.root .refl).trans
  exact Beta.root

theorem getS : Beta (term cs) Factor.S := by
  apply (Beta.app .refl getK).trans
  apply (useIota _).trans
  apply (Beta.app Beta.root .refl).trans
  exact Beta.root

def encode : Factor.Program → D
  | .leaf a => nomatch a
  | .s => cs
  | .k => ck
  | .i => ci
  | .node a b => p (encode a) (encode b)

theorem encodeSound (a : Factor.Program) :
    Beta (term (encode a)) (Factor.eval a) := by
  induction a with
  | leaf a => cases a
  | s => exact getS
  | k => exact getK
  | i => exact getI
  | node _ _ h g => exact .app h g

theorem covers (u : Closed) : ∃ d, Beta (term d) u :=
  ⟨_, (encodeSound _).trans (Factor.compileSound u)⟩

theorem codeBuild : Build (fun d => syntaxOf (term d)) := by
  have h : Build (pack2 (fun d _ => syntaxOf (term d))) := by
    apply Build.tree _ (fun _ => z) (fun _ => z) r
    · exact .fixed _
    · exact .fixed _
    · exact .fixed _
    · exact .right .input
    · intro _ _ _
      rfl
  exact h.two .input (.fixed z)

/-- A leaf returns ι. A node applies the first recursive result to the second. -/
def body : E :=
  test (v 0) ⬝ c iota ⬝ ((v 1 ⬝ first (v 0)) ⬝ (v 1 ⬝ second (v 0)))

def read : Closed := point (fn2 body)

theorem readSound (d : D) : Beta (read ·ₗ lit d) (term d) := by
  induction d with
  | z =>
    apply (openRec body (lit z)).trans
    exact chooseZ (w := consEnv (lit z) (consEnv read base)) (q := v 0) .refl _ _
  | p a b u t =>
    let w := consEnv (lit (p a b)) (consEnv read base)
    have h : Beta (value w (v 0)) (lit (p a b)) := .refl
    apply (openRec body _).trans
    apply (chooseP h _ _).trans
    exact .app ((Beta.app .refl (firstValue h)).trans u)
      ((Beta.app .refl (secondValue h)).trans t)

end FrontierResearch.Interpret
