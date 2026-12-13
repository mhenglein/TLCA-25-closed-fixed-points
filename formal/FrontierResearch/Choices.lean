import FrontierResearch.Interpret
import FrontierResearch.Scripts
import FrontierResearch.Stages

/-! A closed chooser covers all fixed point combinators modulo β.
    It checks two reductions under the binder of a fresh variable. -/
namespace FrontierResearch.Choices
open T Data D E
local infixl:70 " ·ₗ " => T.app
local infixl:70 " ⬝ " => E.ap

def fresh : Stages.Body := var none
def call (Y : Closed) : Stages.Body := ren some Y ·ₗ fresh
def Fpc (Y : Closed) : Prop := Beta (call Y) (fresh ·ₗ call Y)

theorem turing : Fpc Stages.Y := (Stages.fixedUnroll fresh).red.sound

theorem notIdent : ¬ Fpc ident := by
  intro h
  have f : Beta (call ident) fresh := .root
  have b := f.symm.trans (h.trans (.app .refl f))
  cases rigidBeta (rigidSpine (none : Option Empty) 0) (rigidSpine _ 1) b

theorem transfer {Y Z : Closed} (b : Beta Y Z) (h : Fpc Y) : Fpc Z := by
  have k : Beta (call Y) (call Z) := .app (Factor.weaken b some) .refl
  exact k.symm.trans (h.trans (.app .refl k))

theorem fpcIff (Y : Closed) :
    Fpc Y ↔ Beta (lam (call Y)) (lam (fresh ·ₗ call Y)) := by
  refine ⟨fun h => .lam h, fun h => ?_⟩
  obtain ⟨_,u,v⟩ := churchRosser.mp h
  obtain ⟨c,rfl,w⟩ := Shorten.binder u
  obtain ⟨_,e,t⟩ := Shorten.binder v
  cases T.lam.inj e
  exact w.sound.trans t.sound.symm

/-- `arg d` is the tree for a closed term. The next two fields are scripts. -/
def arg (d : D) := l d
def probe (d : D) := p (syntaxOf (Interpret.term (arg d))) (p z z)
def lhs (d : D) := p z (probe d)
def rhs (d : D) := p z (p (p z z) (probe d))

theorem probeCode (d : D) :
    enc (liftD Empty.elim) (call (Interpret.term (arg d))) = probe d := by
  unfold call probe
  rw [enc, Moves.encRen Empty.elim (liftD Empty.elim) some (fun x => nomatch x)]
  rfl

def check (d : D) := EnumData.eqD (Scripts.run (l (r d)) (lhs d))
    (Scripts.run (r (r d)) (rhs d))

theorem checkBuild : Build check := by
  have a : Build probe := .pair (Interpret.codeBuild.after (.left .input)) (.fixed _)
  exact EnumData.eqBuild.two
    (Scripts.runBuild.two (.left (.right .input)) (.pair (.fixed z) a))
    (Scripts.runBuild.two (.right (.right .input)) (.pair (.fixed z) (.pair (.fixed _) a)))

theorem checks (d : D) : check d = z ↔
    Scripts.run (l (r d)) (syntaxOf (lam (call (Interpret.term (arg d))))) =
    Scripts.run (r (r d)) (syntaxOf (lam (fresh ·ₗ call (Interpret.term (arg d))))) := by
  rw [check,EnumData.eq_ok]
  simp only [syntaxOf, enc, probeCode]
  rfl

theorem sound {d : D} (h : check d = z) : Fpc (Interpret.term (arg d)) := by
  have eq := (checks d).mp h
  obtain ⟨_,u,x⟩ := Scripts.runSound (l (r d)) (lam (call (Interpret.term (arg d))))
  obtain ⟨_,v,y⟩ := Scripts.runSound (r (r d)) (lam (fresh ·ₗ call (Interpret.term (arg d))))
  rw [x,y] at eq
  cases syntaxInj eq
  exact (fpcIff _).mpr (u.sound.trans v.sound.symm)

theorem complete {Y : Closed} (h : Fpc Y) :
    ∃ d, check d = z ∧ Beta (Interpret.term (arg d)) Y := by
  obtain ⟨a,ha⟩ := Interpret.covers Y
  obtain ⟨_,x,y⟩ := churchRosser.mp ((fpcIff _).mp (transfer ha.symm h))
  obtain ⟨s,hs⟩ := Scripts.runComplete x
  obtain ⟨t,ht⟩ := Scripts.runComplete y
  exact ⟨p a (p s t), (checks _).mpr (hs.trans ht.symm), ha⟩

/-- The actual closed program. A malformed or unhelpful certificate
    falls back to Turing's fixed point combinator. -/
def chooseBody (P : Closed) : E :=
  test (c P ⬝ v 0) ⬝ (c Interpret.read ⬝ first (v 0)) ⬝ c Stages.Y

def choice (P : Closed) := fn (chooseBody P)

theorem success {P : Closed} (hp : Realizes P check) {d : D} (h : check d = z) :
    Beta (choice P ·ₗ lit d) (Interpret.term (arg d)) := by
  let w := consEnv (lit d) base
  have e : Beta (value w (v 0)) (lit d) := .refl
  have u := compute hp e
  rw [h] at u
  apply (use1 (chooseBody P) _).trans
  apply (chooseZ u _ _).trans
  exact (Beta.app .refl (firstValue e)).trans (Interpret.readSound _)

theorem total {P : Closed} (hp : Realizes P check) (d : D) :
    Fpc (choice P ·ₗ lit d) := by
  cases h : check d with
  | z => exact transfer (success hp h).symm (sound h)
  | p _ _ =>
    let w := consEnv (lit d) base
    have e : Beta (value w (v 0)) (lit d) := .refl
    have u := compute hp e
    rw [h] at u
    have j : Beta (choice P ·ₗ lit d) Stages.Y := by
      apply (use1 (chooseBody P) _).trans
      exact chooseP u _ _
    exact transfer j.symm turing

theorem rejected (l r : D) : check (p Interpret.ci (p l r)) ≠ z :=
  fun h => notIdent (transfer Interpret.getI (sound h))

/-- The only inputs used by the list are successive words. The chooser
    also returns a fixed point combinator on every other tree. -/
structure Menu where
  pick : Closed
  step : Closed
  advance : Realizes step EnumData.nextWord
  all : ∀ d, Fpc (pick ·ₗ lit d)
  covers : ∀ Y, Fpc Y → ∃ k, Beta (pick ·ₗ lit (EnumData.word k)) Y

theorem enumerate : Nonempty Menu := by
  obtain ⟨P,hp⟩ := buildSound checkBuild
  obtain ⟨S,hs⟩ := buildSound EnumData.nextBuild
  obtain ⟨D,hd⟩ := buildSound EnumData.decodeBuild
  let b := c (choice P) ⬝ (c D ⬝ v 0)
  have read (d) : Beta (fn b ·ₗ lit d) (choice P ·ₗ lit (EnumData.decode d)) :=
    (use1 b _).trans (.app .refl (hd d))
  refine ⟨⟨fn b,S,hs,fun d => transfer (read d).symm (total hp _),?_⟩⟩
  intro Y hy
  obtain ⟨d,h,u⟩ := complete hy
  obtain ⟨k,e⟩ := EnumData.covers d
  have v := read (EnumData.word k)
  rw [e] at v
  exact ⟨k, v.trans ((success hp h).trans u)⟩

end FrontierResearch.Choices
