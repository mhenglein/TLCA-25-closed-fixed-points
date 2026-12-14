import FrontierResearch.FiniteTemplates.Expose

/-! The guarded classifier and an infinite family of proposed fixed
    terms. The list program is still a parameter. -/
namespace FrontierResearch.FiniteTemplates.Term
open T WeakHead Bohm BohmSeed Recurrence Address Guard Stages Canonical
open Injective (it itSub itCongr Periodic)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α δ : Type} {m n l v r : T α} {i j k : Nat} {X Y Z C R : Closed}

variable {c : Stages.Data}

def shell (i : Nat) (e s d t x : T α) :=
  guard i ·ₗ lam (matrix e s d t x)

def operator (i : Nat) (e s d t : T α) :=
  lam (shell i (w e) (w s) (w d) (w t) (box (var none)))

def arm (i : Nat) (e s d t : T α) :=
  lam (lam (box (shell i (w (w e)) (w (w s)) (w (w d)) (w (w t)) (Head.core α))))

def seed (i : Nat) (e s d t : T α) (j : Nat) :=
  arm i e s d t ·ₗ arm i e s d t ·ₗ tag j

theorem subShell (σ : α → T δ) (i : Nat) (e s d t x : T α) :
    sub σ (shell i e s d t x) = shell i (sub σ e) (sub σ s) (sub σ d) (sub σ t) (sub σ x) := by
  simp only [shell,sub,guardSub,subMatrix]

theorem subOperator (σ : α → T δ) (i : Nat) (e s d t : T α) :
    sub σ (operator i e s d t) = operator i (sub σ e) (sub σ s) (sub σ d) (sub σ t) := by
  simp only [operator,sub,subShell,subBox,w,BohmSeed.shift,up]

theorem subSeed (σ : α → T δ) (i : Nat) (e s d t : T α) (j : Nat) :
    sub σ (seed i e s d t j) = seed i (sub σ e) (sub σ s) (sub σ d) (sub σ t) j := by
  simp only [seed,arm,sub,subBox,subShell,w,BohmSeed.shift,Head.core,Head.fork,up,tagSub]
  rfl

def out (c : Stages.Data) (i : Nat) (x : Closed) := guard i ·ₗ inner c x
def map (c : Stages.Data) (i : Nat) := operator i c.e c.s c.d c.t
def first (c : Stages.Data) (i : Nat) := out c i (box ident)
def state (c : Stages.Data) (i j : Nat) := seed i c.e c.s c.d c.t j
def extra (c : Stages.Data) (i j : Nat) := out c i (state c i j)
def env (c : Stages.Data) (i : Nat) := args (map c i) (first c i) (extra c i 0)
def use (c : Stages.Data) (i : Nat) (p : Guard.Body) := sub (env c i) p

theorem literal (c : Stages.Data) (i : Nat) (x : Closed) :
    shell i c.e c.s c.d c.t x = out c i x := by
  rw [out,inner,outBody]; rfl

theorem expose (c : Stages.Data) (i : Nat) (x : Closed) :
    WeakHead.Head (map c i ·ₗ x) (out c i (box x)) := by
  apply fire
  simp only [subShell,subBox,w,sub,cancel,plug]
  exact literal c i _

theorem eqUse (c : Stages.Data) (i : Nat) (p : Closed) :
    use c i (Guard.call p) = p ·ₗ map c i ·ₗ first c i ·ₗ extra c i 0 :=
  Guard.fill _ _ _ _

def mid (c : Stages.Data) (i : Nat) :=
  let u := arm i c.e c.s c.d c.t
  lam (box (shell i (w c.e) (w c.s) (w c.d) (w c.t) (w u ·ₗ w u ·ₗ var none)))

theorem enter (c : Stages.Data) (i j : Nat) :
    WeakHead.Head (state c i j) (mid c i ·ₗ tag j) := by
  apply WeakHead.Head.left
  apply fire
  simp only [mid,subBox,subShell,w,sub,Head.core,Head.fork,up,plug,BohmSeed.shift,cancel]

theorem exit (c : Stages.Data) (i j : Nat) :
    WeakHead.Head (mid c i ·ₗ tag j) (box (extra c i j)) := by
  apply fire
  simp only [subBox,subShell,w,sub,plug,cancel,literal,extra,state,seed]

theorem fixed (c : Stages.Data) (i j : Nat) : Fixed (map c i) (extra c i j) := by
  have t := (enter c i j).par.sound.trans (exit c i j).par.sound
  exact (expose c i _).par.sound.trans (.app .refl (Beta.root.symm.trans
    ((Beta.app .refl t.symm).trans .root)))

theorem split (h : Red (state c i j) R) :
    (∃ l, R = l ·ₗ witness j) ∨ Red (box (extra c i j)) R := by
  have t : Rigid (witness j) := rigidLam (rigidSpine _ _)
  rcases Shorten.expose (enter c i j) h with d|d
  · exact .inl (Shorten.lastArg _ t d)
  rcases Shorten.expose (exit c i j) d with a|a
  · exact .inl (Shorten.lastArg _ t a)
  exact .inr a

end FrontierResearch.FiniteTemplates.Term
