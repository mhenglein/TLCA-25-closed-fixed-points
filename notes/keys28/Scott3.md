# Scott clock with the zero case · Lean input

28 December 2026 · [Reproduction](probes-replay.md)

[Independent checks and subsequent repairs](../../reviews/keys28/probes.md). This control is separate from the final proof.

SHA-256 `288ac79f1e1636ae267c3d29960dc7e2dd68dc6e5a895865b44cf5c7c83e55e9`

```lean
import FrontierResearch.Probes
import FrontierResearch.Injective

namespace FrontierResearch.ClockKeys3
open T Factor Injective
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

def w (τ : Closed) : Closed :=
  lam (var none ·ₗ ren some omegaTerm ·ₗ ren some τ)
def rho : Closed := const I
def lift1 (x : Closed) : T (Option Empty) := ren some x
def lift2 (x : Closed) : T (Option (Option Empty)) := ren some (ren some x)
def lift3 (x : Closed) : T (Option (Option (Option Empty))) :=
  ren some (ren some (ren some x))

/- S_N(w) = λh.h Ω (N (w ρ)); ρ = λa b.b recovers the hidden τ. -/
def S (N : Closed) : Closed :=
  lam (lam (var none ·ₗ lift2 omegaTerm ·ₗ
    (lift2 N ·ₗ (var (some (none : Option Empty)) ·ₗ lift2 rho))))

theorem projectRho (τ : Closed) : Beta (w τ ·ₗ rho) τ := by
  unfold w rho
  apply Beta.trans Beta.root
  simp only [sub, plug, cancel]
  exact (Beta.app (constApply I omegaTerm) .refl).trans Beta.root

theorem S_step (N τ τ' : Closed) (h : Beta (N ·ₗ τ) τ') :
    Beta (S N ·ₗ w τ) (w τ') := by
  have eClosed (z : Closed) :
      sub (up (plug (w τ)))
          (ren (fun x : Empty => some (some x)) z) = ren some z := by
    rw [subRen]
    have ef : (fun x : Empty => up (plug (w τ)) (some (some x))) =
        (fun x : Empty => var (some x)) := by
      funext x
      cases x
    rw [ef, ← BohmSeed.renAsSub]
  have p : Beta (N ·ₗ (w τ ·ₗ rho)) τ' :=
    (Beta.app .refl (projectRho τ)).trans h
  have q : Beta (ren some (N ·ₗ (w τ ·ₗ rho))) (ren some τ') :=
    weaken p some
  have q' : Beta (ren some N ·ₗ (ren some (w τ) ·ₗ ren some rho))
      (ren some τ') := by
    simpa only [ren] using q
  apply Beta.trans Beta.root
  simp only [sub, lift2, up, plug, renRen]
  rw [eClosed omegaTerm, eClosed N, eClosed rho]
  exact .lam (Beta.app (Beta.app .refl .refl) q')

/- Scott numerals: zero = λz s.z, succ n = λz s.s n. -/
def zero : Closed := K
def succF : Closed :=
  lam (lam (lam
    (var none ·ₗ var (some (some (none : Option Empty)) : Option (Option (Option Empty))))))

def scNat : Nat → Closed
  | 0 => zero
  | n+1 => succF ·ₗ scNat n

/- The same Scott numerals written in beta-normal form (the recursive
   application above is retained for checking the selector equations). -/
def scNorm : Nat → Closed
  | 0 => zero
  | n+1 => lam (lam (var none ·ₗ lift2 (scNorm n)))

def pair {A : Type} (a b : T A) : T A := box a b
def fstBody : T (Option Empty) := var none ·ₗ lift1 K
def fstF : Closed := lam fstBody
def sndBody : T (Option Empty) := var none ·ₗ lift1 (const I)
def sndF : Closed := lam sndBody

def stepInnerBody : T (Option (Option (Option Empty))) :=
  pair (var none)
    (lift3 succF ·ₗ var (some (none : Option (Option Empty))))
def stepBody : T (Option (Option Empty)) :=
  (var (some (none : Option Empty)) ·ₗ
    pair (var none) (lift2 zero)) ·ₗ lam stepInnerBody
def stepLR : Closed := lam (lam stepBody)

def nextBody : T (Option Empty) :=
  pair
    (lift1 fstF ·ₗ var none)
    ((lift1 stepLR ·ₗ
      (lift1 fstF ·ₗ (lift1 sndF ·ₗ var none))) ·ₗ
      (lift1 sndF ·ₗ (lift1 sndF ·ₗ var none)))
def next : Closed := lam nextBody

def tau (p l r : Nat) : Closed := pair (scNat p) (pair (scNat l) (scNat r))

theorem fstBoxF (a b : Closed) : Beta (fstF ·ₗ pair a b) a := by
  unfold fstF fstBody pair
  apply Beta.trans Beta.root
  simp only [sub, plug, cancel, lift1]
  exact (fstBox _ _)

theorem sndBoxF (a b : Closed) : Beta (sndF ·ₗ pair a b) b := by
  unfold sndF sndBody pair
  apply Beta.trans Beta.root
  simp only [sub, plug, cancel, lift1]
  exact (sndBox _ _)

theorem succCase (n a b : Closed) :
    Beta ((succF ·ₗ n) ·ₗ a ·ₗ b) (b ·ₗ n) := by
  unfold succF
  apply Beta.trans (Beta.app (Beta.app Beta.root .refl) .refl)
  apply Beta.trans (Beta.app Beta.root .refl)
  apply Beta.trans Beta.root
  simp only [sub, up, plug]
  have hs : sub (up (plug a)) (ren some (ren some n)) =
      ren some (sub (plug a) (ren some n)) :=
    BohmSeed.shift _ _
  rw [hs, subRen]
  simp only [plug, subId, cancel]
  exact .refl

theorem zeroCase (a b : Closed) : Beta (zero ·ₗ a ·ₗ b) a := by
  unfold zero K
  apply Beta.trans (Beta.app Beta.root .refl)
  apply Beta.trans Beta.root
  simp only [sub, up, plug, cancel]
  exact .refl

theorem stepZero (r : Closed) :
    Beta (stepLR ·ₗ zero ·ₗ r) (pair r zero) := by
  unfold stepLR stepBody
  apply Beta.trans (Beta.app Beta.root .refl)
  apply Beta.trans Beta.root
  exact zeroCase _ _

/- Strict phase examples. The general theorem above is used with a literal
   constant transition; the actual Scott `next` is handled by the same
   theorem once its two Scott cases are supplied. -/
theorem S_const_step (τ τ' : Closed) :
    Beta (S (const τ') ·ₗ w τ) (w τ') :=
  S_step _ _ _ (constApply τ' τ)

def tau20 : Closed := tau 2 1 0
def tau21 : Closed := tau 2 0 1
def tau10 : Closed := tau 1 0 0
def tauNorm (p l r : Nat) : Closed := pair (scNorm p) (pair (scNorm l) (scNorm r))
def tauNorm20 : Closed := tauNorm 2 1 0
def tauNorm21 : Closed := tauNorm 2 0 1

theorem strictPhaseExample :
    Beta (S (const tau21) ·ₗ w tau20) (w tau21) :=
  S_const_step _ _

theorem strictNormalPhaseExample :
    Beta (S (const tauNorm21) ·ₗ w tauNorm20) (w tauNorm21) :=
  S_const_step _ _

theorem strictScottZeroExample :
    Beta (stepLR ·ₗ zero ·ₗ scNat 3) (pair (scNat 3) zero) :=
  stepZero _

theorem strictScottZeroNormalExample :
    Beta (stepLR ·ₗ zero ·ₗ scNorm 3) (pair (scNorm 3) zero) :=
  stepZero _

theorem S_next_step (τ τ' : Closed) (h : Beta (next ·ₗ τ) τ') :
    Beta (S next ·ₗ w τ) (w τ') :=
  S_step _ _ _ h

end FrontierResearch.ClockKeys3
```
