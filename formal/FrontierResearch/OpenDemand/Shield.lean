import FrontierResearch.Bohm
import FrontierResearch.DemandedSeeds.Collision

/-! A normal template for arbitrary open syntax. Under the identity filling,
all extra redexes are identity applications. -/
namespace FrontierResearch.OpenDemand.Shield
open T Factor BohmSeed Bohm
set_option autoImplicit false
variable {A B : Type} {i j k n b : Nat} {s t : Bool}

local infixl:70 " ·ₗ " => T.app
variable {D : Type}

def pad {A : Type} (t : T A) : T A → T A
  | var x => var x
  | m ·ₗ n => pad t m ·ₗ pad t n
  | lam m => t ·ₗ lam (pad (ren some t) m)

theorem head (x : A) (m : T A) : absHead (pad (var x) m) = false := by
  cases m <;> rfl

theorem clean (x : A) (m : T A) : normal (pad (var x) m) = true := by
  induction m with
  | var => rfl
  | app m n hm hn => simp [pad, normal, head, hm, hn]
  | lam m ih => simpa [pad, normal, ren, absHead] using ih (some x)

theorem recover (m : T A) : Beta (pad I m) m := by
  induction m with
  | var => exact .refl
  | app m n hm hn => exact .app hm hn
  | lam m ih => exact Beta.trans Beta.root (.lam ih)

theorem commute (s : A → T B) (r : D → A) (u : D → B)
    (h : ∀ x, s (r x) = var (u x)) (t : T A) (m : T D) :
    sub s (pad t (ren r m)) = pad (sub s t) (ren u m) := by
  induction m generalizing A B with
  | var x => exact h x
  | app m n l p => simp only [ren, pad, sub, l s r u h, p s r u h]
  | lam m ih =>
    simp only [ren, pad, sub]
    rw [ih (up s) (Option.map r) (Option.map u) (by
      intro x
      cases x with
      | none => rfl
      | some y => rw [Option.map, up, h]; rfl), shift]

def wrap (X : Closed) (t : T A) := t ·ₗ pad t (closedIn X)

theorem wrapSub (s : A → T B) (X : Closed) (t : T A) :
    sub s (wrap X t) = wrap X (sub s t) := by
  rw [wrap, sub, wrap, closedIn, closedIn]
  exact congrArg (app _) (commute s _ _ (fun x => nomatch x) t X)

theorem wrapClean (X : Closed) (x : A) : normal (wrap X (var x)) = true := by
  simp [wrap, normal, absHead, clean]

theorem wrapId (X : Closed) : Beta (wrap X I) X := by
  rw [wrap, closedSelf]
  exact Beta.trans Beta.root (recover X)

end FrontierResearch.OpenDemand.Shield
