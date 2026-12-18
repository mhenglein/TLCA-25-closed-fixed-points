"""Test two parallel rounds for the entire family of cleared updates."""
print(r"""import FrontierResearch
open FrontierResearch FrontierResearch.T
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
namespace Threaded

variable {A B : Type} {x y g h u v : T A} {b n : Nat}

def I : T A := lam (var none)

def times (f : T A → T A) : Nat → T A → T A
  | 0, x => x
  | n+1, x => f (times f n x)
def it (r : T A) := times (T.app r)
def wrap (g r : T A) (b : Nat) :=
  lam (ren some g ·ₗ it (ren some r) b (var none))

-- The actual w values after removing the two K steps at every update.
def W (b : Nat) : Nat → {A : Type} → T A
  | 0, _ => lam (wrap (var none) I 0)
  | n+1, _ => lam (wrap (it (W b n) b (var none)) (W b n ·ₗ I) b)

-- First parallel development of the body with arbitrary f.
def V (b : Nat) : Nat → T A → T A
  | 0, f => wrap f I 0
  | n+1, f => wrap (times (V b n) b f) (V b n I) b

theorem subIt (s : A → T B) :
    sub s (it g b x) = it (sub s g) b (sub s x) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg (T.app (sub s g)) ih

theorem subWrap (s : A → T B) :
    sub s (wrap g h b) = wrap (sub s g) (sub s h) b := by
  simp only [wrap, sub, subIt, up, subRen, renSub]

theorem subV (s : A → T B) :
    sub s (V b n g) = V b n (sub s g) := by
  induction n generalizing g with
  | zero => rw [V, subWrap, V]; rfl
  | succ n ih =>
    have move (k : Nat) : sub s (times (V b n) k g) =
        times (V b n) k (sub s g) := by
      induction k with
      | zero => rfl
      | succ k h => rw [times, ih, h, times]
    rw [V, subWrap, move, ih, V]
    rfl

theorem itPar (a : Par g h) (b : Nat) (k : Par u v) :
    Par (it g b u) (it h b v) := by
  induction b with
  | zero => exact k
  | succ _ ih => exact .app a ih

theorem wrapPar (a : Par g h) (b : Nat) (k : Par u v) :
    Par (wrap g u b) (wrap h v b) :=
  .lam (.app (a.rename some) (itPar (k.rename some) b (.refl _)))

theorem first (b n : Nat) :
    Par (W b n : T A) (lam (V b n (var none))) := by
  induction n generalizing A with
  | zero => exact .refl _
  | succ n ih =>
    have use {x y : T (Option A)} (p : Par x y) :
        Par (W b n ·ₗ x) (V b n y) := by
      have h : Par (W b n ·ₗ x) (sub (plug y) (V b n (var none))) := by
        have f := ih (A := Option A)
        cases n <;> cases f with
        | lam r => exact .root r p
      rw [subV] at h
      exact h
    have many (j : Nat) :
        Par (it (W b n) j (var (none : Option A))) (times (V b n) j (var none)) := by
      induction j with
      | zero => exact .refl _
      | succ j t => exact use t
    exact .lam (wrapPar (many b) b (use (.refl _)))

-- Kinds of residuals after the first development. none means identity,
-- some f means one application to the argument. No eta rule is used.
def body : Option (T A) → T (Option A)
  | none => var none
  | some f => ren some f ·ₗ var none

def Fast (x : T A) (o : Option (T A)) :=
  o = some x ∨ ∃ m, x = lam m ∧ Par m (body o)

theorem fastI : Fast (I : T A) none := .inr ⟨_, rfl, .refl _⟩

theorem operate {u v : T (Option A)} {o : Option (T A)} (f : Fast x o) (p : Par u v) :
    Par (ren some x ·ₗ u) (sub (plug v) (body (o.map (ren some)))) := by
  rcases f with rfl | ⟨m, rfl, e⟩
  · simp only [Option.map, body, sub, cancel, plug]
    exact .app (.refl _) p
  · have t := e.rename (Option.map (some (α := A)))
    have w : ren (Option.map some) (body o) = body (o.map (ren some)) := by
      cases o <;> simp only [Option.map, body, ren, renRen] <;> rfl
    rw [w] at t
    exact .root t p

theorem fastBody {o : Option (T A)} (a : Fast g o) (h : Fast u none) (k : Nat) :
    Par (ren some g ·ₗ it (ren some u) k (var none)) (body o) := by
  have r (j : Nat) : Par (it (ren some u) j (var none)) (var (none : Option A)) := by
    induction j with
    | zero => exact .refl _
    | succ _ ih => exact operate h ih
  have p := operate a (r k)
  cases o <;> simp only [Option.map,body,sub,plug,cancel] at p ⊢ <;> exact p

theorem second (b n : Nat) (o : Option (T A)) (a : Fast g o) :
    ∃ m, V b n g = lam m ∧ Par m (body o) := by
  induction n generalizing g o with
  | zero => exact ⟨_, rfl, fastBody a fastI 0⟩
  | succ n ih =>
    have many (j : Nat) : Fast (times (V b n) j g) o := by
      induction j with
      | zero => exact a
      | succ j h => exact .inr (ih _ h)
    exact ⟨_, rfl, fastBody (many b) (.inr (ih none fastI)) b⟩

theorem two (b n : Nat) :
    ∃ m, Par (W b n : T A) m ∧ Par m (W b 0) := by
  obtain ⟨m, e, s⟩ := second b n (some (var (none : Option A))) (.inl rfl)
  refine ⟨_,first b n,?_⟩
  rw [e]
  exact .lam (.lam s)

#print axioms subV
#print axioms first
#print axioms fastBody
#print axioms second
#print axioms two
end Threaded""")
