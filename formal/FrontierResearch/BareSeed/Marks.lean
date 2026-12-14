import FrontierResearch

/-! A counter on each abstraction. A substitution increments the root
counter of an inserted abstraction once. The other nodes need no counter. -/
namespace FrontierResearch.BareSeed.Marks
set_option autoImplicit false
variable {A B : Type}

inductive M : Type → Type 1 where
  | var {A : Type} : A → M A
  | app {A : Type} : M A → M A → M A
  | lam {A : Type} : Nat → M (Option A) → M A

open M

def plain {A : Type} : M A → T A
  | var x => .var x
  | app t u => .app (plain t) (plain u)
  | lam _ t => .lam (plain t)

def top : M A → Nat
  | lam k _ => k
  | _ => 0

def peak {A : Type} : M A → Nat
  | var _ => 0
  | app t u => max (peak t) (peak u)
  | lam k t => max k (peak t)

def bump : M A → M A
  | lam k t => lam (k+1) t
  | t => t

def rename {A B : Type} (r : A → B) : M A → M B
  | var x => var (r x)
  | app t u => app (rename r t) (rename r u)
  | lam k t => lam k (rename (Option.map r) t)

def lift (s : A → M B) : Option A → M (Option B)
  | none => var none
  | some x => rename some (s x)

def fill {A B : Type} (s : A → M B) : M A → M B
  | var x => s x
  | app t u => app (fill s t) (fill s u)
  | lam k t => lam k (fill (lift s) t)

def slot (q : M A) : Option A → M A
  | none => bump q
  | some x => var x

theorem eraseBump (q : M A) : plain (bump q) = plain q := by cases q <;> rfl

theorem eraseRen (r : A → B) (t : M A) : plain (rename r t) = ren r (plain t) := by
  induction t generalizing B with
  | var => rfl
  | app _ _ ih jh => simp only [rename, plain, ren, ih, jh]
  | lam _ _ ih => simp only [rename, plain, ren, ih]

theorem eraseLift (s : A → M B) :
    (fun x => plain (lift s x)) = up (fun y => plain (s y)) := by
  funext x
  cases x with
  | none => rfl
  | some a => exact eraseRen some (s a)

theorem eraseFill (s : A → M B) (t : M A) :
    plain (fill s t) = sub (fun x => plain (s x)) (plain t) := by
  induction t generalizing B with
  | var => rfl
  | app _ _ ih jh => simp only [fill, plain, sub, ih, jh]
  | lam _ _ ih => simp only [fill, plain, sub, ih, eraseLift]

theorem eraseSlot (q : M A) (t : M (Option A)) :
    plain (fill (slot q) t) = sub (plug (plain q)) (plain t) := by
  have s : (fun x => plain (slot q x)) = plug (plain q) := by
    funext x
    cases x with
    | none => exact eraseBump _
    | some => rfl
  rw [eraseFill, s]

theorem rootBound (q : M A) : top q ≤ peak q := by
  cases q <;> simp [top, peak] <;> omega

theorem bumpBound (q : M A) : peak (bump q) ≤ max (peak q) (top q+1) := by
  cases q <;> simp only [peak, bump, top] <;> omega

theorem peakRen (r : A → B) (t : M A) : peak (rename r t) = peak t := by
  induction t generalizing B with
  | var => rfl
  | app _ _ ih jh => simp only [rename, peak, ih, jh]
  | lam _ _ ih => simp only [rename, peak, ih]

theorem peakFill (s : A → M B) (t : M A) (k : Nat) (p : peak t ≤ k)
    (h : ∀ x, peak (s x) ≤ k) : peak (fill s t) ≤ k := by
  induction t generalizing B with
  | var x => exact h x
  | app a b ih jh =>
    rw [peak, Nat.max_le] at p
    exact Nat.max_le.mpr ⟨ih s p.1 h, jh s p.2 h⟩
  | lam i t ih =>
    rw [peak, Nat.max_le] at p
    refine Nat.max_le.mpr ⟨p.1, ih _ p.2 ?_⟩
    intro x
    cases x with
    | none => exact Nat.zero_le _
    | some a => rw [lift, peakRen]; exact h a

theorem peakSlot (q : M A) (t : M (Option A)) (k : Nat) (p : peak t ≤ k)
    (h : peak q ≤ k) : peak (fill (slot q) t) ≤ max k (top q+1) := by
  apply peakFill _ _ _ (Nat.le_trans p (Nat.le_max_left ..))
  intro x
  cases x with
  | none => exact Nat.le_trans (bumpBound q) (Nat.max_le.mpr
      ⟨Nat.le_trans h (Nat.le_max_left ..), Nat.le_max_right ..⟩)
  | some => exact Nat.zero_le _

end FrontierResearch.BareSeed.Marks
