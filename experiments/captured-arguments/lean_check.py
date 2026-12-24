"""Print the focused, conditional proof for lake env lean --stdin."""
print(r"""import FrontierResearch
open FrontierResearch FrontierResearch.T
namespace Capture
set_option autoImplicit false
variable {A : Type}

-- The stack here contains just the frames above the unchanged suffix.
inductive Run : T A → List (T A) → T A → List (T A) → Prop where
  | done {m s} : Run m s m s
  | push {m n s t p} : Run m (n :: s) p t → Run (app m n) s p t
  | pop {m n s t p} : Run (sub (plug n) m) s p t → Run (lam m) (n :: s) p t

def assemble (m : T A) (s : List (T A)) := s.foldl app m

theorem onStack {p q : T A} (s : List (T A)) (h : Red p q) :
    Red (assemble p s) (assemble q s) := by
  induction s generalizing p q with
  | nil => exact h
  | cons _ _ ih => exact ih (h.app .refl)

theorem sound {m n : T A} {s t : List (T A)} (h : Run m s n t) :
    Red (assemble m s) (assemble n t) := by
  induction h with
  | done => exact .refl
  | push _ ih => exact ih
  | @pop m n s _ _ _ ih =>
    have step : Red (app (lam m) n) (sub (plug n) m) :=
      .step (.root (.refl _) (.refl _)) .refl
    exact (onStack s step).trans ih

def word (x : A) (z : T A) : Nat → T A
  | 0 => z
  | k+1 => app (var x) (word x z k)

-- The captured arguments are indexed backwards, starting at the last one.
structure Chain (P : Nat → T A) (x : A) (z : T A) (n : Nat) : Prop where
  last : Red (P 0) z
  next : ∀ i, i < n → Run (P (i+1)) [] (var x) [P i]

variable {P : Nat → T A} {x : A} {z : T A} {n i j : Nat}

theorem readWord (h : Chain P x z n) (le : i ≤ n) : Red (P i) (word x z i) := by
  induction i with
  | zero => exact h.last
  | succ k ih =>
    have r : Red (P (k+1)) (app (var x) (P k)) := sound (h.next k le)
    exact r.trans (Red.app .refl (ih (Nat.le_of_succ_le le)))

theorem rigid (x : A) {z : T A} (hz : Rigid z) (k : Nat) : Rigid (word x z k) := by
  induction k with
  | zero => exact hz
  | succ k ih =>
    intro _ a
    cases a with
    | app l r => cases l; exact congrArg (app (var x)) (ih r)

theorem separate (h : Chain P x z n) (hz : Rigid z) (nz : ∀ t, z ≠ app (var x) t) (hi : i ≤ n) (hj : j ≤ n)
    (eq : Beta (P i) (P j)) : i = j := by
  have e := rigidBeta (rigid x hz i) (rigid x hz j)
    (((readWord h hi).sound.symm.trans eq).trans (readWord h hj).sound)
  clear hi hj eq
  induction i generalizing j with
  | zero => cases j with
    | zero => rfl
    | succ j => exact False.elim (nz _ e)
  | succ i ih =>
    cases j with
    | zero => exact False.elim (nz _ e.symm)
    | succ j => exact congrArg Nat.succ (ih (app.inj e).2)

theorem restore {B : Type} (h : Chain P x z n) (hi : i ≤ n)
    (s : A → T B) (sx : Beta (s x) (lam (var none))) : Beta (sub s (P i)) (sub s z) := by
  have r : Red (sub s (P i)) (sub s (word x z i)) :=
    Red.map (f := sub s) (fun a => a.subst (fun _ => Par.refl _)) (readWord h hi)
  refine r.sound.trans ?_
  clear hi r
  induction i with
  | zero => exact .refl
  | succ k ih =>
    exact (Beta.app sx ih).trans (Beta.root (m := var none))

theorem twoNames {z₀ : A} (h : Chain P x (var z₀) n) (hi : i ≤ n) (hj : j ≤ n)
    (eq : Beta (P i) (P j)) : i = j :=
  separate h (by intro _ a; cases a; rfl) (by intro _ a; cases a) hi hj eq

theorem oneName (h : Chain P x (lam (var none)) n) (hi : i ≤ n) (hj : j ≤ n)
    (eq : Beta (P i) (P j)) : i = j :=
  separate h (rigidLam (by intro _ a; cases a; rfl)) (by intro _ a; cases a) hi hj eq

-- Every reduct of this unsolvable, or of a word on it ending in I, is itself.
def half : Closed := lam (app (var none) (var none))
def loop : Closed := app half half

theorem loopRigid : Rigid loop := by
  have hh : Rigid half := rigidLam (rigidSpine none 1)
  intro _ p
  cases p with
  | app a b => rw [hh a, hh b]; rfl
  | root a b => rw [rigidSpine none 1 a, hh b]; rfl

def hidden : Nat → Closed
  | 0 => ident
  | k+1 => app loop (hidden k)

theorem hiddenRigid (k : Nat) : Rigid (hidden k) := by
  induction k with
  | zero => exact rigidLam (rigidSpine none 0)
  | succ k ih =>
    intro _ a
    cases a with
    | app l r => rw [loopRigid l, ih r]; rfl

theorem hiddenInj (i j : Nat) (h : hidden i = hidden j) : i = j := by
  induction i generalizing j with
  | zero => cases j with
    | zero => rfl
    | succ j => cases h
  | succ k ih =>
    cases j with
    | zero => cases h
    | succ j => exact congrArg Nat.succ (ih j (app.inj h).2)

theorem fillHidden (h : Chain P x (lam (var none)) n) (hi : i ≤ n)
    (s : A → Closed) (sx : s x = loop) : Red (sub s (P i)) (hidden i) := by
  have e : sub s (word x (lam (var none)) i) = hidden i := by
    clear hi
    induction i with
    | zero => rfl
    | succ k ih => rw [word, sub, sub, sx, ih]; rfl
  rw [← e]
  exact Red.map (f := sub s) (fun a => a.subst (fun _ => Par.refl _)) (readWord h hi)

theorem closedSeparation (h : Chain P x (lam (var none)) n)
    (s : A → Closed) (sx : s x = loop) (hi : i ≤ n) (hj : j ≤ n)
    (eq : Beta (sub s (P i)) (sub s (P j))) : i = j :=
  hiddenInj i j (rigidBeta (hiddenRigid i) (hiddenRigid j)
    (((fillHidden h hi s sx).sound.symm.trans eq).trans (fillHidden h hj s sx).sound))

theorem noBinder (h : Chain P x (lam (var none)) n)
    (s : A → Closed) (sx : s x = loop) (hi : i+1 ≤ n) (b : T (Option Empty)) :
    ¬ Red (sub s (P (i+1))) (lam b) := by
  intro red
  obtain ⟨_, l, r⟩ := Red.confluent (fillHidden h hi s sx) red
  have e := Rigid.eq (hiddenRigid _) l
  rw [e] at r
  have keep {m v : Closed} (a : Red m v) (hb : ∃ t, m = lam t) :
      ∃ t, v = lam t := by
    induction a with
    | refl => exact hb
    | step q _ ih =>
      apply ih
      obtain ⟨t,rfl⟩ := hb
      cases q with | lam _ => exact ⟨_,rfl⟩
  obtain ⟨t,ht⟩ := keep r ⟨_,rfl⟩
  cases ht

#print axioms closedSeparation
#print axioms noBinder
#print axioms sound
#print axioms twoNames
#print axioms oneName
#print axioms separate
#print axioms restore
end Capture""")
