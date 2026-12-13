import FrontierResearch.Guard

/-! An occurrence test decides the count for a normal function of order ≤ 2.
    The solutions have no typing hypothesis. -/
namespace FrontierResearch.Order
open T Relevant Factor Guard
open Factor.Ty
variable {A B : Type} {m : T A} {p : A} {Γ : A → Ty} {t : Ty} {F : Closed}

def order : Ty → Nat
  | o => 0
  | arr s t => max (order s + 1) (order t)

/-- No abstractions occur anywhere in this tree. -/
def TreeOnly {A : Type} : T A → Prop
  | var _ => True
  | app l r => TreeOnly l ∧ TreeOnly r
  | lam _ => False

/-- All binders come before the application tree. -/
def Prefix {A : Type} : T A → Prop
  | lam b => Prefix b
  | m => TreeOnly m

theorem treeSafe (h : TreeOnly m) : Safe p m := by
  induction m with
  | var => trivial
  | app _ _ l r => exact ⟨l h.1,r h.2⟩
  | lam => contradiction

theorem prefixSafe (h : Prefix m) (w : Uses p m) : Safe p m := by
  induction m with
  | var => trivial
  | app => exact treeSafe h
  | lam _ ih => exact ⟨.inr w,ih h w⟩

theorem groundHead (d : Typed Γ m t) (z : order t = 0) : absHead m = false := by
  cases d with
  | var | app => rfl
  | @lam _ _ _ a b =>
    have h := Nat.le_max_left (order a + 1) (order b)
    rw [← order, z] at h
    exact (Nat.not_succ_le_zero _ h).elim

/-- At a variable head of order at most one each argument has ground type. -/
theorem shape (d : Typed Γ m t) (nf : normal m = true) (low : ∀ a, order (Γ a) ≤ 1) :
    (absHead m = false → TreeOnly m ∧ order t ≤ 1 ∧ Nonempty A) ∧
    (order t ≤ 2 → Prefix m) := by
  induction d with
  | var a => exact ⟨fun _ => ⟨True.intro,low a,⟨a⟩⟩,fun _ => True.intro⟩
  | @app _ _ l r s t _ right ih jh =>
    simp only [normal,Bool.and_eq_true,Bool.not_eq_true'] at nf
    obtain ⟨hl,u,v⟩ := (ih nf.1.2 low).1 nf.1.1
    rw [order] at u
    have h := Nat.le_trans (Nat.le_max_left _ _) u
    have z : order s = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ h)
    have hr := ((jh nf.2 low).1 (groundHead right z)).1
    exact ⟨fun _ => ⟨⟨hl,hr⟩,Nat.le_trans (Nat.le_max_right _ _) u,v⟩,fun _ => ⟨hl,hr⟩⟩
  | @lam A Γ b s t _ ih =>
    refine ⟨fun h => (by cases h),fun k => ?_⟩
    rw [order] at k
    have ext : ∀ a, order (extend Γ s a) ≤ 1 := by
      rintro (_ | a)
      · change order s ≤ 1
        exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_max_left _ _) k)
      · exact low a
    exact (ih nf ext).2 (Nat.le_trans (Nat.le_max_right _ _) k)

theorem outer (d : Typed Empty.elim F t) (nf : normal F = true) (u : order t ≤ 2) :
    ∃ b : Body, F = lam b ∧ Prefix b := by
  obtain ⟨a,h⟩ := shape d nf (fun y => nomatch y)
  cases F with
  | var y => nomatch y
  | lam b => exact ⟨b,rfl,h u⟩
  | app => exact (a rfl).2.2.elim (fun y => nomatch y)

/-- The computation used on the supplied normal form. -/
def occurs {A : Type} [DecidableEq A] (p : A) : T A → Bool
  | var y => decide (p = y)
  | app l r => occurs p l || occurs p r
  | lam b => occurs (some p) b

theorem occursIff : ∀ [DecidableEq A] (p : A), occurs p m = true ↔ Uses p m := by
  induction m with
  | var x => intro _ p; exact decide_eq_true_iff
  | app _ _ l r =>
    intro _ p
    rw [occurs,Bool.or_eq_true,l p,r p]; rfl
  | lam _ ih => intro _ p; exact ih (some p)

def test : Closed → Bool
  | lam b => occurs none b
  | _ => false

theorem subAgree {s t : A → T B} (h : ∀ a, Uses a m → s a = t a) :
    sub s m = sub t m := by
  induction m generalizing B with
  | var x => exact h x rfl
  | app _ _ l r =>
    rw [sub,sub,l (fun a w => h a (.inl w)),r (fun a w => h a (.inr w))]
  | lam _ ih =>
    apply congrArg lam
    apply ih
    rintro (_ | a) w
    · rfl
    · rw [up,up,h a w]

theorem unused {b : Body} (w : ¬ Uses none b) : Unique (lam b) := by
  refine ⟨_,pointFixed _,?_⟩
  intro y h
  have a : sub (plug y) b = sub (plug (point (lam b))) b := by
    apply subAgree
    rintro (_ | a) d
    · exact (w d).elim
    · nomatch a
  apply h.symm.trans
  apply Beta.root.trans
  rw [a]
  exact Beta.root.symm.trans (pointFixed _)

theorem classify (d : Typed Empty.elim F t) (nf : normal F = true) (u : order t ≤ 2) :
    if test F then Infinite F else Unique F := by
  obtain ⟨b,rfl,g⟩ := outer d nf u
  by_cases w : occurs none b = true
  · rw [if_pos (show test (lam b) = true from w)]
    have d := (occursIff _).mp w
    exact infinite (prefixSafe g d) d
  · rw [if_neg (show ¬ test (lam b) = true from w)]
    exact unused (mt (occursIff _).mpr w)

theorem lowOrder (d : Typed Empty.elim F t) (nf : normal F = true) (u : order t ≤ 2) :
    Unique F ∨ Infinite F := by
  have h := classify d nf u
  split at h
  · exact .inr h
  · exact .inl h

/-- An unused second binder is harmless. An eraser outside x can drop it. -/
theorem controls :
    test K = true ∧ Infinite K ∧ test (const ident) = false ∧ Unique (const ident) ∧
    ¬ Safe none (app (const (I : Body)) (var none)) ∧
    Unique (lam (app (const (I : Body)) (var none))) := by
  refine ⟨rfl,infinite ⟨.inr rfl,True.intro⟩ rfl,rfl,singleton _,?_,?_⟩
  · intro h
    rcases h.1.1 with e | e <;> cases e
  · have k (x : Closed) : Beta (app (lam (app (const (I : Body)) (var none))) x) ident :=
      Beta.root.trans (constApply ident x)
    exact ⟨ident,k ident,fun x h => h.symm.trans (k x)⟩

end FrontierResearch.Order
