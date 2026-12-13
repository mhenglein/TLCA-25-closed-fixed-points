import FrontierResearch.WeakHead

/-! A comparison counts parallel rounds on the first path only.
    Idle rounds are permitted. Factorization preserves the exact endpoint. -/
namespace FrontierResearch.Directed.Budget
open T WeakHead
variable {A B : Type} {m n p q : T A} {i j : Nat}

inductive Steps (R : T A → T A → Prop) : Nat → T A → T A → Prop where
  | done {m : T A} : Steps R 0 m m
  | more {i : Nat} {m n p : T A} : R m n → Steps R i n p → Steps R (i+1) m p

abbrev Rounds (i : Nat) (m n : T A) := Steps Par i m n
abbrev Inner (i : Nat) (m n : T A) := Steps Inside i m n

theorem erase (h : Rounds i m n) : Red m n := by
  induction h with
  | done => exact .refl
  | more a _ ih => exact .step a ih

theorem count (h : Red m n) : ∃ i, Rounds i m n := by
  induction h with
  | refl => exact ⟨0,.done⟩
  | step a _ ih =>
    obtain ⟨_,d⟩ := ih
    exact ⟨_,.more a d⟩

theorem append (h : Rounds i m n) (k : Rounds j n p) : Rounds (i+j) m p := by
  induction h with
  | done => simpa using k
  | more a _ ih => rw [Nat.succ_add]; exact .more a (ih k)

theorem pad (h : Rounds i m n) (l : i ≤ j) : Rounds j m n := by
  induction l with
  | refl => exact h
  | step _ ih => exact .more (.refl _) ih

theorem map (f : T A → T B) (g : ∀ {x y}, Par x y → Par (f x) (f y))
    (h : Rounds i m n) : Rounds i (f m) (f n) := by
  induction h with
  | done => exact .done
  | more a _ ih => exact .more (g a) ih

/-- Strip one column at a time. The far horizontal side still has length i. -/
theorem rectangle (h : Rounds i m n) (k : Red m p) :
    ∃ t, Rounds i p t ∧ Red n t := by
  induction h generalizing p with
  | done => exact ⟨_,.done,k⟩
  | more a _ ih =>
    obtain ⟨_,u,v⟩ := k.strip a
    obtain ⟨_,b,c⟩ := ih v
    exact ⟨_,.more u b,c⟩

def Compare (i : Nat) (m n : T A) := ∃ t, Rounds i m t ∧ Red n t

theorem Compare.left (h : Compare i m n) (d : Red m p) : Compare i p n := by
  obtain ⟨_,r,s⟩ := h
  obtain ⟨_,u,v⟩ := rectangle r d
  exact ⟨_,u,s.trans v⟩

theorem Compare.right (h : Compare i m n) (d : Compare j n p) :
    Compare (i+j) m p := by
  obtain ⟨_,r,s⟩ := h
  obtain ⟨_,u,v⟩ := d
  obtain ⟨_,a,b⟩ := rectangle u s
  exact ⟨_,append r a,v.trans b⟩

theorem Compare.sound (h : Compare i m n) : Beta m n := by
  obtain ⟨_,a,b⟩ := h
  exact (erase a).sound.trans b.sound.symm

theorem compareIff : Beta m n ↔ ∃ i, Compare i m n := by
  constructor
  · intro b
    obtain ⟨_,p,q⟩ := churchRosser.mp b
    obtain ⟨i,t⟩ := count p
    exact ⟨i,_,t,q⟩
  · rintro ⟨_,h⟩
    exact h.sound

theorem factor (h : Rounds i m n) : ∃ t, Path m t ∧ Inner i t n := by
  induction h with
  | done => exact ⟨_,.refl,.done⟩
  | more a _ ih =>
    obtain ⟨_,p,q⟩ := split a
    obtain ⟨_,r,s⟩ := ih
    obtain ⟨_,t,u⟩ := q.postpone r
    exact ⟨_,p.trans t,.more u s⟩

theorem innerApp (h : Inner i (app m n) p) :
    ∃ u v, p = app u v ∧ Inner i m u ∧ Rounds i n v := by
  generalize eq : app m n = x at h
  induction h generalizing m n with
  | done => cases eq; exact ⟨_,_,rfl,.done,.done⟩
  | more a _ ih =>
    cases eq
    cases a with
    | app l r =>
      obtain ⟨_,_,e,p,q⟩ := ih rfl
      exact ⟨_,_,e,.more l p,.more r q⟩

theorem innerLam {a : T (Option A)} (h : Inner i (lam a) p) :
    ∃ b, p = lam b ∧ Rounds i a b := by
  generalize eq : lam a = x at h
  induction h generalizing a with
  | done => cases eq; exact ⟨_,rfl,.done⟩
  | more t _ ih =>
    cases eq
    cases t with
    | lam l =>
      obtain ⟨_,e,v⟩ := ih rfl
      exact ⟨_,e,.more l v⟩

theorem binder {a : T (Option A)} (h : Rounds i (lam a) p) :
    ∃ b, p = lam b ∧ Rounds i a b := by
  obtain ⟨_,l,r⟩ := factor h
  cases l with
  | refl => exact innerLam r
  | step e => cases e

theorem inertApp (h : Rounds i (app m n) p)
    (inert : ∀ {b}, Red m (lam b) → False) :
    ∃ u v, p = app u v ∧ Rounds i m u ∧ Rounds i n v := by
  generalize eq : app m n = x at h
  induction h generalizing m n with
  | done => cases eq; exact ⟨_,_,rfl,.done,.done⟩
  | more a _ ih =>
    cases eq
    cases a with
    | root => exact (inert .refl).elim
    | app l r =>
      obtain ⟨_,_,e,t,u⟩ := ih (fun d => inert (.step l d)) rfl
      exact ⟨_,_,e,.more l t,.more r u⟩

end FrontierResearch.Directed.Budget
