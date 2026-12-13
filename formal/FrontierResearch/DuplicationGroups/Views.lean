import FrontierResearch.DuplicationGroups.Context

/-! A term hidden here stays without a weak head form after every substitution.
    The relations below are used to study edits, never as new β equations. -/
namespace FrontierResearch.DuplicationGroups.Views
open T BohmView BohmSeed
variable {A B : Type} {m n p q : T A}

/-- A hidden term cannot be used to make a new redex across its boundary. -/
def Dark (m : T A) :=
  ∀ {B : Type} (s : A → T B) {u}, Red (sub s m) u →
    (∀ b, u ≠ lam b) ∧ (∀ x, ¬ Head x u)

theorem current (h : Dark m) : (∀ b, m ≠ lam b) ∧ (∀ x, ¬ Head x m) :=
  h var (u := m) (by rw [subId]; exact .refl)

theorem darker (h : Dark m) (r : Red m n) : Dark n :=
  by
    intro B s t k
    exact h s ((Probes.subRed _ r).trans k)

theorem darkSub (h : Dark m) (s : A → T B) : Dark (sub s m) := by
  intro D t z r
  rw [subSub] at r
  exact h _ r

inductive Pair : {A : Type} → T A → T A → Prop where
  | hide {A : Type} {m n : T A} : Dark m → Dark n → Pair m n
  | var {A : Type} (x : A) : Pair (var x) (var x)
  | app {A : Type} {m n p q : T A} : Pair m p → Pair n q → Pair (app m n) (app p q)
  | lam {A : Type} {m n : T (Option A)} : Pair m n → Pair (lam m) (lam n)

theorem self (m : T A) : Pair m m := by
  induction m with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ b => exact .lam b

theorem flip (h : Pair m n) : Pair n m := by
  induction h with
  | hide a b => exact .hide b a
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ b => exact .lam b

theorem renamed (h : Pair m n) (r : A → B) : Pair (ren r m) (ren r n) := by
  induction h generalizing B with
  | hide a b => rw [renAsSub,renAsSub]; exact .hide (darkSub a _) (darkSub b _)
  | var => exact .var _
  | app _ _ l k => exact .app (l r) (k r)
  | lam _ b => exact .lam (b _)

theorem pairedSub (h : Pair m n) {s t : A → T B} (e : ∀ x, Pair (s x) (t x)) :
    Pair (sub s m) (sub t n) := by
  induction h generalizing B with
  | hide a b => exact .hide (darkSub a _) (darkSub b _)
  | var x => exact e x
  | app _ _ l r => exact .app (l e) (r e)
  | lam _ b =>
    apply Pair.lam
    apply b
    rintro (_|x)
    · exact .var _
    · exact renamed (e x) some

theorem simulate (r : Par m p) (h : Pair m n) : ∃ q, Par n q ∧ Pair p q := by
  induction r with
  | var =>
    cases h with
    | hide a => exact ((current a).2 _ .var).elim
    | var => exact ⟨_,.var _,.var _⟩
  | lam _ ih =>
    cases h with
    | hide a => exact ((current a).1 _ rfl).elim
    | lam b =>
      obtain ⟨_,d,e⟩ := ih b
      exact ⟨_,.lam d,.lam e⟩
  | app l r ih jh =>
    cases h with
    | hide a b => exact ⟨_,.refl _,.hide (darker a (.step (.app l r) .refl)) b⟩
    | app u v =>
      obtain ⟨_,d,e⟩ := ih u
      obtain ⟨_,f,g⟩ := jh v
      exact ⟨_,.app d f,.app e g⟩
  | root l r ih jh =>
    cases h with
    | hide a b => exact ⟨_,.refl _,.hide (darker a (.step (.root l r) .refl)) b⟩
    | app u v =>
      cases u with
      | hide a => exact ((current a).1 _ rfl).elim
      | lam b =>
        obtain ⟨_,d,e⟩ := ih b
        obtain ⟨_,f,g⟩ := jh v
        refine ⟨_,.root d f,pairedSub e ?_⟩
        rintro (_|x)
        · exact g
        · exact .var _

theorem sameShape {f : B → A} {v : View B} (h : Pair m n) (s : See none f m v) :
    See none f n v := by
  induction h generalizing B with
  | hide a =>
    cases s with
    | skip => exact .skip
    | sym => exact ((current a).2 _ .var).elim
    | abs => exact ((current a).1 _ rfl).elim
    | ap d r =>
      obtain ⟨_,u⟩ := r.headed d
      exact ((current a).2 _ (.app u)).elim
  | var => cases s <;> constructor
  | app _ _ l r =>
    cases s with
    | skip => exact .skip
    | ap e u w => exact .ap e (l u) (r w)
  | lam _ b =>
    cases s with
    | skip => exact .skip
    | abs v => exact .abs (b v)

theorem visible (h : Pair m n) {v : View A} (s : Reads m v) : Reads n v := by
  obtain ⟨p,r,y⟩ := s
  induction r generalizing n with
  | refl => exact ⟨_,.refl,sameShape h y⟩
  | step t _ ih =>
    obtain ⟨_,u,d⟩ := simulate t h
    obtain ⟨_,g,k⟩ := ih d y
    exact ⟨_,.step u g,k⟩

/-- Compatible closure of β and replacement of hidden terms. -/
inductive Agree : T A → T A → Prop where
  | beta {m n : T A} : Beta m n → Agree m n
  | pair {m n : T A} : Pair m n → Agree m n
  | trans {m n p : T A} : Agree m n → Agree n p → Agree m p

theorem same (h : Agree m n) : SameViews m n := by
  intro v
  induction h with
  | beta h => exact ⟨fun a => Observes.beta a h,fun a => Observes.beta a h.symm⟩
  | pair h => exact ⟨visible h,visible (flip h)⟩
  | trans _ _ a b => exact a.trans b

theorem normal (h : Agree m n) (nf : Factor.normal n = true) : Beta m n :=
  normalDetermines (same h) nf

theorem reverse (h : Agree m n) : Agree n m := by
  induction h with
  | beta h => exact .beta h.symm
  | pair h => exact .pair (flip h)
  | trans _ _ l r => exact r.trans l

theorem bind {m n : T (Option A)} (h : Agree m n) : Agree (lam m) (lam n) := by
  induction h with
  | beta h => exact .beta (.lam h)
  | pair h => exact .pair (.lam h)
  | trans _ _ l r => exact l.trans r

theorem apply (l : Agree m p) (r : Agree n q) : Agree (app m n) (app p q) := by
  apply Agree.trans (n := app p n)
  · induction l with
    | beta h => exact .beta (.app h .refl)
    | pair h => exact .pair (.app h (self _))
    | trans _ _ a b => exact a.trans b
  · induction r with
    | beta h => exact .beta (.app .refl h)
    | pair h => exact .pair (.app (self _) h)
    | trans _ _ a b => exact a.trans b

theorem subst (h : Agree m n) (s : A → T B) : Agree (sub s m) (sub s n) := by
  induction h with
  | beta h => exact .beta (Context.applySub h _)
  | pair h => exact .pair (pairedSub h (fun _ => self _))
  | trans _ _ l r => exact l.trans r

end FrontierResearch.DuplicationGroups.Views
