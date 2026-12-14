import FrontierResearch.HiddenDemand.Slot
import FrontierResearch.BohmView
import FrontierResearch.AffineIterates

/-! If a substituted term applied to k arguments has variable head modulo β,
the original has a head normal form with at most k leading binders. -/
namespace FrontierResearch.HiddenDemand.Arity
open T WeakHead AffineIterates Bohm Factor
set_option autoImplicit false
variable {A B : Type} {i j k n b : Nat} {s t : Bool}

variable {m p : T A} {x : A}

/-- Count exactly the initial binders. The arguments at the head variable
    need no normal form. -/
inductive Form : {A : Type} → Nat → T A → Prop where
  | bare {A : Type} {x : A} {m : T A} : BohmView.Head x m → Form 0 m
  | under {A : Type} {k : Nat} {b : T (Option A)} : Form k b → Form (k+1) (lam b)

def Solves (m : T A) (k : Nat) := ∃ i u, i ≤ k ∧ Red m u ∧ Form i u

theorem before (r : Red m p) (h : Solves p k) : Solves m k := by
  obtain ⟨i,u,a,b,d⟩ := h
  exact ⟨i,u,a,r.trans b,d⟩

theorem bind {b : T (Option A)} (h : Solves b k) : Solves (lam b) (k+1) := by
  obtain ⟨i,u,a,r,d⟩ := h
  exact ⟨_,_,Nat.succ_le_succ a,r.lam,.under d⟩

theorem start (m : T A) :
    (∃ x, BohmView.Head x m) ∨ (∃ b, m = lam b) ∨ ∃ p, WeakHead.Head m p := by
  induction m with
  | var => exact .inl ⟨_,.var⟩
  | lam => exact .inr (.inl ⟨_,rfl⟩)
  | app _ _ ih _ =>
    rcases ih with ⟨x,h⟩ | ⟨_,rfl⟩ | ⟨_,h⟩
    · exact .inl ⟨_,.app h⟩
    · exact .inr (.inr ⟨_,.root⟩)
    · exact .inr (.inr ⟨_,.left h⟩)

theorem lift (h : WeakHead.Head m p) (f : A → T B) :
    WeakHead.Head (sub f m) (sub f p) := by
  induction h with
  | root => rw [contractSub]; exact .root
  | left _ ih => exact .left ih

theorem stack (h : WeakHead.Head m p) (l : List (T A)) :
    WeakHead.Head (applyAll m l) (applyAll p l) := by
  induction l generalizing m p with
  | nil => exact h
  | cons _ _ ih => exact ih (.left h)

theorem stop (h : BohmView.Head x m) (j : WeakHead.Head m p) : False := by
  induction h generalizing p with
  | var => cases j
  | app a ih =>
    cases j with
    | root => cases a
    | left f => exact ih f

theorem body {a : T (Option A)} (t : T B) (f : A → T B) (l : List (T B)) :
    WeakHead.Head (applyAll (sub f (lam a)) (t :: l))
      (applyAll (sub (fun i => sub (plug t) (up f i)) a) l) := by
  rw [← subSub]
  exact stack .root l


theorem pull {u v : T B} {y : B} (r : Path u v) (d : BohmView.Head y v)
    (f : A → T B) (l : List (T B)) (e : u = applyAll (sub f m) l) :
    Solves m l.length := by
  induction r generalizing A l with
  | refl =>
    cases e
    rcases start m with ⟨x,h⟩ | ⟨a,rfl⟩ | ⟨_,h⟩
    · exact ⟨_,_,Nat.zero_le _,.refl,.bare h⟩
    · cases l with
      | nil => cases d
      | cons t l => exact (stop d (body t f l)).elim
    · exact (stop d (stack (lift h f) l)).elim
  | step h _ ih =>
    cases e
    rcases start m with ⟨x,b⟩ | ⟨a,rfl⟩ | ⟨p,b⟩
    · exact ⟨_,_,Nat.zero_le _,.refl,.bare b⟩
    · cases l with
      | nil => cases h
      | cons t l =>
        apply bind
        exact ih d _ l (h.det (body t f l))
    · apply before (.step b.par .refl)
      exact ih d f l (h.det (stack (lift b f) l))

theorem below (r : Below m p) (d : BohmView.Head x p) : BohmView.Head x m := by
  induction r with
  | var => exact d
  | lam => cases d
  | app _ _ ih => cases d with | app b => exact .app (ih b)

theorem found (d : BohmView.Head x m) (r : Red m p) : BohmView.Head x p := by
  induction r with
  | refl => exact d
  | step h _ ih => exact ih (d.par h)

theorem arity (f : A → T B) (l : List (T B)) {u : T B} {y : B}
    (e : Beta (applyAll (sub f m) l) u) (d : BohmView.Head y u) :
    Solves m l.length := by
  obtain ⟨_,a,b⟩ := churchRosser.mp e
  obtain ⟨_,r,t⟩ := WeakHead.factor a
  exact pull r (below t (found d b)) f l rfl

theorem terminal {X : Closed} (l : List (T A))
    (e : Beta (applyAll (closedIn X) l) m) (d : BohmView.Head x m) :
    ∃ i u, 0 < i ∧ i ≤ l.length ∧ Red X u ∧ Form i u := by
  have a : (closedIn X : T A) = sub (fun z : Empty => var (Empty.elim z : A)) X := by
    rw [← subRen X Empty.elim T.var, subId]
    rfl
  rw [a] at e
  obtain ⟨i,u,b,c,g⟩ := arity _ _ e d
  refine ⟨i,u,?_,b,c,g⟩
  cases g with
  | bare h => rename_i z; nomatch z
  | under => exact Nat.zero_lt_succ _


end FrontierResearch.HiddenDemand.Arity
