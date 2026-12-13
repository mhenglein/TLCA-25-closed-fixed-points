import FrontierResearch.OpenLabels.Wait

/-! Each occurrence of a free variable may carry its own reduct.
    Pull an arbitrary reduction back through closed zero fillings.
    In the other direction the open path need not touch any filling. -/
namespace FrontierResearch.OpenLabels.Fill
open T Bohm Recurrence Wait
open Injective (box)
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {m n p q : T A} {s : A → Option Closed} {t : B → Option Closed}

def lift (s : A → Option Closed) : Option A → Option Closed
  | none => none
  | some x => s x

inductive Fills : {A : Type} → (A → Option Closed) → T A → T A → Prop where
  | v {A : Type} {s : A → Option Closed} {a : A} : s a = none → Fills s (var a) (var a)
  | atZero {A : Type} {s : A → Option Closed} {a : A} {X Y : Closed} :
      s a = some X → Zero X → Red X Y → Fills s (var a) (closedIn Y)
  | ap {A : Type} {s : A → Option Closed} {m n p q : T A} :
      Fills s m n → Fills s p q → Fills s (app m p) (app n q)
  | abs {A : Type} {s : A → Option Closed} {m n : T (Option A)} :
      Fills (lift s) m n → Fills s (lam m) (lam n)

theorem renClosed (Y : Closed) (r : A → B) : ren r (closedIn Y) = closedIn Y := by
  rw [closedIn,renRen]
  have e : (fun x : Empty => r (Empty.elim x)) = Empty.elim := by funext x; cases x
  rw [e]; rfl

theorem rename (h : Fills s m n) (r : A → B) (e : ∀ x, t (r x) = s x) :
    Fills t (ren r m) (ren r n) := by
  induction h generalizing B with
  | v g => exact .v ((e _).trans g)
  | atZero g z p =>
    rw [renClosed]
    exact .atZero ((e _).trans g) z p
  | ap _ _ l k => exact .ap (l _ e) (k _ e)
  | abs _ ih =>
    apply Fills.abs
    exact ih _ (fun x => by cases x with
      | none => rfl
      | some x => exact e x)

theorem subst (h : Fills s m n) {f g : A → T B}
    (plain : ∀ a, s a = none → Fills t (f a) (g a))
    (kept : ∀ a X, s a = some X → ∃ b, f a = var b ∧ t b = some X) :
    Fills t (sub f m) (sub g n) := by
  induction h generalizing B with
  | v e => exact plain _ e
  | atZero e z p =>
    obtain ⟨_,w,k⟩ := kept _ _ e
    rw [sub,w,closedSub]
    exact .atZero k z p
  | ap _ _ l r => exact .ap (l plain kept) (r plain kept)
  | abs _ ih =>
    apply Fills.abs
    apply ih
    · intro a e
      cases a with
      | none => exact .v rfl
      | some x => exact rename (plain x e) some (fun _ => rfl)
    · intro a X e
      cases a with
      | none => cases e
      | some x =>
        obtain ⟨b,w,k⟩ := kept x X e
        exact ⟨some b,by rw [up,w]; rfl,k⟩

theorem contract {a b : T (Option A)} (h : Fills (lift s) a b) (k : Fills s m n) :
    Fills s (sub (plug m) a) (sub (plug n) b) := by
  apply subst h
  · intro x e
    cases x with
    | none => exact k
    | some => exact .v e
  · intro x X e
    cases x with
    | none => cases e
    | some x => exact ⟨x,rfl,e⟩

theorem binder {b : T (Option A)} (h : Fills s m (lam b)) :
    ∃ a, m = lam a ∧ Fills (lift s) a b := by
  generalize e : lam b = k at h
  cases h with
  | abs f => cases e; exact ⟨_,rfl,f⟩
  | @atZero _ _ _ _ Y _ z r =>
    cases Y with
    | lam => exact (z _ r).elim
    | _ => cases e
  | _ => cases e

theorem pullStep (h : Fills s m n) (a : Par n p) : ∃ t, Par m t ∧ Fills s t p := by
  induction h with
  | v k => cases a; exact ⟨_,.var _,.v k⟩
  | atZero k z r =>
    obtain ⟨_,u,rfl⟩ := unrenameStep _ a
    exact ⟨_,.var _,.atZero k z (r.trans (.step u .refl))⟩
  | abs _ ih =>
    cases a with
    | lam g =>
      obtain ⟨_,v,w⟩ := ih g
      exact ⟨_,.lam v,.abs w⟩
  | ap l _ ih jh =>
    cases a with
    | app b d =>
      obtain ⟨_,v,w⟩ := ih b
      obtain ⟨_,u,f⟩ := jh d
      exact ⟨_,.app v u,.ap w f⟩
    | root b d =>
      obtain ⟨_,rfl,_⟩ := binder l
      obtain ⟨_,v,w⟩ := ih (.lam b)
      obtain ⟨_,u,f⟩ := jh d
      cases v with
      | lam v =>
        cases w with
        | abs z => exact ⟨_,.root v u,contract z f⟩

theorem pushStep (h : Fills s m n) (a : Par m p) : ∃ t, Par n t ∧ Fills s p t := by
  induction a with
  | var => exact ⟨_,.refl _,h⟩
  | lam _ ih =>
    cases h with
    | abs k =>
      obtain ⟨_,u,f⟩ := ih k
      exact ⟨_,.lam u,.abs f⟩
  | app _ _ ih jh =>
    cases h with
    | ap l r =>
      obtain ⟨_,v,w⟩ := ih l
      obtain ⟨_,u,f⟩ := jh r
      exact ⟨_,.app v u,.ap w f⟩
  | root _ _ ih jh =>
    cases h with
    | ap l r =>
      cases l with
      | abs l =>
        obtain ⟨_,v,w⟩ := ih l
        obtain ⟨_,u,f⟩ := jh r
        exact ⟨_,.root v u,contract w f⟩

theorem pull (h : Fills s m n) (a : Red n p) : ∃ t, Red m t ∧ Fills s t p := by
  induction a generalizing m with
  | refl => exact ⟨_,.refl,h⟩
  | step f _ ih =>
    obtain ⟨_,u,g⟩ := pullStep h f
    obtain ⟨_,v,k⟩ := ih g
    exact ⟨_,.step u v,k⟩

theorem push (h : Fills s m n) (a : Red m p) : ∃ t, Red n t ∧ Fills s p t := by
  induction a generalizing n with
  | refl => exact ⟨_,.refl,h⟩
  | step f _ ih =>
    obtain ⟨_,u,g⟩ := pushStep h f
    obtain ⟨_,v,k⟩ := ih g
    exact ⟨_,.step u v,k⟩

theorem plain (u : T A) (r : A → B) (e : ∀ x, t (r x) = none) :
    Fills t (ren r u) (ren r u) := by
  induction u generalizing B with
  | var => exact .v (e _)
  | app _ _ ih jh => exact .ap (ih _ e) (jh _ e)
  | lam _ ih =>
    apply Fills.abs
    exact ih _ (fun x => by cases x with
      | none => rfl
      | some x => exact e x)

def pair (u v : Closed) (x : Bool) := some (if x then v else u)
def opened (C : Closed) : T Bool := closedIn C ·ₗ box (var false) (var true)

theorem initial (C : Closed) {u v : Closed} (l : Zero u) (r : Zero v) :
    Fills (pair u v) (opened C) (closedIn (SwapLabels.label C u v)) := by
  have e : (closedIn (box u v) : T Bool) = box (closedIn u) (closedIn v) := by
    simp only [closedIn,BohmSeed.renAsSub,Injective.subBox]
  change Fills _ _ (closedIn C ·ₗ closedIn (box u v))
  rw [e]
  have a : Fills (pair u v) (var false) (closedIn u) := .atZero rfl l .refl
  have b : Fills (pair u v) (var true) (closedIn v) := .atZero rfl r .refl
  exact .ap (plain C Empty.elim (fun x => nomatch x))
    (.abs (.ap (.ap (.v rfl) (rename a some (fun _ => rfl))) (rename b some (fun _ => rfl))))

theorem joinFamily {k : Nat} (ss : Fin k → A → Option Closed) (xs : Fin k → T A)
    (h : ∀ i, ∃ u, Red m u ∧ Fills (ss i) u (xs i)) :
    ∃ o, Red m o ∧ ∀ i, ∃ y, Red (xs i) y ∧ Fills (ss i) o y := by
  induction k with
  | zero => exact ⟨m,.refl,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨u,p,f⟩ := h 0
    obtain ⟨v,q,g⟩ := ih (fun i => ss i.succ) (fun i => xs i.succ) (fun i => h i.succ)
    obtain ⟨o,l,r⟩ := p.confluent q
    refine ⟨o,p.trans l,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact push f l
    | succ i =>
      obtain ⟨_,a,b⟩ := g i
      obtain ⟨y,c,d⟩ := push b r
      exact ⟨y,a.trans c,d⟩

/-- The same open reduct serves every history, with pointwise fillings. -/
theorem labels (C : Closed) {k : Nat} (u v x : Fin k → Closed)
    (l : ∀ i, Zero (u i)) (r : ∀ i, Zero (v i))
    (h : ∀ i, Red (SwapLabels.label C (u i) (v i)) (x i)) :
    ∃ o, Red (opened C) o ∧ ∀ i, ∃ y, Red (x i) y ∧
      Fills (pair (u i) (v i)) o (closedIn y) := by
  obtain ⟨o,d,g⟩ := joinFamily (m := opened C) (fun i => pair (u i) (v i))
    (fun i => closedIn (x i)) (fun i =>
      pull (initial C (l i) (r i)) (Generator.renameRed (h i) Empty.elim))
  refine ⟨o,d,fun i => ?_⟩
  obtain ⟨_,a,b⟩ := g i
  obtain ⟨_,e,rfl⟩ := unrename _ a
  exact ⟨_,e,b⟩

end FrontierResearch.OpenLabels.Fill
