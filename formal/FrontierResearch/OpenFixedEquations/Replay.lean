import FrontierResearch.OpenFixedEquations.Parse

/-! One parallel step in a term with a reading preserves its interpretation
under every valid assignment. Both fields may change in the same step. -/
namespace FrontierResearch.OpenFixedEquations.Replay
open T Factor BohmSeed Bohm Recurrence Engine Parse
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open OpenFixedEquations.Choices
variable {B : Type} {a b c d : T A} {z : A} {e : Reading}

theorem halfStep (p : Key) (z : A) (v : Par (halfOf p (var z)) a) :
    ∃ q, Related p q ∧ a = halfOf q (var z) := by
  rw [spread] at v
  cases v with | lam v =>
   cases v with | lam v =>
    cases v with | lam v =>
     cases v with | app y v =>
      cases y
      cases v with | app v b =>
       cases v with | app v a =>
        cases v with | app v c =>
         cases v with | app i j =>
          cases i; cases j; cases c
          obtain ⟨l,r,rfl⟩ := unrenameStep p.1 a
          obtain ⟨t,s,rfl⟩ := unrenameStep p.2 b
          exact ⟨(l,t),⟨r.sound,s.sound⟩,(spread (l,t) z).symm⟩

def Coherent (e : Reading) (z : A) (a b : T A) : Prop :=
  ∀ {D : Type} (s : A → T D), Valid e (s z) → Beta (sub s a) (sub s b)

theorem elim {m n : T (Option A)} (h : Coherent e z (lam m) (lam n))
    (u : Coherent e z a b) : Coherent e z (lam m ·ₗ a) (sub (plug b) n) := by
  intro D s k
  exact (Beta.app (h s k) (u s k)).trans (Slots.instantiate (Beta.root (m := n) (n := b)) s)

theorem step (h : Read e z a c) (r : Par a b) :
    ∃ t, Read e z b t ∧ Coherent e z c t := by
  induction h with
  | raw d => cases r; exact ⟨_,.raw d,fun _ _ => .refl⟩
  | @token A z P Q =>
    cases r with
    | app u v =>
      cases v
      cases u with
      | app l r =>
        obtain ⟨P',lp,rfl⟩ := halfStep _ _ l
        obtain ⟨Q',lq,rfl⟩ := halfStep _ _ r
        refine ⟨_,.token (p := P') (q := Q'),?_⟩
        intro D s w
        rw [markSub,markSub]
        exact Choices.change w lp lq
      | root l r =>
        obtain ⟨P',lp,k⟩ := halfStep P z (.lam l)
        cases T.lam.inj k
        obtain ⟨Q',lq,rfl⟩ := halfStep _ _ r
        rw [const,sub,shift,offersSub,sub,cancel]
        refine ⟨_,.discard (printed P' (.token (p := Q') (q := Q'))),?_⟩
        intro D s w
        rw [markSub,offersSub,markSub]
        exact Choices.print w lp lq
  | @discard _ z a _ _ ih =>
    cases r with
    | app l r =>
      cases r
      cases l with
      | lam p =>
        obtain ⟨_,s,rfl⟩ := unrenameStep a p
        obtain ⟨_,t,w⟩ := ih s
        exact ⟨_,.discard t,w⟩
    | root l r =>
      cases r
      obtain ⟨_,s,rfl⟩ := unrenameStep a l
      rw [cancel]; exact ih s
  | ap x _ l t =>
    cases r with
    | app u v =>
      obtain ⟨_,p,h⟩ := l u
      obtain ⟨_,q,k⟩ := t v
      exact ⟨_,.ap p q,fun s w => .app (h s w) (k s w)⟩
    | root u v =>
      cases x with
      | bind m =>
        obtain ⟨_,p,h⟩ := l (.lam u)
        obtain ⟨_,q,k⟩ := t v
        cases p with
        | bind j => exact ⟨_,contract j q,elim h k⟩
  | bind _ ih =>
    cases r with
    | lam p =>
      obtain ⟨_,q,k⟩ := ih p
      exact ⟨_,.bind q,fun s w => .lam (k (up s) (higher w))⟩

theorem along (h : Read e z a c) (r : Red a b) :
    ∃ t, Read e z b t ∧ Coherent e z c t := by
  induction r generalizing c with
  | refl => exact ⟨_,h,fun _ _ => .refl⟩
  | step p _ ih =>
    obtain ⟨_,q,k⟩ := step h p
    obtain ⟨_,v,w⟩ := ih q
    exact ⟨_,v,fun s t => (k s t).trans (w s t)⟩

theorem reflect (u : Read e z a c) (v : Read e z b d) (h : Beta a b) :
    Coherent e z c d := by
  obtain ⟨_,p,q⟩ := churchRosser.mp h
  obtain ⟨_,i,k⟩ := along u p
  obtain ⟨_,j,l⟩ := along v q
  cases unique i j
  exact fun s w => (k s w).trans (l s w).symm

end FrontierResearch.OpenFixedEquations.Replay
