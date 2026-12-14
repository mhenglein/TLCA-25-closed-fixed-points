import FrontierResearch.GuardedOccurrences.Exterior
import FrontierResearch.GuardedOccurrences.Collision

/-! Two terms agree when they have reducts with the same exterior.
    This is a congruence containing beta and C u = C v. -/
namespace FrontierResearch.GuardedOccurrences.Separation
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes FiniteIterates Basic Cut Exterior FiniteSections.Live
open Injective (it itSub itAdd itCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {i j k : Nat} {C F X Y : Closed} {e : Program}
variable {m n p : T A} {x y : A} {P : A → Prop}

variable {q : T A} {c : T Unit} {Z : Closed}

def Agree (C : Closed) (m n : T A) := ∃ a b, Red m a ∧ Red n b ∧ Same C a b

theorem Agree.ofBeta (e : Beta m n) : Agree C m n := by
  obtain ⟨_,p,q⟩ := churchRosser.mp e
  exact ⟨_,_,p,q,.refl _⟩

theorem Agree.skip (m n : T A) : Agree C (closedIn C ·ₗ m) (closedIn C ·ₗ n) :=
  ⟨_,_,.refl,.refl,.skip⟩

theorem Agree.symm (a : Agree C m n) : Agree C n m := by
  obtain ⟨_,_,u,v,h⟩ := a
  exact ⟨_,_,v,u,h.symm⟩

theorem Agree.trans (a : Agree C m n) (g : Guard C) (b : Agree C n p) : Agree C m p := by
  obtain ⟨_,_,i,j,u⟩ := a
  obtain ⟨_,_,k,l,v⟩ := b
  obtain ⟨_,s,t⟩ := j.confluent k
  obtain ⟨_,w,r⟩ := u.symm.red g s
  obtain ⟨_,f,d⟩ := v.red g t
  exact ⟨_,_,i.trans w,l.trans f,r.symm.trans d⟩

theorem Agree.app (a : Agree C m n) (b : Agree C p q) : Agree C (m ·ₗ p) (n ·ₗ q) := by
  obtain ⟨_,_,i,j,u⟩ := a
  obtain ⟨_,_,k,l,v⟩ := b
  exact ⟨_,_,i.app k,j.app l,.app u v⟩

theorem Agree.lam {u v : T (Option A)} (a : Agree C u v) : Agree C (lam u) (lam v) := by
  obtain ⟨_,_,i,j,h⟩ := a
  exact ⟨_,_,i.lam,j.lam,.lam h⟩

theorem instances (h : Hidden C m) (s t : A → T B) : Agree C (sub s m) (sub t m) := by
  obtain ⟨_,u,p⟩ := h
  exact ⟨_,_,subRed s u,subRed t u,fillSafe p (fun _ k => k.elim)⟩

theorem powers (h : At C F c k) (x y : T A) :
    Agree C (useAt c (it (closedIn F) k x)) (useAt c (it (closedIn F) k y)) := by
  have r := instances h (fun _ => x) (fun _ => y)
  simp only [FiniteSections.Tag.changed,itSub,closedSub,sub] at r
  exact r

theorem deepAgree (h : At C F c k) (g : Guard C) (p : deep F X) (q : deep F Y) :
    Agree C (useAt c X) (useAt c Y) := by
  obtain ⟨x,d⟩ := p k
  obtain ⟨y,e⟩ := q k
  have s := powers h x y
  rw [closedSelf] at s
  exact ((Agree.ofBeta (FiniteSections.Tag.cong c d.symm)).trans g s).trans g
    (.ofBeta (FiniteSections.Tag.cong c e))

theorem separate (g : Guard C) (p : twiceDeep F X)
    (h : Avoid C (compile F) i (useAt c X)) (a : deep F Y) (b : deep F Z)
    (d : ¬ Agree C (useAt c Y) (useAt c Z)) : Infinite F :=
  Collision.diverge g p h (fun _ t => d (deepAgree t g a b))

theorem fixed (g : Guard C) (x : Fixed F X) (y : Fixed F Y)
    (h : Avoid C (compile F) i X) (d : ¬ Agree C X Y) : Infinite F :=
  separate (c := var ()) g (periodDeep ⟨0,x⟩) h
    (fun k => ⟨_,fixedIter x k⟩) (fun k => ⟨_,fixedIter y k⟩) d

theorem unavoidable (fin : ¬ Infinite F) (g : Guard C) (p : twiceDeep F X)
    (a : deep F Y) (b : deep F Z) (d : ¬ Agree C (useAt c Y) (useAt c Z)) (i : Nat) :
    ∃ V, Red (useAt c X) V ∧ ∀ W, Red V W → ¬ Clear C (compile F) i W :=
  Collision.forced fin g p (fun _ t => d (deepAgree t g a b)) i

end FrontierResearch.GuardedOccurrences.Separation
