import FrontierResearch.SlotDepth.Collision

/-! A uniform even number of identity applications recovers genuine
slots, including at an open power and all subsequent powers. -/
namespace FrontierResearch.SlotDepth.Strip
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes Slots FiniteIterates FiniteSections.Live Frame
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (it)
open Carry (Has)
variable {B : Type} {m p : T A} {c : T Unit}

def drop (m : T A) : Nat → T A
  | 0 => m
  | n+1 => drop (m ·ₗ I) n

theorem congr (h : Beta m p) (n : Nat) : Beta (drop m n) (drop p n) := by
  induction n generalizing m p with
  | zero => exact h
  | succ _ ih => exact ih (.app h .refl)

theorem next (m : T A) (n : Nat) : drop m (n+1) = drop m n ·ₗ I := by
  induction n generalizing m with
  | zero => rfl
  | succ _ ih => exact ih _

theorem substitute (m : T A) (n : Nat) (s : A → T B) :
    sub s (drop m n) = drop (sub s m) n := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => rw [drop,ih,sub]; rfl

theorem once {a b : T A} : Beta (enc a b ·ₗ I) (enc b a) := by
  apply (Beta.app (unroll _ _).sound .refl).trans
  apply Beta.trans .root
  rw [sub,cancel]
  exact .root

theorem keep (p : Has m) : Has (m ·ₗ I) := by
  obtain ⟨_,_,e⟩ := p
  exact ⟨_,_,(Beta.app e .refl).trans once⟩

theorem later (h : Has (drop m k)) (d : k ≤ n) : Has (drop m n) := by
  induction d with
  | refl => exact h
  | step _ ih => rw [next]; exact keep ih

theorem strip (b : Prefix m) : ∃ n, Has (drop m n) := by
  suffices ∀ {B : Type} (s : A → T B), ∃ n, Has (drop (sub s m) n) by
    simpa only [subId] using this var
  induction b with
  | raw => exact fun _ => ⟨0,_,_,.refl⟩
  | layer _ ih =>
    intro B s
    obtain ⟨n,y⟩ := ih (fun i => sub (plug (I : T B)) (up s i))
    refine ⟨n+1,?_⟩
    rw [drop]
    apply y.move
    apply congr
    apply Beta.trans .root
    rw [sub,sub,sub,subSub]
    exact .root

theorem enough (h : Reaches m) : ∃ r, Has (drop m (2*r)) := by
  obtain ⟨_,v,r⟩ := h
  obtain ⟨n,b⟩ := strip r
  exact ⟨n,later (b.move (congr v.sound n)) (by omega)⟩

theorem common (a : ¬ Infinite F) (p : twiceDeep F X) (h : Reaches (useAt c X)) :
    ∃ k r, ∀ j, k ≤ j → ∀ i, 2*r ≤ i →
      ∀ {B : Type} (t : T B), Has (drop (useAt c (it (closedIn F) j t)) i) := by
  obtain ⟨k,q⟩ := Collision.uniform a p h
  obtain ⟨r,u⟩ := enough q
  refine ⟨k,r,?_⟩
  intro j v i w B t
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le v
  rw [Nat.add_comm,splitIt]
  have g := (later u w).subst (fun _ => it (closedIn F) d t)
  rw [substitute,FiniteSections.Tag.changed,Injective.itSub,closedSub,sub] at g
  exact g

theorem fail (p : twiceDeep F X) (h : Has (useAt c X))
    (d : deep F Y) (b : ∀ r, ¬ Has (drop (useAt c Y) (2*r))) : Infinite F :=
  Collision.separate p (ofSlot h) d (fun t => let ⟨_,e⟩ := enough t; b _ e)

end FrontierResearch.SlotDepth.Strip
