import FrontierResearch.SlotEvaluation.Return

/-! Predicting one moving output at infinitely many off-data probes.
No assumed correctness on any genuine datum. -/
namespace FrontierResearch.SlotEvaluation.Forecast
open T Factor Slots Projection SwapLabels FiniteInterpolation Thin RepresentedActions
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open ZeroReturn.Sequence (Universal)
open ZeroReturn.Probes (probe cover cong)
open RepresentedActions.TestPair (Find Code lit first second both)
open Sequence (Runs)
variable {w : Nat → Closed} {D : Closed}

/-- An agreement with a return that sends this slot into the data
and fixes one other specified datum. -/
def MatchAt (C H Z X Q : Closed) :=
  InRange C (Q ·ₗ X) ∧ Fixed Q Z ∧ Beta (L ·ₗ (Q ·ₗ X)) (H ·ₗ X)

theorem transport (d : Beta X Y) (g : Beta Q R) (a : MatchAt C H Z X Q) :
    MatchAt C H Z Y R := by
  obtain ⟨m,v,b⟩ := a
  exact ⟨m.transport (.app g.symm d.symm),(Beta.app g.symm .refl).trans v,
    (Beta.app .refl (.app g.symm d.symm)).trans (b.trans (.app .refl d))⟩

theorem search (C H Z : Closed) :
    Histories.Search fun x => ∃ Q, MatchAt C H Z (probe x) Q := by
  have f : Code fun x _ => probe x := by
    exact TestPair.app (TestPair.app (lit (Slots.w ·ₗ Slots.w))
      (TestPair.app first (lit _))) (TestPair.app first (lit _))
  have g := TestPair.app second f
  have h : Find fun x Q => MatchAt C H Z (probe x) Q :=
    both (TestPair.run (Trial.image C) g) (both
      (TestPair.eq (TestPair.app second (lit _)) (lit _))
      (TestPair.eq (TestPair.app (lit L) g) (TestPair.app (lit H) f)))
  exact TestPair.existsRight h (fun _ _ _ e => transport .refl e)

def Predicts (C H : Closed) (w : Nat → Closed) :=
  ∀ Z, InRange C Z → Often fun i => ∃ Q, MatchAt C H Z (probe (w i)) Q

theorem all (k : Universal w) (b : Predicts C H w) (z : InRange C Z) (x y : Closed) :
    ∃ Q, MatchAt C H Z (enc x y) Q := by
  apply Classical.byContradiction
  intro h
  obtain ⟨N,f⟩ := k.2.2 _ ⟨search C H Z,Injective.box x y,
    fun _ e ⟨Q,g⟩ => h ⟨Q,transport ((cong e).trans (cover x y)) .refl g⟩⟩
  obtain ⟨i,u,v⟩ := b Z z N
  exact f i u v

theorem passes (k : Universal w) (b : Predicts C H w) (p : Closed × Closed) :
    Return.Pass C (after H) p := by
  obtain ⟨Q,m,_,e⟩ := all k b (onRange C p.1 p.2) p.1 p.2
  obtain ⟨D,d,v,g⟩ := all k b (onRange C p.1 p.2) (label C p.1 p.2) (label C p.2 p.1)
  exact ⟨m.transport ((afterApply _ _).trans ((Beta.app .refl e.symm).trans (involution m).2)),
    (afterApply _ _).trans ((Beta.app .refl g.symm).trans ((involution d).2.trans v))⟩

theorem iffReturn (r : Realizes n C) (k : Universal w) :
    (∃ H, Predicts C H w) ↔ ∃ R, Retracts C R := by
  constructor
  · rintro ⟨H,b⟩
    exact (Return.globalIff r).mp ⟨_,passes k b⟩
  rintro ⟨R,a⟩
  exact ⟨after R,fun Z z i => ⟨i,Nat.le_refl _,R,a.1 _,a.2 _ z,(afterApply _ _).symm⟩⟩

variable {s : Nat → Nat}

def Timely (C : Closed) (q w : Nat → Closed) (s : Nat → Nat) :=
  (∀ i, i ≤ s i) ∧ Late fun i => InRange C (q (s i) ·ₗ probe (w i))

def Agrees (q w : Nat → Closed) (s : Nat → Nat) (H : Closed) :=
  Often fun i => Beta (after (q (s i)) ·ₗ probe (w i)) (H ·ₗ probe (w i))

theorem schedule (a : Runs C q) (w : Nat → Closed) : ∃ s, Timely C q w s := by
  have m (i : Nat) : ∃ j, i ≤ j ∧ InRange C (q j ·ₗ probe (w i)) := by
    obtain ⟨t,k⟩ := Sequence.constant a (probe (w i))
    exact ⟨t+i,by omega,(k _ (by omega)).1.1⟩
  exact ⟨fun i => Classical.choose (m i),fun i => (Classical.choose_spec (m i)).1,
    0,fun i _ => (Classical.choose_spec (m i)).2⟩

theorem sample (a : Runs C q) (t : Timely C q w s) (b : Agrees q w s H) :
    Predicts C H w := by
  intro Z z N
  obtain ⟨k,m⟩ := Count.agrees a z
  obtain ⟨l,u⟩ := t.2
  obtain ⟨i,j,e⟩ := b (N+k+l)
  exact ⟨i,by omega,q (s i),u i (by omega),m _ (Nat.le_trans (by omega) (t.1 i)),
    (afterApply _ _).symm.trans e⟩

theorem fromSample (r : Realizes n C) (k : Universal w) (a : Runs C q)
    (t : Timely C q w s) (b : Agrees q w s H) :
    ∃ R, Retracts C R ∧ Exactly (Fixed (after R)) (n+1) := by
  obtain ⟨R,v⟩ := (iffReturn r k).mp ⟨H,sample a t b⟩
  exact ⟨R,v,unrestricted r v⟩

theorem escape (r : Realizes n C) (k : Universal w) (a : Runs C q)
    (t : Timely C q w s) (d : ¬ ∃ R, Retracts C R) (l : List Closed) :
    Late fun i => ∀ H ∈ l, ¬ Beta (after (q (s i)) ·ₗ probe (w i)) (H ·ₗ probe (w i)) := by
  apply Thin.finite (T := fun H i =>
    ¬ Beta (after (q (s i)) ·ₗ probe (w i)) (H ·ₗ probe (w i)))
  intro H _
  apply Classical.byContradiction
  intro e
  apply d
  apply (iffReturn r k).mp
  refine ⟨H,sample a t ?_⟩
  intro N
  apply Classical.byContradiction
  intro f
  exact e ⟨N,fun i u v => f ⟨i,u,v⟩⟩
end FrontierResearch.SlotEvaluation.Forecast
