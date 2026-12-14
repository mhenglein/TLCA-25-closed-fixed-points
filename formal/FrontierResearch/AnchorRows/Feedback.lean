import FrontierResearch.AnchorRows.Table

/-! A successful test has to justify its own answer. A strictly earlier pointer is also allowed. -/
namespace FrontierResearch.AnchorRows.Feedback
open T Slots SwapLabels Projection LiteralReturn SuffixReturn.Rules TheoryReturn.Anchors
open Injective (box project)
open Pins
local infixl:70 " ·ₗ " => T.app

def Call (c : Stages.Data) (H X : Closed) := H ·ₗ (op c 3 ·ₗ X) ·ₗ (op c 4 ·ₗ X)
def target (c : Stages.Data) (H : Closed) (p : Pair) :=
  Beta (H ·ₗ lab c p ·ₗ lab c p.swap) (Z c p)

def Wants (c : Stages.Data) (s : SetOfPairs) (X : Closed) :=
  ∃ H p, s.mem p ∧ target c H p ∧ Beta (Call c H X) X

def Tests (c : Stages.Data) (s : SetOfPairs) (X : Closed) (p : Pair) :=
  s.mem p ∧ (Beta X (Z c p) ∨ ∃ H, target c H p ∧ Beta (Call c H X) X)

structure Search (c : Stages.Data) (s : SetOfPairs) where
  arg : Nat → Closed
  ans : Nat → Pair
  enum : ∀ X, ∃ i, arg i = X
  /-- The links hold before any attempt to show kernel reflection. -/
  covers : Covers c
  extra : ∀ i, Gives c (fun X p => Beta X (arg i) ∧ p = ans i)
  pins : Gives c (fun X p => X = Z c p ∧ s.mem p)
  result : ∀ i,
    (∃ j, j < i ∧ Beta (arg i) (arg j) ∧ E (ans i) (ans j)) ∨
    (∃ p, Tests c s (arg i) p ∧ E (ans i) p) ∨
    ((∀ j, j < i → ¬ Beta (arg i) (arg j)) ∧ ¬ On c s (arg i) ∧ ¬ Wants c s (arg i))

variable {c : Stages.Data} {s : SetOfPairs} {X Y H : Closed} {p q : Pair}
variable (d : Search c s)

def rows (X : Closed) (p : Pair) :=
  (X = Z c p ∧ s.mem p) ∨ ∃ i, Beta X (d.arg i) ∧ p = d.ans i

theorem gives : Gives c (rows d) := by
  rintro X p (h|⟨i,y⟩)
  · exact d.pins h
  · exact d.extra i y

theorem resultOK {i} (t : Tests c s (d.arg i) p) (e : E (d.ans i) p) :
    s.mem (d.ans i) ∧ Beta (d.arg i) (Z c (d.ans i)) := by
  refine ⟨s.sat (flipE e) t.1,Beta.trans ?_ (move d.covers (flipE e))⟩
  rcases t.2 with x|⟨K,k,w⟩
  · exact x
  obtain ⟨u,v⟩ := both (d.extra i) (X := d.arg i) (p := d.ans i) ⟨.refl,rfl⟩
  exact w.symm.trans ((Beta.app (.app .refl (u.trans (preserves d.covers e)))
    (v.trans (preserves d.covers (pairRelReverse e)))).trans k)

def Idle (i : Nat) := (∀ j, j < i → ¬ Beta (d.arg i) (d.arg j)) ∧
  ¬ On c s (d.arg i) ∧ ¬ Wants c s (d.arg i)

theorem outcome (i : Nat) :
    (s.mem (d.ans i) ∧ Beta (d.arg i) (Z c (d.ans i))) ∨
    ∃ j, Idle d j ∧ Beta (d.arg i) (d.arg j) ∧ E (d.ans i) (d.ans j) := by
  rcases d.result i with ⟨j,lt,b,e⟩ | ⟨_,t,e⟩ | h
  · rcases outcome j with ⟨v,z⟩ | ⟨u,k,y,w⟩
    · exact .inl ⟨s.sat (flipE e) v,b.trans (z.trans (move d.covers (flipE e)))⟩
    · exact .inr ⟨u,k,b.trans y,transE e w⟩
  · exact .inl (resultOK d t e)
  · exact .inr ⟨i,h,.refl,Pins.refl _⟩
termination_by i

theorem branch (h : rows d X p) :
    (s.mem p ∧ Beta X (Z c p)) ∨
    ∃ i, Idle d i ∧ Beta X (d.arg i) ∧ E p (d.ans i) := by
  rcases h with ⟨rfl,l⟩|⟨i,b,rfl⟩
  · exact .inl ⟨l,.refl⟩
  rcases outcome d i with ⟨t,e⟩|⟨j,k,a,h⟩
  · exact .inl ⟨t,b.trans e⟩
  · exact .inr ⟨j,k,b.trans a,h⟩

theorem pinned (h : rows d X p) (a : On c s Y) (b : Beta X Y) : s.mem p ∧ Beta X (Z c p) := by
  rcases branch d h with t|⟨_,k,e,_⟩
  · exact t
  obtain ⟨_,m,u⟩ := a
  exact (k.2.1 ⟨_,m,e.symm.trans (b.trans u)⟩).elim

theorem idleUnique {i j} (l : Idle d i) (h : Idle d j) (e : Beta (d.arg i) (d.arg j)) : i = j := by
  rcases Nat.lt_trichotomy i j with k|k|k
  · exact (h.1 i k e.symm).elim
  · exact k
  · exact (l.1 j k e).elim

theorem tracks : Tracks c s (rows d) := by
  intro X Y p q u v e
  rcases branch d u with t|⟨i,l,w,m⟩
  · exact .inr ⟨t,pinned d v ⟨p,t⟩ e.symm⟩
  rcases branch d v with a|⟨j,h,z,n⟩
  · exact .inr ⟨pinned d u ⟨q,a⟩ e,a⟩
  cases idleUnique d l h (w.symm.trans (e.trans z))
  exact .inl (transE m (flipE n))

theorem supply : Supply c s (rows d) :=
  ⟨d.covers,gives d,fun X => by
    obtain ⟨i,e⟩ := d.enum X
    exact ⟨_,.inr ⟨i,by rw [e]; exact .refl,rfl⟩⟩,
    fun t => .inl ⟨rfl,t⟩,tracks d⟩

include d in
theorem forcedOn (h : Wants c s X) : On c s X := by
  obtain ⟨i,rfl⟩ := d.enum X
  rcases outcome d i with a | ⟨_,l,b,_⟩
  · exact ⟨_,a⟩
  obtain ⟨K,p,m,t,e⟩ := h
  exact (l.2.2 ⟨K,p,m,t,(Beta.app (.app .refl (.app .refl b.symm))
    (.app .refl b.symm)).trans (e.trans b)⟩).elim

include d in
theorem pinnedCall (a : ∃ p, s.mem p ∧ target c H p) :
    Beta (Call c H X) X ↔ ∃ p, s.mem p ∧ target c H p ∧ Beta X (Z c p) := by
  constructor
  · intro t
    obtain ⟨q,m,v⟩ := a
    obtain ⟨p,k,e⟩ := forcedOn d ⟨_,_,m,v,t⟩
    obtain ⟨u,w⟩ := both (gives d) ((supply d).pin k)
    exact ⟨p,k,(Beta.app (.app .refl (u.symm.trans (.app .refl e.symm)))
      (w.symm.trans (.app .refl e.symm))).trans (t.trans e),e⟩
  · rintro ⟨p,k,v,e⟩
    obtain ⟨u,w⟩ := both (gives d) ((supply d).pin k)
    exact (Beta.app (.app .refl ((Beta.app .refl e).trans u))
      ((Beta.app .refl e).trans w)).trans (v.trans e.symm)

end FrontierResearch.AnchorRows.Feedback
