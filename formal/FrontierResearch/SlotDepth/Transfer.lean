import FrontierResearch.SlotDepth.Ground

/-! For two fixed points under a collision, preservation of genuine
slots in every observation is equivalent to preservation of erasure. -/
namespace FrontierResearch.SlotDepth.Transfer
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes Slots FiniteIterates FiniteSections.Live Frame Erase
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Carry (Has)
variable {c : T Unit}

def Transfers (X Y : Closed) :=
  ∀ c : T Unit, Has (useAt c X) → Has (useAt c Y)

def check (v : T Bool) : T Unit :=
  add (enc (sub (fill (var (some ())) (var none)) v) I)

def value (v : T Bool) (X : Closed) : T (Option Empty) :=
  sub (fill (closedIn X) (var none)) v

theorem reading (v : T Bool) (X : Closed) :
    useAt (check v) X = add (enc (value v X) I) := by
  unfold useAt check add value
  have e : ren some X = closedIn X := by
    have z := OpenProbe.Action.closedRen X (some : Empty → Option Empty)
    rw [closedSelf] at z
    exact z
  rw [sub,sub,encSub,subFill,sub,sub,up,up,e]
  rfl

theorem rename (v : T Bool) (X : Closed) :
    ren (fun _ => (none : Option Empty)) (sample v X) = value v X := by
  unfold sample value
  rw [renAsSub,subFill,closedSub]
  rfl

theorem detects (v : T Bool) (X : Closed) :
    Has (useAt (check v) X) ↔ ClosedValue (sample v X) := by
  rw [reading,← Ground.closed,Ground.layer,Ground.fields,← rename]
  exact ⟨fun h => reflect h.1,fun h => ⟨h.rename _,I,.refl⟩⟩

theorem necessary (a : Transfers X Y) : Preserves X Y :=
  fun v b => (detects v _).mp (a _ ((detects v _).mpr b))

theorem sufficient (e : Beta (sol F i) (sol F j)) (ne : i ≠ j)
    (x : Fixed F X) (y : Fixed F Y) (d : Preserves X Y) : Transfers X Y := by
  intro c p
  obtain ⟨_,q⟩ := Collision.collision e ne (periodDeep ⟨0,x⟩) (ofSlot p)
  exact Ground.fixed d x y q p

theorem iffErasure (a : ¬ Infinite F) (x : Fixed F X) (y : Fixed F Y) :
    Transfers X Y ↔ Preserves X Y := by
  refine ⟨necessary,?_⟩
  intro d c p
  obtain ⟨_,q⟩ := Collision.uniform a (periodDeep ⟨0,x⟩) (ofSlot p)
  exact Ground.fixed d x y q p

theorem positive (d : Preserves X Y) (x : Fixed F X) (y : Fixed F Y)
    (p : Has (useAt c X)) (q : ¬ Has (useAt c Y)) :
    ∀ i j, Beta (sol F i) (sol F j) → i = j :=
  fun _ _ e => Classical.byContradiction fun ne => q (sufficient e ne x y d c p)

theorem alternative (x : Fixed F X) (y : Fixed F Y)
    (p : Has (useAt c X)) (q : ¬ Has (useAt c Y)) :
    Infinite F ∨ ∃ v, ClosedValue (sample v X) ∧ ¬ ClosedValue (sample v Y) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro a
  apply Classical.byContradiction
  intro h
  exact q (((iffErasure a x y).mpr (fun v d => Classical.byContradiction
    (fun u => h ⟨v,d,u⟩))) _ p)

theorem least (d : deep F Y) (i : Nat) : Transfers (sol F i) Y := by
  intro c e
  obtain ⟨_,k⟩ := Carry.cut e
  exact Carry.atDeep k d

theorem minimum (F : Closed) (v : T Bool) :
    (∃ i, ClosedValue (sample v (sol F i))) ↔
      ∀ Y, deep F Y → ClosedValue (sample v Y) := by
  constructor
  · rintro ⟨i,h⟩ Y d
    exact necessary (least d i) v h
  exact fun g => ⟨0,g _ (fun k => ⟨_,fixedIter (solFixed F 0) k⟩)⟩

theorem missed (p : Has (useAt c X)) (d : deep F Y) (b : ¬ Has (useAt c Y)) :
    ∀ i, ¬ Beta (sol F i) X := by
  intro i e
  exact b (least d i c (p.move (FiniteSections.Tag.cong _ e)))

theorem disagreement (r : ¬ Infinite F) (x : Fixed F X) (y : Fixed F Y)
    (p : Has (useAt c X)) (q : ¬ Has (useAt c Y)) :
    ∃ v, ClosedValue (sample v X) ∧ ¬ ClosedValue (sample v Y) ∧
      ∀ i, ¬ ClosedValue (sample v (sol F i)) := by
  obtain f|⟨v,a,b⟩ := alternative x y p q
  · exact (r f).elim
  exact ⟨v,a,b,fun i h => b ((minimum F v).mp ⟨i,h⟩ _ (fun k => ⟨_,fixedIter y k⟩))⟩
end FrontierResearch.SlotDepth.Transfer
