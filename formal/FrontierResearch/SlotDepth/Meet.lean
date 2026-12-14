import FrontierResearch.SlotDepth.Frame

/-! Two complementary masks suffice. Finish just one side after
pulling the other side, so the second image can still have pending binders. -/
namespace FrontierResearch.SlotDepth.Meet
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes Slots FiniteIterates FiniteSections.Live Frame
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {m n p : T A} {x y : A}

theorem noHead (a : Intermediate m) : ¬ Head x m := by
  cases a with
  | slot s => exact Arches.noHead s
  | layer => intro h; cases h

theorem tail {u : T (Option A)} (a : Intermediate (lam u)) :
    ∃ v, u = var none ·ₗ v ∧ Intermediate v := by
  cases a with
  | slot s =>
    cases s with
    | layer h =>
      refine ⟨_,rfl,?_⟩
      rw [renAsSub]
      exact .slot (h.subst _)
  | layer h => exact ⟨_,rfl,h⟩

theorem raw {a b : T A} (l : Mask x m (enc a b)) (r : Mask y m n)
    (ne : x ≠ y) (s : Intermediate n) : Prefix m := by
  have k : ¬ Head x m := fun h => noHead s (visibleHead h r ne)
  have g : ¬ Head y m := fun h => Arches.noHead (.raw a b) (visibleHead h l ne.symm)
  cases s with
  | slot s =>
    obtain ⟨_,_,rfl⟩ := Arches.raw l r ne s
    exact .raw _ _
  | layer =>
    obtain ⟨_,_,rfl,_⟩ := Arches.takeApp l k
    obtain ⟨_,_,e,_⟩ := Arches.giveApp r g
    cases e

theorem binder {m' : T (Option A)} {a b : T (Option A)} (l : Mask (some x) m' (var none ·ₗ a))
    (r : Mask (some y) m' (var none ·ₗ b)) (ne : x ≠ y) :
    ∃ v, m' = var none ·ₗ v ∧ Mask (some x) v a ∧ Mask (some y) v b := by
  have d : some x ≠ some y := fun h => ne (Option.some.inj h)
  have p : ¬ Head (some x) m' := by
    intro k
    have u := visibleHead k r d
    cases u with | app h => cases h
  have q : ¬ Head (some y) m' := by
    intro k
    have u := visibleHead k l d.symm
    cases u with | app h => cases h
  obtain ⟨_,v,rfl,i,j⟩ := Arches.takeApp l p
  cases r with
  | hide h => exact (q h).elim
  | app _ k =>
    cases i with
    | hide h => exact (p (.app h)).elim
    | var => exact ⟨_,rfl,j,k⟩

theorem together (l : Mask x m n) (r : Mask y m p) (ne : x ≠ y)
    (a : Prefix n) (b : Intermediate p) : Prefix m := by
  induction a with
  | raw => exact raw l r ne b
  | layer _ ih =>
    cases l with
    | hide h => exact (noHead b (visibleHead h r ne)).elim
    | lam u =>
      cases r with
      | hide h => cases h
      | lam v =>
        obtain ⟨_,rfl,t⟩ := tail b
        obtain ⟨_,rfl,i,j⟩ := binder u v ne
        exact .layer (ih i j (fun h => ne (Option.some.inj h)) t)

theorem perpendicular (l : Mask x m n) (r : Mask y m p) (ne : x ≠ y)
    (a : Reaches n) (b : Reaches p) : Reaches m := by
  obtain ⟨_,u,h⟩ := b
  obtain ⟨_,t,w⟩ := r.pullRed u
  obtain ⟨_,d,v⟩ := push l t
  obtain ⟨_,k,z⟩ := a.move d.sound.symm
  obtain ⟨_,e,s⟩ := v.pullRed k
  obtain ⟨_,i,j⟩ := push w e
  exact ⟨_,t.trans e,together s j ne z (h.start.follows i)⟩

end FrontierResearch.SlotDepth.Meet
