import FrontierResearch.TwoClasses.Data

/-! Disjoint whole auxiliary ranges before any classifier hypotheses.
    After one return the last argument has a fixed beta-class. -/
namespace FrontierResearch.GeneralReturn.Isolation
open T Slots TwoClasses.Return TwoClasses.Range
open Injective (box boxCongr project)
local infixl:70 " ·ₗ " => T.app
variable {H G a b c d X Y : Closed} {i j : Nat}

theorem stableLast (l : Last H (step H (box a b)) X) :
    Beta (step H (box a b)) X := by
  rcases l with l | ⟨_,_,e,r⟩
  · exact l.sound
  exact (idempotent H a b).trans (e.trans r.sound)

/-- Even with different recursive operators, equality recovers the
    entire returned state, including the reversed field. -/
theorem cross (e : Beta (pairSlot H a b) (pairSlot G c d)) :
    Beta (step H (box a b)) (step G (box c d)) := by
  have k := (advance H (box a b)).sound.symm.trans (e.trans (advance G (box c d)).sound)
  obtain ⟨_,l,r⟩ := churchRosser.mp k
  obtain ⟨_,_,rfl,s⟩ := last l
  obtain ⟨_,_,t,u⟩ := last r
  obtain ⟨_,rfl⟩ := T.app.inj t
  exact (stableLast s).trans (stableLast u).symm

theorem crossReturn (e : Beta (pairSlot H a b) (pairSlot G c d)) :
    Beta (H ·ₗ showPair H a b) (G ·ₗ showPair G c d) ∧
    Beta (H ·ₗ showPair H b a) (G ·ₗ showPair G d c) :=
  project ((flipStep _ _ _).symm.trans ((cross e).trans (flipStep _ _ _)))

/-- The second field of the state contains a pair with a visible index. -/
def Stamp (i : Nat) (u : Closed) : Prop :=
  ∃ v w, Beta u (box v (box (witness i) w))

def Seen (i : Nat) (X : Closed) : Prop :=
  ∃ H a b, Beta X (showPair H a b) ∧ Stamp i (H ·ₗ showPair H a b)

theorem unique (l : Seen i X) (r : Seen j X) : i = j := by
  obtain ⟨H,a,b,e,_,_,p⟩ := l
  obtain ⟨G,c,d,f,_,_,q⟩ := r
  have u := crossReturn (H := H) (G := G) (a := a) (b := b) (c := c) (d := d)
    (recover (e.symm.trans f)).1
  exact witnessDistinct i j (project (project (p.symm.trans (u.1.trans q))).2).1

theorem eventually (X : Closed) :
    ∃ k : Nat, ∀ i : Nat, k ≤ i → ¬ Seen i X := by
  by_cases h : ∃ j, Seen j X
  · obtain ⟨j,t⟩ := h
    refine ⟨j+1,fun i hi u => ?_⟩
    have := unique t u
    omega
  exact ⟨0,fun i _ p => h ⟨i,p⟩⟩

theorem avoid (xs : List Closed) :
    ∃ k : Nat, ∀ i : Nat, k ≤ i → ∀ X ∈ xs, ¬ Seen i X := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨j,t⟩ := eventually x
    obtain ⟨k,s⟩ := ih
    refine ⟨max j k,fun i hi X h => ?_⟩
    rcases List.mem_cons.mp h with rfl | p
    · exact t i (by omega)
    exact s i (by omega) X p

theorem noAbstraction {w : T (Option Empty)} :
    ¬ Beta (pairSlot H a b) (lam w) := by
  intro e
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨_,_,rfl,_⟩ := last l
  obtain ⟨_,d,_⟩ := Shorten.binder r
  cases d

theorem noId (i : Nat) (x : Closed) : ¬ Seen i (enc ident x) := by
  rintro ⟨_,_,_,e,_⟩
  exact noAbstraction (recover e.symm).1

theorem crossIff :
    Beta (pairSlot H a b) (pairSlot H c d) ↔
      Beta (H ·ₗ showPair H a b) (H ·ₗ showPair H c d) ∧
      Beta (H ·ₗ showPair H b a) (H ·ₗ showPair H d c) := by
  refine ⟨crossReturn,fun ⟨l,r⟩ => ?_⟩
  exact (returnSlot _ _ _).trans ((Beta.app .refl (boxCongr l r)).trans
    (returnSlot _ _ _).symm)

end FrontierResearch.GeneralReturn.Isolation
