import FrontierResearch.OpenLabels.Wait
import FrontierResearch.FiniteIterates

/-! Closed zero subterms in a cleaned mark, and the converse exclusion
    needed when a selected argument is allowed to finish. -/
namespace FrontierResearch.OpenLabels.Parts
open T Factor Generator Slots Bohm BohmSeed Wait
local infixl:70 " ·ₗ " => T.app
variable {A : Type} {X Y Z F t z a b : Closed} {n : Nat → Closed} {i j : Nat}

theorem appPart (h : Part X (Y ·ₗ Z)) : X = Y ·ₗ Z ∨ Part X Y ∨ Part X Z := by
  generalize e : Y ·ₗ Z = k at h
  cases h with
  | here =>
    exact .inl (closedSelf X).symm
  | left f => cases e; exact .inr (.inl f)
  | right f => cases e; exact .inr (.inr f)
  | under => cases e

theorem lamPart {m : T (Option Empty)} (h : Part X (lam m)) :
    X = lam m ∨ Part X m := by
  generalize e : lam m = k at h
  cases h with
  | here =>
    exact .inl (closedSelf X).symm
  | under f => cases e; exact .inr f
  | _ => cases e

theorem normalPart {m : T A} (h : Part X m) (q : normal m = true) : normal X = true := by
  induction h with
  | here => rwa [closedIn,normalRen] at q
  | under _ ih => exact ih q
  | left _ ih => exact ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp q).1).2
  | right _ ih => exact ih (Bool.and_eq_true_iff.mp q).2

theorem closedHead {X : Closed} (h : normal X = true) : absHead X = true := by
  cases X with
  | var x => nomatch x
  | lam => rfl
  | app f a =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
    have ef : absHead f = true := closedHead v
    rw [ef] at u
    cases u
termination_by X

theorem nonnormal (h : Zero X) : normal X ≠ true := by
  intro q
  have p := closedHead q
  cases X with
  | lam => exact h _ .refl
  | _ => cases p

theorem controllerPart (q : normal X ≠ true) (a : normal t = true)
    (b : normal z = true) (h : Part X (state F t ·ₗ z)) :
    X = state F t ·ₗ z ∨ X = state F t ∨ X = driver ·ₗ driver := by
  rcases appPart h with e | s | r
  · exact .inl e
  · rcases appPart s with e | k | r
    · exact .inr (.inl e)
    · rcases appPart k with e | d | d
      · exact .inr (.inr e)
      · exact (q (normalPart d rfl)).elim
      · exact (q (normalPart d rfl)).elim
    · exact (q (normalPart r (fresh _ _ a))).elim
  · exact (q (normalPart r b)).elim

theorem noCore (a : normal t = true) (b : normal z = true) :
    ¬ Part (w ·ₗ w) (state F t ·ₗ z) := by
  intro h
  rcases controllerPart (by decide) a b h with e | e | e <;> cases e

theorem hasCore {m x y : T A} (h : Shape x y m) : Part (w ·ₗ w) m := by
  induction h with
  | raw => exact .left (.left .here)
  | both _ _ _ ih => exact .left (.left (.under (.under (.under (.right (partRen ih some))))))
  | one _ _ ih => exact .left (.under (.under (.right (partRen ih some))))
  | layer _ ih => exact .under (.right (partRen ih some))

theorem erase (c : Continues F n) (b : normal z = true)
    (r : Red (state F (n i) ·ₗ z) X) :
    ∃ Y, Red X Y ∧ ¬ Part (w ·ₗ w) Y := by
  obtain ⟨_,u⟩ := slotCofinal c b r
  exact ⟨_,u,noCore (c.normalStep _) b⟩

theorem controllerZero (c : Continues F n) (b : normal z = true)
    (h : Zero X) (q : Part X (state F (n i) ·ₗ z)) :
    Beta X (state F (n 0) ·ₗ z) ∨ Beta X (state F (n 0)) := by
  have eq : Beta (state F (n i)) (state F (n 0)) := by
    clear q
    induction i with
    | zero => exact .refl
    | succ i ih => exact (nextState c i).sound.symm.trans ih
  rcases controllerPart (nonnormal h) (c.normalStep _) b q with rfl | rfl | rfl
  · exact .inl (.app eq .refl)
  · exact .inr eq
  · exact (h _ fire).elim

theorem rawPart (h : Zero X) (q : Part X (enc Y Z)) : Part X Y ∨ Part X Z := by
  rcases appPart q with rfl | l | r
  · exact (h _ (unroll _ _)).elim
  · rcases appPart l with rfl | k | r
    · exact (h _ ((Red.app fire .refl).trans fire)).elim
    · rcases appPart k with rfl | d | d
      · exact (h _ fire).elim
      · exact (nonnormal h (normalPart d rfl)).elim
      · exact (nonnormal h (normalPart d rfl)).elim
    · exact .inl r
  · exact .inr r

theorem innerPart (h : Zero X) (q : Part X (wrap Y)) : Part X Y := by
  rcases lamPart q with rfl | l
  · exact (h _ .refl).elim
  have j := FiniteIterates.partSub l (plug (const I))
  rw [sub,cancel] at j
  rcases appPart j with rfl | d | v
  · exact (h _ fire).elim
  · exact (nonnormal h (normalPart d rfl)).elim
  · exact v

def layers : Nat → Closed → Closed
  | 0, x => x
  | k+1, x => wrap (layers k x)

theorem cleanZero (c : Continues F n) (l : normal a = true) (r : normal b = true)
    (k : Nat) (h : Zero X)
    (q : Part X (layers k (enc (state F (n i) ·ₗ a) (state F (n j) ·ₗ b)))) :
    Beta X (state F (n 0)) ∨ Beta X (state F (n 0) ·ₗ a) ∨
      Beta X (state F (n 0) ·ₗ b) := by
  induction k with
  | zero =>
    rcases rawPart h q with e | e
    · rcases controllerZero c l h e with d | d
      · exact .inr (.inl d)
      · exact .inl d
    · rcases controllerZero c r h e with d | d
      · exact .inr (.inr d)
      · exact .inl d
  | succ _ ih => exact ih (innerPart h q)

end FrontierResearch.OpenLabels.Parts
