import FrontierResearch.ChoiceOrbits.Bridge
import FrontierResearch.ChoiceOrbits.Criterion

/-! Each row may use a different operator. A finite proof needs
    only finitely many of the proposed equations. -/
namespace FrontierResearch.ChoiceOrbits.Rows
open T Histories Equations RawChange.Ground ChoiceOrbits.Stream Bridge EquationStreams
open Injective (it itCongr box fst snd fstBox sndBox subBox boxCongr Periodic periodicCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F G A B X Y a b x y u v : Closed} {P : TailAssignments.Test} {s : Nat → Closed}

open TailAssignments (Table suffix)
variable {t w : Nat → Closed} {z : Table} {r : Rel} {n i j : Nat}

def Cycle (F : Closed) (t : Nat → Closed) := Back F t ∧ ∀ j, Periodic F (t j)

theorem oneRow (g : Back roll s) (c : Cycle F w) :
    ∃ t, Periodic (StreamGap.step F) t ∧
      ∀ j, Extend (s 0 ·ₗ F) t (read (s j) ·ₗ F) (w j) := by
  obtain ⟨t,p,u⟩ := PeriodicRows.pack (c.2 0)
  have aux (k : Nat) : ∃ v, Periodic (StreamGap.step F) v ∧
      Extend (s 0 ·ₗ F) t (s k ·ₗ F) v ∧ Beta (fst v) (w k) := by
    induction k with
    | zero => exact ⟨t,p,.add ⟨rfl,rfl⟩,u⟩
    | succ k ih =>
      obtain ⟨v,h,e,m⟩ := ih
      obtain ⟨q,b,d⟩ := PeriodicRows.previous h
      have l : Extend (s 0 ·ₗ F) t (StreamGap.step F ·ₗ (s (k+1) ·ₗ F)) (StreamGap.step F ·ₗ q) :=
        .chain (.base (store g F k)) (.chain e (.base d.symm))
      have tail (x : Closed) : Beta (snd (StreamGap.step F ·ₗ x)) x :=
        (Beta.app (StreamGap.run _ _) .refl).trans (sndBox _ _)
      have ph : Periodic F (fst q) := by
        obtain ⟨i,y⟩ := b
        exact ⟨i,(PeriodicRows.firstIter F q _).symm.trans (.app y .refl)⟩
      refine ⟨q,b,along (generated _) (.apply l (.base .refl)) (tail _) (tail _),
        Injective.cancelPeriodic ph (c.2 (k+1)) ?_⟩
      exact (PeriodicRows.firstIter F q 1).symm.trans
        ((Beta.app d .refl).trans (m.trans (c.1 k).symm))
  refine ⟨t,p,fun j => ?_⟩
  obtain ⟨_,_,e,m⟩ := aux j
  exact along (generated _) (.apply e (.base .refl)) (applyRead _ _).symm m

/-- One operator per row. All operators and targets are chosen
    after the array of programs is fixed. -/
def assign (z : Table) (f : Nat → Closed) (w : Table) : Rel :=
  fun a b => ∃ i j, a = z i j ·ₗ f i ∧ b = w i j

def programs (z : Table) : Table := fun i j => read (z i j)

def Safe (z : Table) (r : Rel) :=
  ∀ (f : Nat → Closed) (w : Table), (∀ i, Cycle (f i) (w i)) →
    ∀ a b, r a b → ¬ Gen (assign z f w) a b

theorem block (g : ∀ i, Back roll (z i)) (k : Nat) {f : Nat → Closed} {w : Table}
    (c : ∀ i, Cycle (f i) (w i)) (e : Gen (assign (suffix (programs z) k) f w) a b) :
    ∃ (n : Nat) (d : Nat → Data.D), (∀ i, book.check (d i) = Data.D.z) ∧
      Extend (fill ident n (Criterion.starts book z k d)) (fill ident n (fun i => book.target (d i))) a b := by
  let h := fun i => oneRow (g (k+i)) (c i)
  let l := fun i => cover (Classical.choose_spec (h i)).1
  let d := fun i => Classical.choose (l i)
  let v := fun i => Classical.choose_spec (l i)
  let req := fun i (r : Rel) => r (Criterion.starts book z k d i) (book.target (d i))
  have get : ∀ x y, assign (suffix (programs z) k) f w x y →
      ∃ i, ∀ r : Rel, Theory r → req i r → r x y := by
    rintro _ _ ⟨i,j,rfl,rfl⟩
    refine ⟨i,?_⟩
    intro r l m
    refine least l ?_ ((Classical.choose_spec (h i)).2 j)
    rintro _ _ ⟨rfl,rfl⟩
    exact along l m ((v i).2.1 _) (v i).2.2
  obtain ⟨n,u⟩ := finiteUse e req get
  refine ⟨n,d,fun i => (v i).1,u _ (generated _) ?_⟩
  intro i l
  exact along (generated _) (under (generated _) (.add ⟨rfl,rfl⟩) i)
    (reads ident (Criterion.starts book z k d) l) (reads ident (fun i => book.target (d i)) l)

def Works (z : Table) :=
  (∀ i j, Beta (Choices.call (z i j)) (Choices.fresh ·ₗ Choices.call (z i (j+1)))) ∧
  (∀ i j, DuplicationGroups.Unary.Productive (Choices.call (z i j))) ∧
  (∀ i F, Back F (fun j => z i j ·ₗ F))

theorem family (R : Nat → Rel) (d : ∀ k, Detects (R k)) :
    ∃ y : Table, Works y ∧ ∀ k, Safe (suffix y k) (R k) := by
  obtain ⟨z,g,h⟩ := Criterion.suffice deep R d
  refine ⟨programs z,⟨fun i => unfolding (g i),fun i => productive (g i),
    fun i => heads (g i)⟩,?_⟩
  intro k f w p a b m e
  obtain ⟨n,t,r,v⟩ := block g k p e
  exact h k n t (fun i _ => r i) a b m v

/-- Discarding more initial rows does not jeopardize a requirement. -/
theorem later {n k : Nat} (le : k ≤ n) (h : Safe (suffix z k) r) :
    Safe (suffix z n) r := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  intro f w c a b u e
  apply h (fun i => f (i-d)) (fun i => w (i-d)) (fun i => c (i-d)) a b u
  refine least (generated _) ?_ e
  rintro _ _ ⟨i,j,rfl,rfl⟩
  exact .add ⟨d+i,j,by simp only [suffix,Nat.add_assoc,Nat.add_sub_cancel_left],
    by simp only [Nat.add_sub_cancel_left]⟩

def Cutoff (z : Table) :=
  ∀ a b n, TailAssignments.cutoff a b ≤ n →
    ∀ (f : Nat → Closed) (w : Table), (∀ i, Cycle (f i) (w i)) →
    Gen (assign (suffix z n) f w) a b → Beta a b

theorem together (h : Detects r) : ∃ z, Works z ∧ Safe z r ∧ Cutoff z := by
  let tests : Nat → Rel := fun k => if k = 0 then r else TailAssignments.atCode k
  have d (k) : Detects (tests k) := by
    unfold tests
    split
    · exact h
    · exact TailAssignments.detectCode k
  obtain ⟨z,g,m⟩ := family tests d
  refine ⟨z,g,?_,?_⟩
  · have h₀ : suffix z 0 = z := by funext i; simp only [suffix,Nat.zero_add]
    simpa only [tests,if_pos,h₀] using m 0
  intro a b n le f w c e
  apply Classical.byContradiction
  intro ne
  have p : tests (TailAssignments.cutoff a b) a b := by
    rw [show tests (TailAssignments.cutoff a b) =
      TailAssignments.atCode (TailAssignments.cutoff a b) from if_neg (Nat.succ_ne_zero _)]
    exact ⟨rfl,ne⟩
  exact later le (m _) f w c a b p e

end FrontierResearch.ChoiceOrbits.Rows
