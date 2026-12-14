import FrontierResearch.OrdinaryLimits.Main

/-! A bound on the number of answers at infinitely many common probes controls the entire sequence of actions. -/
namespace FrontierResearch.OrdinaryLimits.Width
open T Factor Slots SwapLabels Projection Histories FiniteInterpolation Thin Sequence
open Injective (box fst snd fstBox sndBox)
open OneContext.Local (Hit stable)
open RepresentedActions
open TestPair (Find Code lit first second both each)
open DeedBox.Missed (ClosedUnder)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C h g w x y t : Closed} {A : Closed → Prop} {n i j : Nat}
variable {G H U V : Closed → Closed} {q : Nat → Closed}

def Row (q : Nat → Closed) (i j : Nat) :=
  ∀ x : Closed, Beta (q i ·ₗ x) (q j ·ₗ x)

def Bound (q : Nat → Closed) (x : Closed) (n : Nat) :=
  ∀ f : Fin (n+1) → Nat, ∃ i j, i ≠ j ∧ Beta (q (f i) ·ₗ x) (q (f j) ·ₗ x)

theorem test (h g : Closed) : Histories.Search (fun x => Beta (h ·ₗ x) (g ·ₗ x)) := by
  obtain ⟨f,k,u⟩ := TestPair.eq (TestPair.app (lit h) first) (TestPair.app (lit g) first)
  exact ⟨fun x u => f (Data.D.p x (Data.syntaxOf g)) u,
    k.two (.pair (.left .input) (.fixed _)) (.right .input),fun x => u x g⟩

variable {z : Nat → Closed}

theorem detect (a : ZeroReturn.Sequence.Universal z) (q : Nat → Closed) (i j : Nat) :
    Late fun k => Beta (q i ·ₗ z k) (q j ·ₗ z k) → Row q i j := by
  by_cases e : Row q i j
  · exact ⟨0,fun _ _ _ => e⟩
  obtain ⟨x,m⟩ := Classical.not_forall.mp e
  obtain ⟨k,t⟩ := a.2.2 _ ⟨test (q i) (q j),x,fun _ d b =>
    m ((Beta.app .refl d.symm).trans (b.trans (.app .refl d)))⟩
  exact ⟨k,fun i d b => (t i d b).elim⟩

theorem reflect (a : ZeroReturn.Sequence.Universal z) (b : Often fun k => Bound q (z k) n)
    (f : Fin (n+1) → Nat) : ∃ i j, i ≠ j ∧ Row q (f i) (f j) := by
  let T := fun i j k => Beta (q (f i) ·ₗ z k) (q (f j) ·ₗ z k) → Row q (f i) (f j)
  let l := List.finRange (n+1)
  have m (i : Fin (n+1)) : Late (fun k => ∀ j ∈ l, T i j k) :=
    Thin.finite (T := T i) l (fun j _ => detect a q _ _)
  obtain ⟨k,e⟩ := Thin.finite (T := fun i k => ∀ j ∈ l, T i j k) l (fun i _ => m i)
  obtain ⟨r,d,p⟩ := b k
  obtain ⟨i,j,h,g⟩ := p f
  exact ⟨i,j,h,e _ d i (List.mem_finRange _) j (List.mem_finRange _) g⟩

theorem many (e : ∀ i, ¬ Often (Row q i)) (n k : Nat) :
    ∃ f : Fin n → Nat, (∀ i, k ≤ f i) ∧ ∀ i j, Row q (f i) (f j) → i = j := by
  induction n generalizing k with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨r,t⟩ := Classical.not_forall.mp (e k)
    obtain ⟨f,l,m⟩ := ih (r+k)
    refine ⟨Fin.cases k f,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact Nat.le_refl _
      | succ i => exact Nat.le_trans (by omega : k ≤ r+k) (l i)
    intro i j h
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact (t ⟨f j,Nat.le_trans (by omega : r ≤ r+k) (l j),h⟩).elim
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        exact (t ⟨f i,Nat.le_trans (by omega : r ≤ r+k) (l i),fun x => (h x).symm⟩).elim
      | succ j => exact congrArg Fin.succ (m i j h)

theorem repeatRow (a : ZeroReturn.Sequence.Universal z)
    (b : Often fun k => Bound q (z k) n) : ∃ i, Often (Row q i) := by
  apply Classical.byContradiction
  intro e
  obtain ⟨f,_,m⟩ := many (q := q) (fun i t => e ⟨i,t⟩) (n+1) 0
  obtain ⟨i,j,d,t⟩ := reflect a b f
  exact d (m i j t)


theorem retract (a : ZeroReturn.Sequence.Universal z)
    (b : Often fun k => Bound q (z k) n) (u : Runs C q) :
    ∃ i, Retracts C (q i) := by
  obtain ⟨i,t⟩ := repeatRow a b
  refine ⟨i,limit u _ ?_⟩
  intro x k
  obtain ⟨j,m,e⟩ := t k
  exact ⟨j,m,(e _).symm⟩

theorem settleRow (a : ZeroReturn.Sequence.Universal z)
    (b : Often fun k => Bound q (z k) n)
    (s : ∀ x, ∃ y, Late fun i => Beta (q i ·ₗ x) y) :
    ∃ i, Late (Row q i) := by
  obtain ⟨i,t⟩ := repeatRow a b
  refine ⟨i,?_⟩
  apply Classical.byContradiction
  intro e
  have o : Often fun j => ¬ Row q i j := by
    intro k
    apply Classical.byContradiction
    intro h
    exact e ⟨k,fun j m => Classical.byContradiction (fun v => h ⟨j,m,v⟩)⟩
  let f := fun k => Classical.choose (o k)
  have u (k : Nat) : k ≤ f k ∧ ¬ Row q i (f k) := Classical.choose_spec (o k)
  have d : Often fun k => Bound (fun j => q (f j)) (z k) n := by
    intro k
    obtain ⟨j,m,g⟩ := b k
    exact ⟨j,m,fun p => g (fun r => f (p r))⟩
  obtain ⟨p,v⟩ := repeatRow a d
  apply (u p).2
  intro x
  obtain ⟨_,k,g⟩ := s x
  obtain ⟨j,m,r⟩ := t k
  obtain ⟨l,c,w⟩ := v k
  exact ((r x).trans (g j m)).trans ((w x).trans (g _ (Nat.le_trans c (u _).1))).symm

theorem stableRow (a : ZeroReturn.Sequence.Universal z)
    (b : Often fun k => Bound q (z k) n) (s : Stable q) :
    ∃ i, Late (Row q i) := by
  obtain ⟨i,t⟩ := repeatRow a b
  apply settleRow a b
  intro x
  refine ⟨q i ·ₗ x,?_⟩
  have m : Histories.Search (fun h => Beta (h ·ₗ x) (q i ·ₗ x)) := by
    obtain ⟨f,k,l⟩ := TestPair.eq (TestPair.app first (lit x)) (lit (q i ·ₗ x))
    exact ⟨fun w r => f (Data.D.p w (Data.syntaxOf x)) r,
      k.two (.pair (.left .input) (.fixed _)) (.right .input),fun h => l h x⟩
  rcases s _ m with g | ⟨k,g⟩
  · exact g
  obtain ⟨j,u,p⟩ := t k
  exact (g j u (p x).symm).elim

theorem goodRun (r : Realizes n C) (a : ZeroReturn.Sequence.Universal z)
    (b : Often fun k => Bound q (z k) j) (s : Stable q) (u : Runs C q) :
    ∃ i, Retracts C (q i) ∧ FiniteInterpolation.Main.Represents q (after (q i)) ∧
      Exactly (Fixed (after (q i))) (n+1) := by
  obtain ⟨i,k,m⟩ := stableRow a b s
  have h : FiniteInterpolation.Main.Represents q (after (q i)) := by
    intro w l
    exact ⟨l+k,by omega,(afterApply _ _).trans
      ((Beta.app .refl (m _ (by omega) w).symm).trans (afterApply _ _).symm)⟩
  exact ⟨i,limit u _ (fun w l => ⟨l+k,by omega,(m _ (by omega) w).symm⟩),h,
    FiniteInterpolation.Main.exactCount r u h⟩


end FrontierResearch.OrdinaryLimits.Width
