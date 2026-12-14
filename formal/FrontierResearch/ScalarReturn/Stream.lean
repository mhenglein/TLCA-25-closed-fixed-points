import FrontierResearch.RawChange.Single

/-! A single equation between streams. Separate the finite stop, the infinite read and the protection of normal terms. -/
namespace FrontierResearch.ScalarReturn.Stream
open T Factor Slots Projection SwapLabels RawChange RawChange.Ground RawChange.Colors
open RawChange.Patterns RawChange.Single PairedReturn.Marks PairedReturn.Read
local infixl:70 " ·ₗ " => T.app

abbrev Principal (x y : Closed) := Gen (Equation x y)

/-- Allow changes of open cells, in particular under the address binder.
    The shared middle term need only be a match on each side. -/
def Edit (x y : Closed) := ∃ u, Match x u ∧ Match y u
abbrev Wide := Gen Edit

variable {x y z a b : Closed} {r : Rel} {i n : Nat}
  {l h v w : Nat → Closed}

theorem close (e : Beta x y) (g : Principal x y a b) : Beta a b := by
  refine least betaTheory ?_ g
  rintro _ _ ⟨rfl,rfl⟩
  exact e

theorem insert (x y : Closed) : Principal x y x y := .add ⟨rfl,rfl⟩

theorem change (t : Theory r) (g : r x y) (h : Principal x y a b) : r a b := by
  refine least t ?_ h
  rintro _ _ ⟨rfl,rfl⟩
  exact g

theorem observe (h : Match x y) (k : Closed) (e : Beta (k ·ₗ x) (witness i)) :
    Beta (k ·ₗ y) (witness i) := by
  have m : Meet (k ·ₗ x) (k ·ₗ y) := ⟨_,_,.refl,.refl,.ap (.refl _) h⟩
  exact witnessMeet (m.left e)

theorem tests (g : Wide x y) : Tests x y := by
  refine least testsTheory ?_ g
  rintro _ _ ⟨u,a,b⟩ k i
  exact ⟨fun e => observe b.symm k (observe a k e),
    fun e => observe a.symm k (observe b k e)⟩

theorem normal (h : Wide x (witness i)) : Beta x (witness i) := by
  have e (t : Closed) : Beta (ident ·ₗ t) t := Beta.root
  exact (e x).symm.trans ((tests h ident i).mpr (e _))

theorem producer (u v s t : T (Option Empty)) :
    Edit (lam (enc u v)) (lam (enc s t)) :=
  ⟨lam (enc I I),
    .abs (.mark (.raw _ _) (.raw _ _) (.inr ⟨rfl,rfl⟩)),
    .abs (.mark (.raw _ _) (.raw _ _) (.inr ⟨rfl,rfl⟩))⟩

theorem bounded (k : Closed) (e : Edit x y) (u : Beta (k ·ₗ x) a)
    (d : Beta (k ·ₗ y) b) {p q : Closed} (h : Principal a b p q) : Wide p q :=
  change (generated _) (along (generated _) (context (generated _) k (.add e)) u d) h

def Cell (l v : Nat → Closed) (i : Nat) :=
  Beta (l i) (Injective.box (v i) (l (i+1)))

theorem one (t : Theory r) (e : r (l i) (h i)) (c : Cell l v i) (d : Cell h w i) :
    r (v i) (w i) ∧ r (l (i+1)) (h (i+1)) := by
  have b := along t e c d
  exact ⟨along t (t.apply b (hold t K)) (Injective.fstBox _ _) (Injective.fstBox _ _),
    along t (t.apply b (hold t (const I))) (Injective.sndBox _ _) (Injective.sndBox _ _)⟩

theorem read (c : ∀ j, Cell l v j) (d : ∀ j, Cell h w j) (i : Nat) :
    Principal (l 0) (h 0) (v i) (w i) := by
  have tails (j : Nat) : Principal (l 0) (h 0) (l j) (h j) := by
    induction j with
    | zero => exact insert _ _
    | succ j ih => exact (one (generated _) ih (c j) (d j)).2
  exact (one (generated _) (tails i) (c i) (d i)).1

theorem stop (c : ∀ j < n, Cell l v j) (d : ∀ j < n, Cell h w j)
    (tail : Beta (l n) (h n)) (same : ∀ j < n, Beta (v j) (w j)) :
    Beta (l 0) (h 0) := by
  induction n with
  | zero => exact tail
  | succ j ih =>
    apply ih (fun i g => c i (by omega)) (fun i g => d i (by omega)) _ (fun i g => same i (by omega))
    exact (c j (by omega)).trans ((Injective.boxCongr (same j (by omega)) tail).trans
      (d j (by omega)).symm)

end FrontierResearch.ScalarReturn.Stream
