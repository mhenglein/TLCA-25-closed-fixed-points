import FrontierResearch.VisibleRecursion.Generation

/-! Starting on the diagonal, the pair map returns to the diagonal
    after two steps. Every fixed input is a diagonal pair up to β. -/
namespace FrontierResearch.VisibleRecursion.Dilation
open T BohmView BohmSeed Bohm Directed.Budget Time
open Injective (it itSub itAdd itCongr box fst snd subBox boxCongr fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F G S X Y Z H : Closed} {v : View Empty} {i j k n p h : Nat}

variable {A : Type}

def diag (x : T A) := box x x
def double (F : Closed) :=
  lam (box (snd (var none)) (ren some F ·ₗ fst (var none)))

theorem action (F x : Closed) :
    Red (double F ·ₗ x) (box (snd x) (F ·ₗ fst x)) := by
  apply Red.trans Generator.fire
  rw [subBox,sub,cancel]
  exact .refl

theorem leftRed (x y : Closed) : Red (fst (box x y)) x := by
  apply Red.trans Generator.fire
  rw [sub,sub,cancel,cancel]
  apply Red.trans (.app Generator.fire .refl)
  simp only [sub,up,plug]
  apply Red.trans Generator.fire
  rw [cancel]
  exact .refl

theorem rightRed (x y : Closed) : Red (snd (box x y)) y := by
  apply Red.trans Generator.fire
  rw [sub,sub,cancel,cancel]
  apply Red.trans (.app Generator.fire .refl)
  apply Red.trans Generator.fire
  exact .refl

theorem pairRed (F x y : Closed) :
    Red (double F ·ₗ box x y) (box y (F ·ₗ x)) :=
  (action _ _).trans (.lam (.app (.app .refl (Generator.renameRed (rightRed x y) some))
    (Generator.renameRed (.app .refl (leftRed x y)) some)))

theorem even (F X : Closed) (k : Nat) :
    Red (it (double F) (2*k) (diag X)) (diag (it F k X)) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    rw [Nat.mul_succ]
    exact (Red.app .refl ((Red.app .refl ih).trans
      (pairRed _ _ _))).trans (pairRed _ _ _)

theorem reflect (a : Fixed (double F) X) :
    Fixed F (fst X) ∧ Beta (diag (fst X)) X := by
  have d := (action F X).sound.symm.trans a
  have l := (Beta.app d.symm .refl).trans (fstBox _ _)
  have r := (Beta.app d.symm .refl).trans (sndBox _ _)
  have f := l.trans r
  exact ⟨f.symm,(boxCongr l f).trans d⟩

theorem infinite (u : Infinite (double F)) : Infinite F := by
  obtain ⟨s,a,b⟩ := u
  refine ⟨fun i => fst (s i),fun i => (reflect (a i)).1,?_⟩
  intro i j e
  exact b i j ((reflect (a i)).2.symm.trans ((boxCongr e e).trans (reflect (a j)).2))


def Axes (F X : Closed) : Prop :=
  ∃ b, ∀ n : Nat, b ≤ n → ∃ t : T Bool, ∀ u : Closed,
    Beta (sub (fill u X) t) (it F n u) ∧ Beta (sub (fill X u) t) (it F n u)

def Slow (F X : Closed) (h : Nat) : Prop :=
  ∃ b, ∀ (H : Closed) (v : View Empty) (p k : Nat),
    Within p (H ·ₗ X) v → p+b ≤ h*k → ∀ u : Closed, Within (p+b) (H ·ₗ it F k u) v

def Anchor (F X : Closed) (h : Nat) : Prop := Fixed F X ∧ Axes F X ∧ Slow F X h

theorem start (a : ¬ Infinite F) : ∃ X, Anchor F X 1 := by
  have d : ∃ i j, Beta (Probes.sol F i) (Probes.sol F j) ∧ i ≠ j := by
    apply Classical.byContradiction
    intro bad
    apply a
    refine ⟨Probes.sol F,Probes.solFixed F,?_⟩
    intro i j e
    apply Classical.byContradiction
    intro ne
    exact bad ⟨i,j,e,ne⟩
  obtain ⟨i,j,e,ne⟩ := d
  refine ⟨_,Probes.solFixed F i,?_,?_⟩
  · obtain ⟨k,w⟩ := Probes.axes e ne
    refine ⟨k+1,?_⟩
    rintro (_|n) g
    · omega
    obtain ⟨t,l⟩ := w n (by omega)
    exact ⟨t,fun x => ⟨(betaFill .refl e t).trans (l x).1,(l x).2⟩⟩
  · refine ⟨1,?_⟩
    rintro H v p (_|k) t g u
    · omega
    exact extend (Generation.approximate i t (by omega) u) (by omega)

def raised (t : T Bool) : T Bool :=
  fst (sub (fill (diag (var false)) (diag (var true))) t)

theorem raisedSub (t : T Bool) (x y : Closed) :
    sub (fill x y) (raised t) = fst (sub (fill (diag x) (diag y)) t) := by
  rw [raised,fst,sub,subFill,diag,diag,subBox,subBox]
  rfl

theorem descend (a : Fixed (double F) X) (c : Axes (double F) X) :
    Axes F (fst X) := by
  obtain ⟨b,w⟩ := c
  refine ⟨b,fun n g => ?_⟩
  obtain ⟨t,r⟩ := w (2*n) (by omega)
  refine ⟨raised t,fun u => ?_⟩
  rw [raisedSub,raisedSub]
  have z := (reflect a).2
  have q := (Beta.app (even F u n).sound .refl).trans (fstBox (it F n u) (it F n u))
  exact ⟨(Beta.app ((betaFill .refl z t).trans (r (diag u)).1) .refl).trans q,
    (Beta.app ((betaFill z .refl t).trans (r (diag u)).2) .refl).trans q⟩

def watch (H : Closed) : Closed := lam (ren some H ·ₗ fst (var none))

theorem watchStep (H X : Closed) : Par (watch H ·ₗ X) (H ·ₗ fst X) := by
  have e : sub (plug X) (ren some H ·ₗ fst (var none)) = H ·ₗ fst X := by
    rw [sub,cancel]; rfl
  exact e ▸ (Par.root (.refl _) (.refl _))

theorem slower (a : Slow (double F) X h) : Slow F (fst X) (h*2) := by
  obtain ⟨b,w⟩ := a
  refine ⟨1+b,?_⟩
  intro H v p k u d x
  rw [← Nat.add_assoc,Nat.mul_assoc] at d
  have z := w (watch H) v (p+1) (2*k) (prepend u (.more (watchStep H X) .done)) d (diag x)
  rw [← Nat.add_assoc]
  apply faster z
  exact (Red.step (watchStep _ _) .refl).trans
    (.app .refl ((Red.app (even F x k) .refl).trans (leftRed _ _)))

theorem scale (a : ¬ Infinite F) (k : Nat) : ∃ X, Anchor F X (2^k) := by
  induction k generalizing F with
  | zero => exact start a
  | succ k ih =>
    obtain ⟨X,u,w,d⟩ := ih (F := double F) (fun e => a (infinite e))
    exact ⟨_,(reflect u).1,descend u w,slower d⟩

theorem arbitrary (a : ¬ Infinite F) (h : Nat) : ∃ X, Anchor F X h := by
  obtain ⟨X,u,w,b,g⟩ := scale a h
  refine ⟨X,u,w,b,fun H v p k t d => g H v p k t ?_⟩
  exact Nat.le_trans d (Nat.mul_le_mul_right k (Nat.le_of_lt (Nat.lt_two_pow_self)))

end FrontierResearch.VisibleRecursion.Dilation
