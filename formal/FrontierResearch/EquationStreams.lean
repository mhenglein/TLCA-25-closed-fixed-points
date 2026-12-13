import FrontierResearch.Equations

/-! Simultaneous assignments and fixed points relative to one equation.
    Throughout, Fixed and Beta keep their original meanings. -/
namespace FrontierResearch.EquationStreams
open T Equations RawChange.Ground
open Injective (box fst snd fstBox sndBox subBox it)
local infixl:70 " ·ₗ " => T.app
variable {F A B Z x y a b : Closed}

def coord : Nat → Closed → Closed
  | 0, s => fst s
  | i+1, s => coord i (snd s)

theorem under {r : Rel} (k : Theory r) (e : r x y) (i : Nat) :
    r (coord i x) (coord i y) := by
  induction i generalizing x y with
  | zero => exact k.apply e (hold k _)
  | succ i ih => exact ih (x := snd x) (y := snd y) (k.apply e (hold k _))

def fill (tail : Closed) : Nat → (Nat → Closed) → Closed
  | 0, _ => tail
  | n+1, w => box (w 0) (fill tail n (fun i => w (i+1)))

theorem reads (t : Closed) (w : Nat → Closed) {i n : Nat} (h : i < n) :
    Beta (coord i (fill t n w)) (w i) := by
  induction n generalizing i w with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    cases i with
    | zero => exact fstBox _ _
    | succ i =>
      exact (under betaTheory (sndBox _ _) i).trans (ih (fun j => w (j+1)) (Nat.lt_of_succ_lt_succ h))

def assign (Z : Closed) (w : Nat → Closed) (a b : Closed) :=
  ∃ i, a = coord i Z ∧ b = w i

/-- Each extra hypothesis follows from a requirement with a finite index.
    Only finitely many such indices enter a given derivation. -/
theorem finiteUse {g : Rel} (e : Gen g a b) (P : Nat → Rel → Prop)
    (gives : ∀ a b, g a b → ∃ i, ∀ r : Rel, Theory r → P i r → r a b) :
    ∃ n, ∀ r : Rel, Theory r → (∀ i, i < n → P i r) → r a b := by
  induction e with
  | base h => exact ⟨0, fun _ k _ => k.base h⟩
  | add h =>
    obtain ⟨i,v⟩ := gives _ _ h
    exact ⟨i+1, fun r k u => v r k (u _ (Nat.lt_succ_self _))⟩
  | flip _ ih =>
    obtain ⟨i,h⟩ := ih
    exact ⟨i, fun r k u => k.flip (h r k u)⟩
  | chain _ _ ih jh =>
    obtain ⟨i,h⟩ := ih
    obtain ⟨j,l⟩ := jh
    exact ⟨max i j, fun r k u => k.chain
      (h r k (fun m v => u m (Nat.lt_of_lt_of_le v (Nat.le_max_left _ _))))
      (l r k (fun m v => u m (Nat.lt_of_lt_of_le v (Nat.le_max_right _ _))))⟩
  | apply _ _ ih jh =>
    obtain ⟨i,h⟩ := ih
    obtain ⟨j,l⟩ := jh
    exact ⟨max i j, fun r k u => k.apply
      (h r k (fun m v => u m (Nat.lt_of_lt_of_le v (Nat.le_max_left _ _))))
      (l r k (fun m v => u m (Nat.lt_of_lt_of_le v (Nat.le_max_right _ _))))⟩

theorem prefixEq (Z t : Closed) (w : Nat → Closed) {i n : Nat} (h : i < n) :
    Extend Z (fill t n w) (coord i Z) (w i) :=
  .chain (under (generated _) (.add ⟨rfl,rfl⟩) i) (.base (reads t w h))

theorem simultaneous (k : Keeps F Z) (w : Nat → Closed)
    (aF : Fixed F a) (bF : Fixed F b) (e : Gen (assign Z w) a b) : Beta a b := by
  have req : ∀ a b, assign Z w a b →
      ∃ i, ∀ r : Rel, Theory r → r (coord i Z) (w i) → r a b := by
    rintro _ _ ⟨i,rfl,rfl⟩
    exact ⟨i,fun _ _ u => u⟩
  obtain ⟨n,h⟩ := finiteUse e (fun i r => r (coord i Z) (w i)) req
  exact k (fill Z n w) a b aF bF (h _ (generated _) (fun _ l => prefixEq Z Z w l))

def mapBody (F : Closed) : Closed :=
  lam (lam (box (ren some (ren some F) ·ₗ fst (var none))
      (var (some none) ·ₗ snd (var none))))

def mapper (F : Closed) := point (mapBody F)

theorem unfoldMap (F s : Closed) :
    Beta (mapper F ·ₗ s) (box (F ·ₗ fst s) (mapper F ·ₗ snd s)) := by
  apply (Beta.app (pointFixed (mapBody F)).symm .refl).trans
  apply Beta.trans (Beta.app Beta.root .refl)
  rw [sub,subBox,sub,BohmSeed.shift,cancel]
  apply Beta.trans Beta.root
  simp only [subBox,sub,up,plug,cancel]
  exact .refl

theorem coordMap (F : Closed) (i : Nat) (s : Closed) :
    Beta (coord i (mapper F ·ₗ s)) (F ·ₗ coord i s) := by
  induction i generalizing s with
  | zero => exact (Beta.app (unfoldMap F s) .refl).trans (fstBox _ _)
  | succ i ih =>
    have e : Beta (snd (mapper F ·ₗ s)) (mapper F ·ₗ snd s) :=
      (Beta.app (unfoldMap F s) .refl).trans (sndBox _ _)
    exact (under betaTheory e i).trans (ih _)

theorem fillFixed (t : Closed) (tail : Fixed (mapper F) t) (n : Nat) (w : Nat → Closed)
    (all : ∀ i, Fixed F (w i)) : Fixed (mapper F) (fill t n w) := by
  induction n generalizing w with
  | zero => exact tail
  | succ n ih =>
    rw [fill]
    exact (unfoldMap _ _).trans (Injective.boxCongr
      ((Beta.app .refl (fstBox _ _)).trans (all 0))
      ((Beta.app .refl (sndBox _ _)).trans (ih (fun i => w (i+1)) (fun i => all (i+1)))))

/-- The one equation Z = mapper F Z. This is not pure β. -/
abbrev Extra (F Z : Closed) := Extend Z (mapper F ·ₗ Z)

theorem newFixed (F Z : Closed) (i : Nat) : Extra F Z (F ·ₗ coord i Z) (coord i Z) :=
  .chain (.base (coordMap F i Z).symm)
    (.flip (under (generated _) (.add ⟨rfl,rfl⟩) i))

theorem into (t : Closed) (f : Fixed (mapper F) t) (e : Extra F Z a b) : Extend Z t a b := by
  refine least (generated _) ?_ e
  have k : Extend Z t Z t := .add ⟨rfl,rfl⟩
  rintro _ _ ⟨rfl,rfl⟩
  exact .chain k (.chain (.base f.symm) (.flip (.apply (.base .refl) k)))

/-- Place two different original fixed points in a single β-fixed stream. -/
theorem distinct (s : Shields Z A B) (p : Fixed F A) (q : Fixed F B)
    (i j : Nat) (e : Extra F Z (coord i Z) (coord j Z)) : i = j := by
  apply Classical.byContradiction
  intro h
  let w := fun k : Nat => if k = i then A else B
  have all (k : Nat) : Fixed F (w k) := by
    unfold w
    split
    · exact p
    · exact q
  let t := point (mapper F)
  let n := max i j + 1
  have u : Extend Z (fill t n w) (coord i Z) A := by
    simpa only [w,if_true] using prefixEq Z t w (Nat.lt_succ_of_le (Nat.le_max_left i j))
  have v : Extend Z (fill t n w) (coord j Z) B := by
    simpa only [w,if_neg (Ne.symm h)] using
      prefixEq Z t w (Nat.lt_succ_of_le (Nat.le_max_right i j))
  have k := fillFixed t (pointFixed _) n w all
  exact s _ (.chain (.flip u) (.chain (into _ k e) v))

/-- Here the assignment need not respect the stream equation. This
    argument rules out β-fixedness, not fixedness in Extra. -/
theorem notOld (s : Shields Z (F ·ₗ x) x) (i : Nat) : ¬ Fixed F (coord i Z) := by
  intro f
  have e := prefixEq Z Z (fun _ => x) (Nat.lt_succ_self i)
  exact s _ (.chain (.flip (.apply (.base .refl) e)) (.chain (.base f) e))

/-- Even in the extension, no coordinate is equal to any *old* fixed
    point, provided Z protects the entire original fixed set. -/
theorem fresh (k : Keeps F Z) (p : Fixed F A) (q : Fixed F B) (n : ¬ Beta A B)
    (i : Nat) (f : Fixed F a) (e : Extra F Z (coord i Z) a) : False := by
  have same (b : Closed) (g : Fixed F b) : Beta b a := by
    let t := point (mapper F)
    have u := prefixEq Z t (fun _ => b) (Nat.lt_succ_self i)
    have h := fillFixed t (pointFixed _) (i+1) (fun _ => b) (fun _ => g)
    exact k _ _ _ g f (.chain (.flip u) (into _ h e))
  exact n ((same _ p).trans (same _ q).symm)

def Adds (F Z : Closed) :=
  (∀ i, Extra F Z (F ·ₗ coord i Z) (coord i Z) ∧ ¬ Fixed F (coord i Z)) ∧
  ∀ i j, Extra F Z (coord i Z) (coord j Z) → i = j

/-- A conditional conclusion about a hypothetical finite counterexample. -/
theorem finiteControl (fin : ¬ Infinite F) (p : Fixed F A) (q : Fixed F B)
    (n : ¬ Beta A B) :
    ∃ Z, Keeps F Z ∧ Adds F Z ∧
      ∀ i a, Fixed F a → ¬ Extra F Z (coord i Z) a := by
  obtain ⟨Z,k⟩ := Equations.finite fin
  have s : Shields Z A B := fun y e => n (k y _ _ p q e)
  exact ⟨Z,k,⟨fun i => ⟨newFixed _ _ _,fun f => fresh k p q n i f (.base .refl)⟩,
    distinct s p q⟩,fun i _ f => fresh k p q n i f⟩

/-- The effect is real without assuming a finite counterexample.
    Here only the specified two inequations need protection. -/
theorem twoPairs (p : Fixed F A) (q : Fixed F B) (n : ¬ Beta A B) (m : ¬ Fixed F x) :
    ∃ Z, Shields Z A B ∧ Shields Z (F ·ₗ x) x ∧ Adds F Z := by
  have diff : ∀ ab ∈ [(A,B),(F ·ₗ x,x)], ¬ Beta ab.1 ab.2 := by
    intro ab h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact n
    · exact m
  obtain ⟨Z,k⟩ := shield _ diff
  have h : Shields Z A B := k (A,B) (.head _)
  have j : Shields Z (F ·ₗ x) x := k (F ·ₗ x,x) (.tail _ (.head _))
  exact ⟨Z,h,j,⟨fun i => ⟨newFixed _ _ _,notOld j i⟩,distinct h p q⟩⟩

open Factor (omegaTerm)
open Contexts (first second)

theorem omegaExample : ∃ Z, Shields Z first second ∧
    Shields Z (omegaTerm ·ₗ omegaTerm) omegaTerm ∧ Adds omegaTerm Z ∧ ¬ Keeps omegaTerm Z := by
  obtain ⟨_,p,q,n,_⟩ := Rigid.Return.negative
  obtain ⟨Z,h,j,a⟩ := twoPairs p q n
    (fun e => Bohm.sameViewsNotBeta.2.2.2 e.symm)
  exact ⟨Z,h,j,a,Equations.omega Z⟩

end FrontierResearch.EquationStreams
