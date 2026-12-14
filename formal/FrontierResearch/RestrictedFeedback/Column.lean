import FrontierResearch.RestrictedFeedback.Insert

/-! Two readers for one slot. Use each of their links at each of the
    anchors once. No repeating list or ordering premise. -/
namespace FrontierResearch.RestrictedFeedback.Column
open T Stages Slots LiteralReturn SuffixReturn.Rules AnchorRows.Pins
open Injective (box project subBox boxCongr)
open _root_.FrontierResearch.RestrictedFeedback.Insert
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

variable {c : Data} {p q x y : Pair} {r s M N H : Closed} {k n j : Nat}

def At (c : Data) (p : Pair) (r : Closed) (k : Nat) :=
  Beta (r ·ₗ Z c p) (entry c k) ∧ Beta (Dtag p) (twice c k)

def Reader (c : Data) (r : Closed) := ∀ p, ∃ k, At c p r k

theorem reads (a : Reader c r) (p : Pair) : Beta (J c (r ·ₗ Z c p)) (lab c p) :=
  linked (a p)

theorem later (a : At c p r k) (b : At c p s j) (h : k < j) :
    Beta (item c (k+1) (s ·ₗ Z c p)) (item c (k+1) (twice c k)) :=
  AxisWeight.Diagonal.earlier h ((AxisWeight.Diagonal.level b.1).trans
    ((Links.meet _ _).trans (AxisWeight.Diagonal.level (b.2.symm.trans a.2))))

/-- Either ordering of the two inner payloads. -/
def ordered {A : Type} (rev : Bool) (M N : T A) :=
  if rev then box N M else box M N

def eval (c : Data) (k n : Nat) (rev : Bool) (M N : Closed) :=
  if rev then nest c k n M N M else nest c k n M M N

def pairTest (c : Data) (k n : Nat) (rev : Bool) (r s : Closed) : Closed :=
  let u := ren some (ren some r) ·ₗ var (some none)
  let v := ren some (ren some s) ·ₗ var none
  lam (lam (ren some (ren some (Insert.program c k n)) ·ₗ box u (ordered rev u v)))

theorem test (c : Data) (k n : Nat) (rev : Bool) (r s X Y : Closed) :
    Beta (pairTest c k n rev r s ·ₗ X ·ₗ Y) (eval c k n rev (r ·ₗ X) (s ·ₗ Y)) := by
  apply Beta.trans (.app .root .refl)
  apply Beta.trans .root
  cases rev <;> simp only [ordered,Bool.false_eq_true,if_false,if_true,sub,subBox,
    BohmSeed.shift,up,plug,cancel] <;> exact run _ _ _ _ _ _

theorem firstFold (h : Beta M (entry c k))
    (a : Beta (two c (k+1+n) r s) (item c (k+1+n) M)) :
    Beta (nest c k n M r s) (J c M) :=
  reduce a (front h)

theorem secondFold (h : Beta (item c (k+1) N) (item c (k+1) (twice c k)))
    (a : Beta (two c (k+1+n) r s) (item c (k+1+n) N)) :
    Beta (nest c k n M r s) (J c M) :=
  reduce a (back h)

def Fits (c : Data) (p q : Pair) (H : Closed) :=
  Beta (H ·ₗ Z c p ·ₗ Z c q) (lab c p) ∧
  Beta (H ·ₗ Z c q ·ₗ Z c p) (lab c q) ∧
  ∀ x y, Beta (H ·ₗ Z c x ·ₗ Z c y) (lab c x) →
    (Beta (lab c y) (lab c p) → Beta (lab c x) (lab c q)) ∧
    (Beta (lab c y) (lab c q) → Beta (lab c x) (lab c p)) ∧
    (Beta (lab c y) (lab c x) → Beta (lab c p) (lab c q))

theorem turn (h : Fits c p q H) : Fits c q p H := by
  refine ⟨h.2.1,h.1,?_⟩
  intro x y e
  obtain ⟨l,r,d⟩ := h.2.2 x y e
  exact ⟨r,l,fun g => (d g).symm⟩

/-- The score is taken at a single reference label at a time. -/
noncomputable def hit (c : Data) (z x : Pair) := Links.mark (Beta (lab c z) (lab c x))

theorem mark (a : Reader c r) (z x : Pair) :
    (AxisWeight.Insert.check c (Dtag z)).val (r ·ₗ Z c x) = hit c z x := by
  have h := reads a x
  apply congrArg Links.mark
  exact propext ⟨fun e => e.trans h,fun e => e.trans h.symm⟩

theorem diff (z : Pair) (a : Reader c r) (h : At c p r k) :
    (AxisWeight.Insert.check c (Dtag z)).val (entry c k) = hit c z p :=
  ((AxisWeight.Insert.check c (Dtag z)).respects h.1.symm).trans (mark a z p)

theorem counts (a : Reader c r) (b : Reader c s) (u : At c p r k)
    (v : At c q r (k+1+n) ∨ At c q s (k+1+n)) (rev : Bool)
    (e : Beta (pairTest c k n rev r s ·ₗ Z c x ·ₗ Z c y) (lab c x)) (z : Pair) :
    hit c z x + hit c z y = hit c z p + hit c z q := by
  have m := (test _ _ _ _ _ _ _ _).symm.trans (e.trans (reads a x).symm)
  let f := AxisWeight.Insert.check c (Dtag z)
  have t : f.val (entry c (k+1+n)) = hit c z q :=
    v.elim (diff z a) (diff z b)
  have d : f.val (entry c k) = hit c z p := diff z a u
  have l : f.val (r ·ₗ Z c x) = hit c z x := mark a z x
  have o : f.val (s ·ₗ Z c y) = hit c z y := mark b z y
  cases rev <;> simp only [eval,Bool.false_eq_true,if_false,if_true] at m <;>
    have w := balance f m <;> omega

theorem transport (z : Pair) (e : Beta (lab c x) (lab c y)) :
    hit c z x = hit c z y :=
  congrArg Links.mark (propext ⟨fun h => h.trans e,fun h => h.trans e.symm⟩)

theorem readOne (h : hit c p x = hit c p p) : Beta (lab c x) (lab c p) := by
  apply Classical.byContradiction
  intro n
  have u : Beta (lab c p) (lab c p) := .refl
  have v : ¬ Beta (lab c p) (lab c x) := fun b => n b.symm
  simp [hit,Links.mark,u,v] at h

theorem complement (e : ∀ z, hit c z x + hit c z y = hit c z p + hit c z q) :
    (Beta (lab c y) (lab c p) → Beta (lab c x) (lab c q)) ∧
    (Beta (lab c y) (lab c q) → Beta (lab c x) (lab c p)) ∧
    (Beta (lab c y) (lab c x) → Beta (lab c p) (lab c q)) := by
  refine ⟨fun h => readOne ?_,fun h => readOne ?_,?_⟩
  · have := e q
    rw [transport (c := c) (x := y) (y := p) q h] at this
    omega
  · have := e p
    rw [transport (c := c) (x := y) (y := q) p h] at this
    omega
  intro h
  apply Classical.byContradiction
  intro n
  have u : Beta (lab c p) (lab c p) := .refl
  have t := e p
  rw [transport (c := c) (x := y) (y := x) p h] at t
  have odd : hit c p p + hit c p q = 1 := by simp [hit,Links.mark,u,n]
  omega

/-- At the first level use r on p. Depending on the order of the two
    q-links the inserted item stores r(X),s(Y) or s(Y),r(X). -/
theorem choose (a : Reader c r) (b : Reader c s) (u : At c p r k)
    {i l m : Nat} (v : At c p s i) (w : At c q r l) (z : At c q s m)
    (ki : k < i) (kl : k < l) (km : k < m) (ne : l ≠ m) :
    ∃ H, Fits c p q H := by
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le kl
    refine ⟨pairTest c k n false r s,?_,?_,?_⟩
    · apply (test _ _ _ _ _ _ _ _).trans
      exact (firstFold u.1 (back (later w z lt))).trans (reads a p)
    · apply (test _ _ _ _ _ _ _ _).trans
      exact (secondFold (later u v ki) (front w.1)).trans (reads a q)
    · exact fun _ _ e => complement (counts a b u (.inl w) _ e)
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le km
    refine ⟨pairTest c k n true r s,?_,?_,?_⟩
    · apply (test _ _ _ _ _ _ _ _).trans
      exact (firstFold u.1 (front z.1)).trans (reads a p)
    · apply (test _ _ _ _ _ _ _ _).trans
      exact (secondFold (later u v ki) (back (later z w lt))).trans (reads a q)
    · exact fun _ _ e => complement (counts a b u (.inr z) _ e)

theorem disjoint (a : At c p r k) (b : At c q s j)
    (e : ¬ Beta (lab c p) (lab c q)) : k ≠ j := by
  rintro rfl
  exact e (AxisWeight.Insert.image c (a.2.trans b.2.symm))

theorem existsTest (a : Reader c r) (b : Reader c s)
    (d : ∀ x, ¬ Beta (r ·ₗ Z c x) (s ·ₗ Z c x)) (p q : Pair) :
    ∃ H, Fits c p q H := by
  by_cases e : Beta (lab c p) (lab c q)
  · let H := lam (lam (ren some (ren some (lab c p))))
    have always (X Y : Closed) : Beta (H ·ₗ X ·ₗ Y) (lab c p) := by
      apply Beta.trans (.app .root .refl)
      apply Beta.trans .root
      simp only [BohmSeed.shift,cancel]
      exact .refl
    refine ⟨H,always _ _,(always _ _).trans e,?_⟩
    intro x y h
    have v := h.symm.trans (always _ _)
    exact ⟨fun _ => v.trans e,fun _ => v,fun _ => e⟩
  obtain ⟨i,u⟩ := a p
  obtain ⟨j,v⟩ := b p
  obtain ⟨l,w⟩ := a q
  obtain ⟨m,z⟩ := b q
  have ij : i ≠ j := by rintro rfl; exact d p (u.1.trans v.1.symm)
  have lm : l ≠ m := by rintro rfl; exact d q (w.1.trans z.1.symm)
  have il := disjoint u w e
  have im := disjoint u z e
  have jl := disjoint v w e
  have jm := disjoint v z e
  by_cases t : min i j < min l m
  · rcases Nat.lt_or_gt_of_ne ij with h|h
    · exact choose a b u v w z h (by omega) (by omega) lm
    · exact choose b a v u z w h (by omega) (by omega) (Ne.symm lm)
  have ex : ∃ H, Fits c q p H := by
    rcases Nat.lt_or_gt_of_ne lm with h|h
    · exact choose a b w z u v h (by omega) (by omega) ij
    · exact choose b a z w v u h (by omega) (by omega) (Ne.symm ij)
  obtain ⟨H,h⟩ := ex
  exact ⟨H,turn h⟩

def direct : Closed := lam (box (var none) (BohmSeed.tag 1))
def reversed : Closed := lam (box (ren some (L : Closed) ·ₗ var none) (BohmSeed.tag 2))

theorem directRun (c : Data) (p : Pair) :
    Beta (direct ·ₗ Z c p) (box (Z c p) (witness 1)) := by
  apply Beta.trans .root
  rw [subBox,BohmSeed.tagSub]
  exact .refl

theorem reversedRun (c : Data) (p : Pair) :
    Beta (reversed ·ₗ Z c p) (box (Z c p.swap) (witness 2)) := by
  apply Beta.trans .root
  rw [subBox,BohmSeed.tagSub,sub,cancel]
  exact boxCongr (swap _ _) .refl

theorem column (a : Covers c) (p q : Pair) : ∃ H, Fits c p q H := by
  apply existsTest (r := direct) (s := reversed)
  · intro x
    obtain ⟨k,l,h⟩ := a.forward x.1 x.2
    exact ⟨k,(directRun c x).trans l,h⟩
  · intro x
    obtain ⟨k,l,h⟩ := a.backward x.1 x.2
    exact ⟨k,(reversedRun c x).trans l,h⟩
  · intro x t
    exact SwapLabels.witnessNe (i := 1) (j := 2) (by decide)
      (project ((directRun c x).symm.trans (t.trans (reversedRun c x)))).2

end FrontierResearch.RestrictedFeedback.Column
