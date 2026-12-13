import FrontierResearch.RawChange.Colors

/-! Read back the exact effect of the generated theory on the selected
    labels. The raw separation hypothesis is under all slot changes. -/
namespace FrontierResearch.RawChange.Patterns
open T Slots Projection SwapLabels Ground Colors
local infixl:70 " ·ₗ " => T.app
variable {C U V R : Closed} {s : Pos → Pos → Prop} {W x y : Nat → Closed}
  {p q : Pos} {r : Rel}

abbrev Added (s : Pos → Pos → Prop) (C : Closed) (x y : Nat → Closed) :=
  Gen (Links s (datum C x y))

theorem passive (e : Added s C x y U V) : Passive U V := by
  refine least (generated _) ?_ e
  rintro _ _ ⟨i,j,_,rfl,rfl⟩
  rw [describe,describe C x y j]
  exact allSlots _ _ _ _

theorem includeLabels (d : ∀ a b, Beta (U ·ₗ out C a b) (label C a b))
    (e : Added s C x y (datum C x y p) (datum C x y q)) :
    Added s C x y (decoded C x y p) (decoded C x y q) :=
  along (generated _) (context (generated _) U e) (decode d p) (decode d q)

theorem includeData (e : r (decoded C x y p) (decoded C x y q))
    (f : r (decoded C x y (rev p)) (decoded C x y (rev q))) (h : Theory r) :
    r (datum C x y p) (datum C x y q) := by
  rw [describe,describe C x y q]
  exact slots h e f

theorem labelsGenerate (m : Compatible s)
    (d : ∀ a b, Beta (U ·ₗ out C a b) (label C a b)) (u v : Closed) :
    Added s C x y u v ↔ Gen (Links s (decoded C x y)) u v := by
  constructor
  · apply least (generated _)
    rintro _ _ ⟨i,j,t,rfl,rfl⟩
    exact includeData (.add ⟨i,j,t,rfl,rfl⟩) (.add ⟨_,_,m.mirror t,rfl,rfl⟩)
      (generated _)
  · apply least (generated _)
    rintro _ _ ⟨i,j,t,rfl,rfl⟩
    exact includeLabels d (.add ⟨i,j,t,rfl,rfl⟩)

theorem exactLabels (k : Realizes 1 C) (d : Laws C U V) (free : Free C W)
    (u : ∀ i, Beta (assemble U V ·ₗ W i) (out C (x i) (y i))) (m : Compatible s) :
    Added s C x y (decoded C x y p) (decoded C x y q) ↔ s p q := by
  constructor
  · intro e
    apply Classical.byContradiction
    intro n
    obtain ⟨f,a,b⟩ := distinguish m n
    obtain ⟨r,h,_,t,v⟩ := free f
    have D := reflectColor k (sufficient k d) h f v u
    have E (j : Pos) : r (decoded C x y j) (hue C (f j) (f (rev j))) :=
      along h (context h U (D j)) (decode d.2 j) (d.2 _ _)
    have col := h.chain (h.flip (E p)) (h.chain (paintTheory m h f a D e) (E q))
    exact b (t _ _ _ _ col)
  · intro e
    exact includeLabels d.2 (.add ⟨p,q,e,rfl,rfl⟩)

def raw (x y : Nat → Closed) (p : Pos) := if p.2 then y p.1 else x p.1

structure Separate (x y : Nat → Closed) : Prop where
  different : ∀ i j, Passive (raw x y i) (raw x y j) → i = j
  noIndex : ∀ i n, ¬ Beta (raw x y i) (witness n)

def Special (r : Rel) (a b : Closed) : Prop :=
  (r a (witness 0) ∧ r b (witness 1)) ∨ (r a (witness 1) ∧ r b (witness 0))

def Kernel (r : Rel) (a b d e : Closed) : Prop :=
  (r a d ∧ r b e) ∨ (r a b ∧ r d e) ∨ (Special r a b ∧ Special r d e)

theorem betaKernel {a b d e : Closed} : Kernel Beta a b d e ↔ PairRel 1 a b d e := by
  constructor
  · rintro (h|h|⟨u,v⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨0,u,v⟩)
  · rintro (h|h|⟨i,u,v⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · have hi : i = 0 := Fin.ext (by omega)
      subst i
      exact .inr (.inr ⟨u,v⟩)

theorem rawKernel (h : Separate x y) (g : Theory r)
    (i : ∀ {a b}, r a b → Passive a b) :
    Kernel r (raw x y p) (raw x y (rev p)) (raw x y q) (raw x y (rev q)) ↔ p = q := by
  constructor
  · rintro (e|e|⟨e,_⟩)
    · exact h.different _ _ (i e.1)
    · have n := h.different _ _ (i e.1)
      have v := congrArg Prod.snd n
      simp [rev] at v
    · rcases e with t | t <;> exact (h.noIndex _ _ (exactWitness (i t.1))).elim
  · intro e
    subst q
    exact .inl ⟨hold g _,hold g _⟩

theorem formula (C : Closed) (x y : Nat → Closed) (p : Pos) :
    decoded C x y p = label C (raw x y p) (raw x y (rev p)) := by
  rcases p with ⟨_,_|_⟩ <;> rfl

/-- An actual failure of reflection in the generated theory at each
    distinct related pair of positions. It is not a failure in beta. -/
theorem failure (d : Laws C U V) (h : Separate x y) (e : s p q) (n : p ≠ q) :
    Added s C x y (label C (raw x y p) (raw x y (rev p)))
      (label C (raw x y q) (raw x y (rev q))) ∧
    ¬ Kernel (Added s C x y) (raw x y p) (raw x y (rev p))
        (raw x y q) (raw x y (rev q)) := by
  rw [← formula,← formula]
  exact ⟨includeLabels d.2 (.add ⟨p,q,e,rfl,rfl⟩),
    fun t => n ((rawKernel h (generated _) passive).mp t)⟩

def forget (p q : Pos) := p.1 = q.1

theorem forgetCompatible : Compatible forget :=
  ⟨fun _ => rfl,Eq.symm,Eq.trans,fun h => h⟩

theorem exchangeDatum (C : Closed) (x y : Nat → Closed) (p : Pos) :
    Beta (L ·ₗ datum C x y p) (datum C x y (rev p)) := by
  rcases p with ⟨_,_|_⟩ <;> exact exchange .refl

/-- Forget orientation only. The original F now has at least this
    infinite family of fixed classes, with no new points in pure beta. -/
theorem fixedExtension (k : Realizes 1 C) (d : Retracts C R) (free : Free C W)
    (u : ∀ i, Beta (R ·ₗ W i) (out C (x i) (y i))) :
    (∀ i, Added forget C x y (after R ·ₗ out C (x i) (y i)) (out C (x i) (y i))) ∧
    (∀ i j, Added forget C x y (out C (x i) (y i)) (out C (x j) (y j)) → i = j) := by
  constructor
  · intro i
    have t := (afterApply R _).trans ((Beta.app .refl (d.2 _ (onRange C (x i) (y i)))).trans
      (exchange .refl))
    exact .chain (.base t) (.add ⟨(i,true),(i,false),rfl,rfl,rfl⟩)
  · intro i j e
    exact (exactData (p := (i,false)) (q := (j,false)) k d free u forgetCompatible).mp e

theorem noOldFixed (k : Realizes 1 C) (d : Retracts C R) (free : Free C W)
    (u : ∀ i, Beta (R ·ₗ W i) (out C (x i) (y i))) (i : Nat) :
    ¬ Fixed (after R) (out C (x i) (y i)) := by
  intro h
  have t : Beta (datum C x y (i,true)) (datum C x y (i,false)) :=
    (exchangeDatum C x y (i,false)).symm.trans ((afterIff d _).mp h).2
  have same : Compatible Eq := ⟨fun _ => rfl,Eq.symm,Eq.trans,congrArg rev⟩
  have impossible := (exactData k d free u same).mp (.base t)
  cases impossible

end FrontierResearch.RawChange.Patterns
