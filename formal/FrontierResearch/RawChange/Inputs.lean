import FrontierResearch.RawChange.Single

/-! Prescribe two nested equivalences on inputs and outputs. A consequence
    in beta is that no closed left inverse works at even two of these inputs. -/
namespace FrontierResearch.RawChange.Inputs
open T Slots Projection SwapLabels Ground Colors Single
local infixl:70 " ·ₗ " => T.app
variable {C R U V H : Closed} {W : Nat → Closed} {s t : Nat → Nat → Prop}
  {i j : Nat} {r : Rel}

def Mix (C : Closed) (W : Nat → Closed) :=
  ∀ (f : Nat → Bool) (x y : Closed), ∃ r, Theory r ∧
    (∀ a b, ¬ r (mixed C) (out C a b)) ∧
    ∀ i, r (W i) (if f i then mixed C else out C x y)

/-- Add the requested equations on inputs and the requested equations
    on forward responses. Application already respects both. -/
def Rules (s t : Nat → Nat → Prop) (R : Closed) (W : Nat → Closed) (x y : Closed) :=
  (∃ i j, s i j ∧ x = W i ∧ y = W j) ∨
  (∃ i j, t i j ∧ x = R ·ₗ W i ∧ y = R ·ₗ W j)

theorem different (s : Nat → Nat → Prop) (h : Equivalence s) (ne : ¬ s i j) :
    ∃ f : Nat → Bool, (∀ a b, s a b → f a = f b) ∧ f i = true ∧ f j = false := by
  classical
  refine ⟨fun a => decide (s i a),?_,by simp [h.refl i],by simp [ne]⟩
  intro a b e
  have u : s i a ↔ s i b := ⟨fun k => h.trans k e,fun k => h.trans k (h.symm e)⟩
  simp [u]

theorem allResponses (d : Retracts C R) (m : Mix C W) (s t : Nat → Nat → Prop)
    (f : Nat → Bool) (k : ∀ a b, s a b → f a = f b) :
    ∃ r, Theory r ∧ (∀ {u v}, Gen (Rules s t R W) u v → r u v) ∧
      (∀ i, f i = true → ∀ a b, ¬ r (W i) (out C a b)) ∧
      (∀ i j, f i = true → f j = false → ¬ r (W i) (W j)) := by
  obtain ⟨x,y,h⟩ := rangeIff.mp (d.1 (mixed C))
  obtain ⟨r,a,b,c⟩ := m f x y
  have val (i : Nat) : r (R ·ₗ W i) (out C x y) := by
    have z := context a R (c i)
    split at z
    · exact a.chain z (a.base h)
    · exact a.chain z (a.base (d.2 _ (onRange _ _ _)))
  refine ⟨r,a,?_,?_,?_⟩
  · intro u v e
    refine least a ?_ e
    rintro _ _ (⟨i,j,l,rfl,rfl⟩|⟨i,j,_,rfl,rfl⟩)
    · have z := c i
      rw [k i j l] at z
      exact a.chain z (a.flip (c j))
    · exact a.chain (val i) (a.flip (val j))
  · intro i u p q e
    have z := c i
    rw [u,if_pos rfl] at z
    exact b p q (a.chain (a.flip z) e)
  · intro i j u v e
    have z := c i
    have w := c j
    rw [u,if_pos rfl] at z
    rw [v,if_neg Bool.false_ne_true] at w
    exact b x y (a.chain (a.flip z) (a.chain e w))

theorem stayOutside (d : Retracts C R) (m : Mix C W)
    (s t : Nat → Nat → Prop) (i : Nat) (a b : Closed) :
    ¬ Gen (Rules s t R W) (W i) (out C a b) := by
  obtain ⟨_,_,inc,u,_⟩ := allResponses d m s t (fun _ => true) (fun _ _ _ => rfl)
  exact fun e => u i rfl a b (inc e)

theorem exactInputs (d : Retracts C R) (m : Mix C W)
    (h : Equivalence s) (t : Nat → Nat → Prop) :
    Gen (Rules s t R W) (W i) (W j) ↔ s i j := by
  constructor
  · intro e
    apply Classical.byContradiction
    intro n
    obtain ⟨f,k,u,v⟩ := different s h n
    obtain ⟨_,_,inc,_,b⟩ := allResponses d m s t f k
    exact b i j u v (inc e)
  · exact fun e => .add (.inl ⟨i,j,e,rfl,rfl⟩)

theorem exactOutputs (d : Retracts C R) (free : Free C W)
    (h : Equivalence t) (incl : ∀ a b, s a b → t a b) :
    Gen (Rules s t R W) (R ·ₗ W i) (R ·ₗ W j) ↔ t i j := by
  constructor
  · intro e
    apply Classical.byContradiction
    intro n
    obtain ⟨f,k,u,v⟩ := different t h n
    obtain ⟨r,b,l,_,a⟩ := free (fun p => f p.1)
    have c (j : Nat) : r (W j) (color C (f j) (f j)) := a j
    have val (j : Nat) : r (R ·ₗ W j) (color C (f j) (f j)) :=
      b.chain (context b R (c j)) (b.base (d.2 _ (onRange _ _ _)))
    have inc : ∀ {x y}, Rules s t R W x y → r x y := by
      rintro _ _ (⟨i,j,m,rfl,rfl⟩|⟨i,j,m,rfl,rfl⟩)
      · have z := c i
        rw [k i j (incl i j m)] at z
        exact b.chain z (b.flip (c j))
      · have z := val i
        rw [k i j m] at z
        exact b.chain z (b.flip (val j))
    have w := l _ _ _ _ (b.chain (b.flip (val i)) (b.chain (least b inc e) (val j)))
    exact Bool.false_ne_true (v.symm.trans (w.symm.trans u))
  · exact fun e => .add (.inr ⟨i,j,e,rfl,rfl⟩)

/-- In the original calculus. Neither H nor the two indices have
    to be chosen before the sequence. -/
theorem twoPoints (d : Retracts C R) (m : Mix C W)
    (a : Beta (H ·ₗ (R ·ₗ W i)) (W i)) (b : Beta (H ·ₗ (R ·ₗ W j)) (W j)) : i = j := by
  have u : Equivalence (@Eq Nat) := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  apply (exactInputs d m u (fun _ _ => True)).mp
  exact along (generated _) (context (generated _) H (.add (.inr ⟨i,j,trivial,rfl,rfl⟩))) a b

def readBoth (H U V : Closed) : Closed :=
  lam (ren some H ·ₗ (ren some U ·ₗ var none) ·ₗ (ren some V ·ₗ var none))

theorem readBothEq (H U V X : Closed) :
    Beta (readBoth H U V ·ₗ X) (H ·ₗ (U ·ₗ X) ·ₗ (V ·ₗ X)) := by
  apply Beta.trans Beta.root
  simp only [sub,cancel]
  exact .refl

theorem readReturn (k : Realizes 1 C) (d : Laws C U V) (H X : Closed) :
    Beta (readBoth H U V ·ₗ (assemble U V ·ₗ X)) (H ·ₗ (U ·ₗ X) ·ₗ (V ·ₗ X)) := by
  have p := (sufficient k d).2 _ ((sufficient k d).1 X)
  have e := recover ((assembleApply _ _ _).symm.trans (p.trans (assembleApply _ _ _)))
  exact (readBothEq _ _ _ _).trans (.app (.app .refl e.1) e.2)

theorem twoLabels (k : Realizes 1 C) (d : Laws C U V) (m : Mix C W)
    (a : Beta (H ·ₗ (U ·ₗ W i) ·ₗ (V ·ₗ W i)) (W i))
    (b : Beta (H ·ₗ (U ·ₗ W j) ·ₗ (V ·ₗ W j)) (W j)) : i = j :=
  twoPoints (sufficient k d) m ((readReturn k d H _).trans a) ((readReturn k d H _).trans b)

end FrontierResearch.RawChange.Inputs
