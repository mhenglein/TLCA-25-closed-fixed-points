import FrontierResearch.ScalarReturn.Names

/-! Finite refutations and the exact equality test when the comparison never stops. -/
namespace FrontierResearch.ScalarReturn.Stop
open T Factor Slots Projection SwapLabels RawChange RawChange.Ground RawChange.Colors
open RawChange.Patterns RawChange.Single _root_.FrontierResearch.ScalarReturn.Stream Names
local infixl:70 " ·ₗ " => T.app

variable {s o : Bool} {C M X Y : Closed} {a b : Addr}
  {W l h v w : Nat → Closed} {n m : Nat} {f : Pos → Bool}

def Same (s : Bool) (C : Closed) (W : Nat → Closed) (m : Nat)
    (f : Pos → Bool) (x y : Closed) :=
  ∃ i j, Used m i ∧ Used m j ∧ Name s C W i x ∧ Name s C W j y ∧ bits f i = bits f j

theorem sound (k : Realizes 1 C) (u : Valid s f) (g : Fits C W f m)
    (e : Same s C W m f X Y) : Beta X Y := by
  obtain ⟨i,j,r,t,x,y,e⟩ := e
  have a := force k u g r x
  rw [e] at a
  exact a.trans (force k u g t y).symm

/-- No premise about the future of the enumeration. The actual chosen
    finite assignment must be realized, even when its last index is new. -/
theorem impossible (k : Realizes 1 C) (d : First C M) (u : Valid s f) (g : Fits C W f m)
    (c : ∀ j < n, Cell l v j) (b' : ∀ j < n, Cell h w j)
    (tail : Beta (l n) (h n))
    (ok : ∀ j < n, Same s C W m f (v j) (w j))
    (i : Used m a) (j : Used m b) (x : Name s C W a X) (y : Name s C W b Y)
    (ne : bits f a ≠ bits f b)
    (bad : Principal (l 0) (h 0) (See M o X) (See M o Y)) : False := by
  have endEq := stop c b' tail (fun t r => sound k u g (ok t r))
  exact ne (visible k d u g i j x y o (close endEq bad))

abbrev Models := (Pos → Bool) → Prop
def Agree (D : Models) (a b : Addr) := ∀ f, D f → bits f a = bits f b

/-- The two external hypotheses are coverage by the emitted cells and
    absence of a certified violation. The target is one principal theory. -/
def Covers (D : Models) (s : Bool) (C : Closed) (W v w : Nat → Closed) :=
  ∀ {a b X Y}, Name s C W a X → Name s C W b Y → Agree D a b →
    ∃ i, Beta (v i) X ∧ Beta (w i) Y

def Safe (D : Models) (s : Bool) (C M : Closed) (W : Nat → Closed) (r : Rel) :=
  ∀ {a b X Y}, Name s C W a X → Name s C W b Y → ∀ o,
    r (See M o X) (See M o Y) → Agree D a b

def Exact (D : Models) (s : Bool) (C M : Closed) (W : Nat → Closed) (r : Rel) :=
  ∀ {a b X Y}, Name s C W a X → Name s C W b Y → ∀ o,
    r (See M o X) (See M o Y) ↔ Agree D a b

theorem exact {D : Models} (c : ∀ j, Cell l v j) (b' : ∀ j, Cell h w j)
    (cover : Covers D s C W v w)
    (safe : Safe D s C M W (Principal (l 0) (h 0))) :
    Exact D s C M W (Principal (l 0) (h 0)) := by
  intro a b x y u r i
  refine ⟨safe u r i,fun e => ?_⟩
  obtain ⟨t,g,k⟩ := cover u r e
  have b := along (generated _) (read c b' t) g k
  cases i
  · exact b
  · exact context (generated _) M b

def ByClasses (r : Pos → Pos → Prop) : Models :=
  fun f => ∀ p q, r p q → f p = f q

theorem classes {r : Pos → Pos → Prop} (e : Compatible r) (p q : Pos) :
    Agree (ByClasses r) (.inl p) (.inl q) ↔ r p q := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    obtain ⟨f,l,t⟩ := distinguish e n
    exact t (congrArg Prod.fst (h f l))
  · intro h _ u
    exact Prod.ext (u _ _ h) (u _ _ (e.mirror h))

theorem binary {r : Pos → Pos → Prop} (e : ∀ p, r p (rev p))
    (t : ByClasses r f) : Valid false f := fun p => .inr (t _ _ (e p))

end FrontierResearch.ScalarReturn.Stop
