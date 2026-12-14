import FrontierResearch.FirstUses.Rows

/-! From one unmatched name anywhere in the common output to a displaced
enclosing bracket. The original words and both substitutions are arbitrary. -/
namespace FrontierResearch.FirstUses.Enclosure
open Labels Rows
set_option autoImplicit false
variable {A B : Type} {i j k n b : Nat} {s t : Bool}

variable {w u : W A} {f g : A → W B} {v q r : W B}

/-- The whole word or the contents of a bracket at any depth. -/
inductive Part (u : W A) : W A → Prop where
  | self : Part u u
  | down {i s z w} : read w i = some (s,z) → Part u z → Part u w

/-- Some bracket in v, at the top level or nested, with q as its contents. -/
def Has (v q : W B) := ∃ r i s, Part r v ∧ read r i = some (s,q)

theorem shorter (h : Part u w) : height u ≤ height w := by
  induction h with
  | self => exact Nat.le_refl _
  | down e _ ih =>
    have := heightRead e
    omega

theorem transPart {z : W A} (h : Part u w) (k : Part w z) : Part u z := by
  induction k with
  | self => exact h
  | down e _ ih => exact .down e ih

theorem under {z : W B} (hz : Part z v) (e : read z i = some (s,q)) : Part q v :=
  transPart (.down e .self) hz

/-- All occurrences with the given first image have a different second image. -/
def Miss (f g : A → W B) (w : W A) (q : W B) :=
  ∀ u, Has w u → subst f u = q → subst g u ≠ q

/-- A pair of chains surrounding some bracket containing q. -/
def Spread (f g : A → W B) (b : Nat) (v q : W B) :=
  ∃ z i s r, Part z v ∧ read z i = some (s,r) ∧ Part q r ∧
    (Split f g b z s i r ∨ Split g f b z s i r)

theorem lift {z : W B} (e : read v i = some (s,z))
    (h : Spread f g b z q) : Spread f g b v q := by
  obtain ⟨m, j, t, r, inc, a⟩ := h
  exact ⟨m, j, t, r, .down e inc, a⟩

theorem atTop (hf : Bounded f b) (hg : Bounded g b) (ef : subst f w = v)
    (eg : subst g w = v) (e : read v i = some (s,r)) (big : b < height r + 1)
    (hq : Part q r) :
    Spread f g b v q ∨ ∃ u, Has w u ∧ subst f u = r ∧ subst g u = r := by
  have h := e
  rw [← ef] at h
  obtain ⟨j, y, a, d, eq⟩ := preimage hf h big
  by_cases k : place f w j = place g w j
  · have n := image g a
    rw [eg, ← k, d, e] at n
    exact Or.inr ⟨y, ⟨w,j,s,.self,a⟩, eq, (congrArg Prod.snd (Option.some.inj n)).symm⟩
  have p := eitherWay hf hg ef eg a k
  rw [d, eq] at p
  exact Or.inl ⟨v,i,s,r,.self,e,hq,p⟩

theorem subMiss (m : Miss f g w q) (h : Has w u) : Miss f g u q := by
  obtain ⟨z, i, p, partZ, e⟩ := h
  rintro y ⟨r, j, t, partR, a⟩
  exact m y ⟨r, j, t, transPart partR (under partZ e), a⟩

theorem nested {z : W B} (hf : Bounded f b) (hg : Bounded g b)
    (ef : subst f w = v) (eg : subst g w = v) (m : Miss f g w q)
    (big : b < height q + 1) (partZ : Part z v)
    (e : read z i = some (s,q)) : Spread f g b v q := by
  induction partZ generalizing w with
  | self =>
    rcases atTop hf hg ef eg e big (.self (u := q)) with h|⟨u, a, x, y⟩
    · exact h
    exact False.elim (m u a x y)
  | down a k ih =>
    have z := under k e
    have := shorter z
    rcases atTop hf hg ef eg a (by omega) z with h|⟨u, hu, x, y⟩
    · exact h
    exact lift a (ih x y (subMiss m hu))

theorem main (hf : Bounded f b) (hg : Bounded g b)
    (ef : subst f w = v) (eg : subst g w = v) (m : Miss f g w q)
    (big : b < height q + 1) (occ : Has v q) : Spread f g b v q := by
  obtain ⟨z, i, s, hz, e⟩ := occ
  exact nested hf hg ef eg m big hz e

theorem distances (hf : Bounded f b) (hg : Bounded g b) (h : Spread f g b v q) :
    ∃ z i s r, Part z v ∧ read z i = some (s,r) ∧ Part q r ∧
      height q + 1 ≤ (i+1) * b ∧ height q + 1 ≤ (width z - i) * b := by
  obtain ⟨z,i,s,r,hz,e,inc,a⟩ := h
  refine ⟨z,i,s,r,hz,e,inc,?_⟩
  have := shorter inc
  rcases a with h|h
  · have := broad hf hg h
    omega
  · have := broad hg hf h
    omega

end FrontierResearch.FirstUses.Enclosure
