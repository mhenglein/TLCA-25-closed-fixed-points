import FrontierResearch.FirstUses.Labels

/-! Within one word a displaced bracket forces two chains of brackets
with the same sign. At each step the two contents come from one word. -/
namespace FrontierResearch.FirstUses.Rows
open Labels
set_option autoImplicit false
variable {A B : Type} {i j k n b : Nat} {s t : Bool}

variable {w u : W A} {f g : A → W B} {v r : W B}

/-- A chain of n steps, ending at a bracket whose height is at most b.
    Each pair of consecutive contents comes from a common expression
    under the two given substitutions. -/
inductive Chain (f g : A → W B) (b : Nat) (p : Nat → Nat → Prop)
    (v : W B) (s : Bool) : Nat → W B → Nat → Prop where
  | stop {i x} : read v i = some (s,x) → height x + 1 ≤ b → Chain f g b p v s i x 0
  | step {i j x y n} : read v i = some (s,x) → p i j →
      (∃ u, subst f u = x ∧ subst g u = y) →
      Chain f g b p v s j y n → Chain f g b p v s i x (n+1)

variable {p : Nat → Nat → Prop}

theorem present (h : Chain f g b p v s i r n) : read v i = some (s,r) := by
  cases h with
  | stop e _ => exact e
  | step e _ _ _ => exact e

theorem long (hf : Bounded f b) (h : Chain f g b p v s i r n) :
    height r + 1 ≤ (n + 1) * b := by
  induction h with
  | stop _ z => simpa using z
  | @step _ _ x y m _ _ z _ ih =>
    obtain ⟨u, rfl, rfl⟩ := z
    have := upper hf u
    have := lower g u
    rw [Nat.succ_mul (m+1)]
    omega

theorem before (h : Chain f g b (fun x y => y < x) v s i r n) : n ≤ i := by
  induction h with
  | stop => exact Nat.zero_le _
  | step _ lt _ _ ih => exact Nat.lt_of_le_of_lt ih lt

theorem after (h : Chain f g b (fun x y => x < y) v s i r n) : i + n < width v := by
  induction h with
  | stop e _ => exact readLt e
  | step _ lt _ _ ih => omega

theorem reflectOrder (f : A → W B) (w : W A) (h : place f w i < place f w j) : i < j := by
  rcases Nat.lt_trichotomy i j with a|a|a
  · exact a
  · subst i; exact False.elim (Nat.lt_irrefl _ h)
  · exact False.elim (Nat.lt_asymm h (order f w a))

theorem move {d : Nat → Nat} (hd : ∀ {i j}, i < j → d i < d j)
    (hr : ∀ {i j}, d i < d j → i < j)
    (hp : (∀ {i j}, p i j ↔ i < j) ∨ (∀ {i j}, p i j ↔ j < i)) :
    p (d i) (d j) ↔ p i j := by
  rcases hp with h|h <;> rw [h, h] <;> exact ⟨hr, hd⟩

/-- Continue in the direction of displacement until a shallow bracket.
    The induction measure is the number of positions still available. -/
theorem walk (hf : Bounded f b) (ef : subst f w = v) (eg : subst g w = v)
    (hp : (∀ {i j}, p i j ↔ i < j) ∨ (∀ {i j}, p i j ↔ j < i))
    (z : Nat → Nat) (hz : ∀ {i j}, j < width v → p i j → z j < z i)
    (fuel : Nat) (bound : z (place f w i) < fuel)
    (e : read w i = some (s,u)) (h : p (place f w i) (place g w i)) :
    ∃ n, Chain f g b p v s (place f w i) (subst f u) n := by
  induction fuel generalizing i u with
  | zero => omega
  | succ k ih =>
    have l := image f e
    have r0 := image g e
    rw [ef] at l
    rw [eg] at r0
    have r1 := r0
    rw [← ef] at r1
    by_cases little : height (subst f u) + 1 ≤ b
    · exact ⟨0, .stop l little⟩
    by_cases next : height (subst g u) + 1 ≤ b
    · exact ⟨1, .step l h ⟨u, rfl, rfl⟩ (.stop r0 next)⟩
    obtain ⟨j, y, a, d, eq⟩ := preimage hf r1 (by omega)
    have hpj : p (place f w j) (place g w j) := by
      rw [d]
      apply (move (order g w) (reflectOrder g w) hp).2
      apply (move (order f w) (reflectOrder f w) hp).1
      rw [d]
      exact h
    have hbound : z (place f w j) < k := by
      rw [d]
      have := hz (readLt r0) h
      omega
    obtain ⟨n, chain⟩ := ih hbound a hpj
    rw [d, eq] at chain
    exact ⟨n+1, .step l h ⟨u, rfl, rfl⟩ chain⟩
def Split (f g : A → W B) (b : Nat) (v : W B) (s : Bool) (i : Nat) (r : W B) :=
  ∃ l n, Chain f g b (fun x y => y < x) v s i r l ∧
    Chain g f b (fun x y => x < y) v s i r n

theorem twoSides (hf : Bounded f b) (hg : Bounded g b)
    (ef : subst f w = v) (eg : subst g w = v) (e : read w i = some (s,u))
    (h : place f w i < place g w i) : Split g f b v s (place f w i) (subst f u) := by
  have le := image f e
  rw [ef] at le
  by_cases little : height (subst f u) + 1 ≤ b
  · exact ⟨0, 0, .stop le little, .stop le little⟩
  obtain ⟨r, hr⟩ := walk hf ef eg (p := fun a c => a < c)
    (.inl (by intros; rfl)) (fun x => width v - x)
    (by intros; omega) (width v + 1) (by omega) e h
  have old := le
  rw [← eg] at old
  obtain ⟨j, y, a, d, eq⟩ := preimage hg old (by omega)
  have lt : place f w j < place g w j := by
    have := reflectOrder g w (show place g w j < place g w i by rw [d]; exact h)
    rw [d]
    exact order f w this
  obtain ⟨l, hl⟩ := walk hg eg ef (p := fun a c => c < a)
    (.inr (by intros; rfl)) (fun x => x)
    (by intros; assumption) (place g w j + 1) (Nat.lt_succ_self _) a lt
  rw [d, eq] at hl
  exact ⟨l, r, hl, hr⟩

theorem eitherWay (hf : Bounded f b) (hg : Bounded g b)
    (ef : subst f w = v) (eg : subst g w = v) (e : read w i = some (s,u))
    (h : place f w i ≠ place g w i) :
    Split f g b v s (place f w i) (subst f u) ∨
    Split g f b v s (place f w i) (subst f u) := by
  rcases Nat.lt_or_gt_of_ne h with h|h
  · exact Or.inr (twoSides hf hg ef eg e h)
  left
  have le := image f e
  rw [ef] at le
  by_cases little : height (subst f u) + 1 ≤ b
  · exact ⟨0, 0, .stop le little, .stop le little⟩
  rw [← eg] at le
  obtain ⟨j, y, a, d, eq⟩ := preimage hg le (by omega)
  have lt : place g w j < place f w j := by
    have := reflectOrder g w (Nat.lt_of_lt_of_eq h d.symm)
    rw [d]
    exact order f w this
  have := twoSides hg hf eg ef a lt
  rw [d, eq] at this
  exact this

theorem broad (hf : Bounded f b) (hg : Bounded g b) (h : Split f g b v s i r) :
    height r + 1 ≤ (i+1) * b ∧ height r + 1 ≤ (width v - i) * b := by
  obtain ⟨l, n, hl, hn⟩ := h
  have := before hl
  have := after hn
  exact ⟨Nat.le_trans (long hf hl) (Nat.mul_le_mul_right _ (by omega)),
    Nat.le_trans (long hg hn) (Nat.mul_le_mul_right _ (by omega))⟩

end FrontierResearch.FirstUses.Rows
