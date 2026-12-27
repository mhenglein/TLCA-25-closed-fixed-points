# unit-witness / Check.lean

[Historical input and replay instructions](../../README.md#replay). Extract with the original name. Some inputs are fragments or failed attempts.

```lean
import Init
namespace InverseTest
universe u v
variable {M : Type u} {X : Type v}

structure Laws (p : M → M → M) (e z : M) : Prop where
  assoc : ∀ a b c, p (p a b) c = p a (p b c)
  el : ∀ a, p e a = a
  er : ∀ a, p a e = a
  zl : ∀ a, p z a = z
  zr : ∀ a, p a z = z
  idem : ∀ a, p a a = a → a = e ∨ a = z
  diff : e ≠ z
-- Can an arbitrary state Y with read Y = R (Y I) hide another fixed
-- tuple? Can a one-sided inverse fail to be a unit here?
universe w
variable {A : Type w} {p : M → M → M} {e z : M}

theorem flipUnit (h : Laws p e z) {a b : M} (ab : p a b = e) : p b a = e := by
  have id : p (p b a) (p b a) = p b a := by
    rw [h.assoc, ← h.assoc a, ab, h.el]
  rcases h.idem _ id with good | bad
  · exact good
  · have bz : b = z := by
      calc
        b = p b (p a b) := by rw [ab,h.er]
        _ = z := by rw [← h.assoc,bad,h.zl]
    rw [bz,h.zr] at ab
    exact (h.diff ab.symm).elim

-- A is unrestricted, and there is no assumption K (read u) = u.
def RawFixed (p : M → M → M) (H : M → X) (W : X → M)
    (K : M → A) (read : A → M) (x : X) (u : A) :=
  x = H (p (W x) (read u)) ∧ u = K (p (p (read u) (W x)) (read u))

theorem lifted (h : Laws p e z) {H : M → X} {W : X → M}
    {K : M → A} {read : A → M} (ret : ∀ m, read (K m) = m)
    {v : M} (hi : p (W (H e)) v = e) (x : X) (u : A) :
    RawFixed p H W K read x u ↔ (x = H z ∧ u = K z) ∨ (x = H e ∧ u = K v) := by
  have lo := flipUnit h hi
  constructor
  · rintro ⟨hx,hu⟩
    have hy := congrArg read hu
    rw [ret] at hy
    have back : u = K (read u) := hu.trans (congrArg K hy.symm)
    have id : p (p (W x) (read u)) (p (W x) (read u)) = p (W x) (read u) := by
      rw [h.assoc, ← h.assoc (read u), ← hy]
    rcases h.idem _ id with good | bad
    · rw [good] at hx
      rw [hx] at good
      have uv : read u = v := by
        calc
          read u = p (p v (W (H e))) (read u) := by rw [lo,h.el]
          _ = v := by rw [h.assoc,good,h.er]
      exact .inr ⟨hx,back.trans (congrArg K uv)⟩
    · rw [bad] at hx
      rw [h.assoc,bad,h.zr] at hy
      exact .inl ⟨hx,back.trans (congrArg K hy)⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · simp only [RawFixed,ret,h.zr,h.zl,and_self]
    · simp only [RawFixed,ret,hi,lo,h.el,and_self]

theorem separated (h : Laws p e z) {K : M → A} {read : A → M}
    (ret : ∀ m, read (K m) = m) {a v : M} (hi : p a v = e) : K z ≠ K v := by
  intro eq
  have zv := congrArg read eq
  rw [ret,ret] at zv
  rw [← zv,h.zr] at hi
  exact h.diff hi.symm

#check flipUnit
#check lifted
#check separated
#print axioms flipUnit
#print axioms lifted
#print axioms separated
end InverseTest

```
