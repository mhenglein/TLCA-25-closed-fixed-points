# unit-witness / lean.log

Historical output in the original run.

```text
InverseTest.flipUnit.{u} {M : Type u} {p : M → M → M} {e z : M} (h : Laws p e z) {a b : M} (ab : p a b = e) : p b a = e
InverseTest.lifted.{u, v, w} {M : Type u} {X : Type v} {A : Type w} {p : M → M → M} {e z : M} (h : Laws p e z)
  {H : M → X} {W : X → M} {K : M → A} {read : A → M} (ret : ∀ (m : M), read (K m) = m) {v : M} (hi : p (W (H e)) v = e)
  (x : X) (u : A) : RawFixed p H W K read x u ↔ x = H z ∧ u = K z ∨ x = H e ∧ u = K v
InverseTest.separated.{u, w} {M : Type u} {A : Type w} {p : M → M → M} {e z : M} (h : Laws p e z) {K : M → A}
  {read : A → M} (ret : ∀ (m : M), read (K m) = m) {a v : M} (hi : p a v = e) : K z ≠ K v
'InverseTest.flipUnit' does not depend on any axioms
'InverseTest.lifted' depends on axioms: [propext]
'InverseTest.separated' does not depend on any axioms

```
