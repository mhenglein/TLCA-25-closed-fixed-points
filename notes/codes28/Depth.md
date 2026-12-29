# Depth · Lean input

28 December 2026 · [ordinary argument](wait.md) · [axioms](../../results/codes28/Depth.txt)

This argument is on a type of classes. The path description, zero conditions, cancellation of reader updates on their range, implementation on codes and coverage of outputs are the explicit Data hypotheses. The list installation, λ syntax and instantiation are ordinary arguments. No separation or two-class conclusion follows from this input.

SHA-256 `bfb4d09d592ec1bbea2ababf194968772fcc8451a52d131c083104df972779e3`

```lean
import FrontierResearch

/- Work on classes. The path hypothesis is one direction of the packet calculation.
   It does not impose a least fixed point for the equation on the kernel. -/
namespace CodeDepth
variable {α : Type} {T C H : α → α} {Z : α → Prop} {x y : α}

def Image (T : α → α) (x : α) := ∃ y, T y = x

inductive Walk (T C : α → α) (Z : α → Prop) : α → α → Prop where
  | stay (x : α) : Walk T C Z x x
  | fixed {x y : α} : T x = x → T y = y → C x = C y → Walk T C Z x y
  | wait {x y : α} : Z x → Z y → Walk T C Z x y
  | advance {x y : α} : C x = C y → Walk T C Z (T x) (T y)
  | append {x y z : α} : Walk T C Z x y → Walk T C Z y z → Walk T C Z x z

structure Data (T C H : α → α) (Z : α → Prop) : Prop where
  paths : ∀ {x y}, C x = C y → Walk T C Z x y
  miss : ∀ {z}, Z z → ¬ Image T z
  short : ∀ {z w}, Z z → Image T w → T z ≠ T w
  inject : ∀ {a b}, Image T a → Image T b → T a = T b → a = b
  law : ∀ x, H (C x) = C (T x)
  allCodes : ∀ z, ∃ w, H z = C w

variable (d : Data T C H Z)
include d

theorem first (h : Walk T C Z x y) (a : Image T x) : Image T y := by
  induction h with
  | stay => exact a
  | fixed _ q _ => exact ⟨_,q⟩
  | wait p _ => exact False.elim (d.miss p a)
  | advance => exact ⟨_,rfl⟩
  | append _ _ u v => exact v (u a)

omit d in
theorem clean (h : Walk T C Z x y) (a : ¬ Z x) (m : ¬ Image T x) : x = y := by
  induction h with
  | stay => rfl
  | fixed p _ _ => exact False.elim (m ⟨_,p⟩)
  | wait p _ => exact False.elim (a p)
  | advance => exact False.elim (m ⟨_,rfl⟩)
  | append _ _ u v =>
    cases u a m
    exact v a m

-- One step back in the same code class as a prescribed predecessor.
theorem liftPath {u : α} (h : Walk T C Z x y) (i : Image T u) (e : T u = x) :
    ∃ v, Image T v ∧ T v = y ∧ C v = C u := by
  induction h generalizing u with
  | stay => exact ⟨u,i,e,rfl⟩
  | @fixed a b p q k =>
    have l := d.inject i ⟨_,p⟩ (e.trans p.symm)
    subst u
    exact ⟨b,⟨b,q⟩,q,k.symm⟩
  | wait p _ => exact False.elim (d.miss p ⟨u,e⟩)
  | @advance a b q =>
    by_cases ha : Image T a
    · have eq := d.inject i ha e
      exact ⟨b,first d (d.paths q) ha,rfl,q.symm.trans (congrArg C eq.symm)⟩
    · have z : ¬ Z a := fun t => d.short t i e.symm
      have ab := clean (d.paths q) z ha
      exact ⟨u,i,e.trans (congrArg T ab),rfl⟩
  | append _ _ l r =>
    obtain ⟨v,j,p,a⟩ := l i e
    obtain ⟨w,k,q,b⟩ := r j p
    exact ⟨w,k,q,b.trans a⟩

theorem cancel (i : Image T x) (j : Image T y) (h : C (T x) = C (T y)) :
    C x = C y := by
  obtain ⟨v,k,r,e⟩ := liftPath d (d.paths h) i rfl
  exact e.symm.trans (congrArg C (d.inject k j r))

theorem square (h : H (H (H x)) = H (H (H y))) : H (H x) = H (H y) := by
  obtain ⟨u,l⟩ := d.allCodes x
  obtain ⟨v,r⟩ := d.allCodes y
  rw [l,r,d.law,d.law,d.law,d.law] at h
  rw [l,r,d.law,d.law]
  exact cancel d ⟨_,rfl⟩ ⟨_,rfl⟩ h

theorem backwards (p : H (C x) = C x) :
    ∃ y, T y = x ∧ C y = C x ∧ H (C y) = C y := by
  have eq := (d.law x).symm.trans p
  have i : Image T x := first d (d.paths eq) ⟨_,rfl⟩
  obtain ⟨y,_,r,e⟩ := liftPath d (d.paths eq) i rfl
  exact ⟨y,r,e,by rw [e,p]⟩

theorem history (p : H (C x) = C x) :
    ∃ v : Nat → α, v 0 = x ∧ (∀ n, T (v (n+1)) = v n) ∧ (∀ n, C (v n) = C x) := by
  let S := {a : α // C a = C x}
  have prior (a : S) : ∃ b : S, T b.val = a.val := by
    obtain ⟨z,r,e,_⟩ := backwards d (x := a.val) (by rw [a.property,p])
    exact ⟨⟨z,e.trans a.property⟩,r⟩
  let v : Nat → S := Nat.rec (motive := fun _ => S) ⟨x,rfl⟩
    (fun _ a => Classical.choose (prior a))
  exact ⟨fun n => (v n).val,rfl,fun n => Classical.choose_spec (prior (v n)),
    fun n => (v n).property⟩

#print axioms liftPath
#print axioms cancel
#print axioms square
#print axioms history
end CodeDepth
```
