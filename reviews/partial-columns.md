# Review of the partial column assignments

16 December 2026 · [Proof note](../notes/partial-columns.md) · [Question](../research/questions/Q001.md)

**Status.** The two tests with n anchors are equivalences. Neither supplies separation for n > 1. The infinite supply of extra solutions is for the specified partial assignment dispatch. It does not apply to all realizers of its abstract kernel. All proofs about the count in this note are ordinary mathematical arguments.

## Independent checks and dependencies

* Two independent readers checked the equality formula and representation. The reading σp on kernel paths is needed before assigning colors to C. The proof uses no cancellation of σ on E. The extra decoder field records the predecessor value, since the first one only gives the next value. The second reader also checked the padding, last edge of each cycle, the inverse of the A006 shift extended by waiting and the **saturated** image in (10). The termination argument for term construction concerns printing a program, without running its waiting instructions.
* A third reader independently checked the productive and pending cases. The finite path needs the smaller joins of [C021](../research/claims/C021.md), including those between actual endpoint programs. An arbitrary extensionally correct decoder within the binder would not suffice. The printer applies the decoded open program to all three constructors, keeping the computation open through the comparison with the formal heads. The fresh test must be made on the operator immediately before the final operand. A rigid head on an actual closed last operand alone would not justify separation. The reader also checked the index order in (9).
* A reader checked the deadline argument and proposed the isolated-pair version in §8. I checked the two projections on the whole finite batch of candidate wrappers, including arbitrary last fields and names outside the successor image. The second equality comes directly from (11). The reader identity P(σa)=V(a) alone gives no formula for P(a) at such a name. The exposed W tag has two arguments at its inner rigid head, whereas C has one, and application of the argument of W to I returns I. Thus tests on W really are isolated, and ignoring the last field of the wrapper does not give the sufficient condition for the unbounded searches.
* For the changed reader, a direct test on the repository's literal classifier establishes loss of the input for every constant function. Application of the second selector is an instance. This control uses no theorem about the runtime of the priority search.

The literal self-reference and interpretation arguments use the [C021 kernel](../research/claims/C021.md), [finite syntax construction](../research/approaches/A048.md#2-arrange-the-list-after-running-the-procedure), [dispatch](../notes/represented-actions.md#1-the-representation), and [feedback argument](../notes/congruence-feedback.md#2-extra-links-that-pay-for-themselves). The tests for the comparison family use [the two inputs](../notes/closed-choices.md#2-why-the-tests-can-be-repeated). The representation on arbitrary names uses the stated [A006 graph and extension](../research/approaches/A006.md). The inverse permutation in §5 uses the action on a represented subset, without assuming it acts as desired on all classes.

## Finite controls

From the repository root using Python 3.12.4,

```sh
python3.12 experiments/partial-columns/trace.py
python3.12 experiments/partial-columns/cycles.py
```

* [Trace program](../experiments/partial-columns/trace.py) and [output](../results/partial-columns/trace.json). The 16 probes and 45 drivers use the literal classifier forest from the [open payload control](../experiments/open-payloads/trace.py) with a test list. The program compares named and index substitutions at each of 192 and 1,035 contractions respectively, including open arguments and Ω. It tests all four pending states, the fresh head and the indicated successor. The drivers use k = 1 through 5, e = 1,2,5, and a cyclic update ending with an Ω application. This does not simulate the full enumerator or all reducts. In 729 finite fragments, the closure by matching represented B inputs agrees with the intersection of all compatible equivalences on the three names containing successor discrepancies. The fixed counts 0 through 3 have frequencies 26, 660, 42, 1. These are finite graphs where the λ fixed point theorem does not apply.
* [Cycle program](../experiments/partial-columns/cycles.py) and [output](../results/partial-columns/cycles.json). The 1,728 three-column instruction graphs with two anchors, a divergence option and edge weights 0,1,3 were tested in all six discovery orders. An independent path walk in the complete graph checks the output, including formal height above a divergent column, every edge equation, and one break on exactly each cycle. The 10,368 cases used 0 through 3 breaks with frequencies 2,592, 5,670, 1,944, 162. This is a finite control of §7 only.

## Lean tests on stdin

Lean 4.33.1, single thread, `lake env lean --stdin` from `formal/` in each case. No files added to the formal library.

**Does the discrepancy relation give exactly the kernel on the data?** In this test B means β-equivalence, K means equality after applying J, and C is the constructor of §1. The Kit assumes the required compatibility, cancellation and least-kernel property. The equivalence generated by single β steps agrees with the one using B because finite conversions compose after applying the reading. The result `PartialColumns.exactLabels` used only `propext`.

```lean
namespace PartialColumns
variable {T : Type}
structure Kit (T : Type) where
  B : T → T → Prop
  K : T → T → Prop
  D : Nat → Nat → Prop
  A : Nat → T
  C : T → T
  p : T → Nat
  s : Nat → Nat
  br : Equivalence B
  kr : Equivalence K
  sub : ∀ {x y}, B x y → K x y
  same : ∀ {i j}, D i j → K (A i) (A j)
  pair : ∀ x, K (C x) (A (s (p x)))
  minimal : ∀ R : T → T → Prop, Equivalence R →
    (∀ {x y}, B x y → R x y) →
    (∀ {i j}, D i j → R (A i) (A j)) →
    (∀ x, R (C x) (A (s (p x)))) → ∀ {x y}, K x y → R x y
  ainj : ∀ {i j}, B (A i) (A j) → i = j
  dis : ∀ {i x}, ¬ B (A i) (C x)
  cancel : ∀ {x y}, B (C x) (C y) ↔ K x y
  pa : ∀ i, p (A i) = i
  pc : ∀ x, p (C x) = s (p x)
  compat : ∀ {i j}, D i j → D (s i) (s j)
variable (k : Kit T)

def E (i j : Nat) : Prop := ∀ R : Nat → Nat → Prop, Equivalence R →
  (∀ {a b}, k.D a b → R a b) →
  (∀ {x y}, k.B x y → R (k.s (k.p x)) (k.s (k.p y))) → R i j

theorem liftK {R : Nat → Nat → Prop} (r : Equivalence R)
    (d : ∀ {a b}, k.D a b → R a b)
    (h : ∀ {x y}, k.B x y → R (k.s (k.p x)) (k.s (k.p y)))
    {x y} (e : k.K x y) : R (k.s (k.p x)) (k.s (k.p y)) := by
  refine k.minimal (fun x y => R (k.s (k.p x)) (k.s (k.p y))) ?_ h ?_ ?_ e
  · exact ⟨fun _ => r.refl _, fun q => r.symm q, fun q w => r.trans q w⟩
  · intro i j a
    rw [k.pa,k.pa]
    exact d (k.compat a)
  · intro z
    rw [k.pc,k.pa]
    exact r.refl _

def Has (R : Nat → Nat → Prop) (j : Nat) (x : T) :=
  (∃ i, k.B x (k.A i) ∧ R i j) ∨ (∃ u, k.B x (k.C u) ∧ R (k.s (k.p u)) j)
theorem exactLabels {i j} : k.K (k.A i) (k.A j) ↔ E k i j := by
  constructor
  · intro eq R r d h
    have a (n) : Has k R j (k.A n) ↔ R n j := by
      constructor
      · rintro (⟨m,u,v⟩ | ⟨m,u,v⟩)
        · exact (k.ainj u).symm ▸ v
        · exact (k.dis u).elim
      · exact fun t => .inl ⟨_,k.br.refl _,t⟩
    have equiv (x y) (b : k.B x y) : Has k R j y → Has k R j x := by
      rintro (⟨m,u,v⟩ | ⟨m,u,v⟩)
      · exact .inl ⟨_,k.br.trans b u,v⟩
      · exact .inr ⟨_,k.br.trans b u,v⟩
    have u : Has k R j (k.A i) ↔ Has k R j (k.A j) := by
      refine k.minimal (fun x y => Has k R j x ↔ Has k R j y)
        ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩ ?_ ?_ ?_ eq
      · intro x y b
        exact ⟨equiv y x (k.br.symm b),equiv x y b⟩
      · intro x y b
        rw [a,a]
        exact ⟨r.trans (r.symm (d b)),r.trans (d b)⟩
      · intro x
        rw [a]
        constructor
        · rintro (⟨m,b,v⟩ | ⟨m,b,v⟩)
          · exact (k.dis (k.br.symm b)).elim
          · exact r.trans (liftK k r d h (k.cancel.mp b)) v
        · exact fun v => .inr ⟨_,k.br.refl _,v⟩
    exact (a i).mp (u.mpr ((a j).mpr (r.refl _)))
  · intro eq
    apply eq (fun m n => k.K (k.A m) (k.A n))
      ⟨fun _ => k.kr.refl _,fun a => k.kr.symm a,fun a b => k.kr.trans a b⟩ k.same
    intro x y h
    exact k.kr.trans (k.kr.symm (k.pair x))
      (k.kr.trans (k.sub (k.cancel.mpr (k.sub h))) (k.pair y))

#print axioms exactLabels
end PartialColumns
```

**Does any constant selector erase the input of the actual C021 term?** The result `FrontierResearch.Stages.losesInput` used `propext` and `Quot.sound`. No assumptions on the list or term normalization.

```lean
import FrontierResearch.Stages
namespace FrontierResearch.Stages
open T
local infixl:70 " ·ₗ " => T.app

theorem erased (c : Data) (M U : Closed) :
    Beta (classifier c ·ₗ M ·ₗ const U)
      (sub (plug (const U)) (fAt c 0) ·ₗ U ·ₗ sub (plug (const U)) (gAt c 0)) := by
  have step : Beta (classifier c ·ₗ M) (Shorten.out (body c) M) := Beta.root
  rw [outBody] at step
  refine .trans (.app step .refl) (.trans .root ?_)
  simp only [item,stage,op,w,a,sub,cancel]
  exact .app (.app .refl (constApply U M)) .refl

theorem losesInput (c : Data) (M N U : Closed) :
    Beta (classifier c ·ₗ M ·ₗ const U) (classifier c ·ₗ N ·ₗ const U) :=
  .trans (erased c M U) (.symm (erased c N U))

#print axioms losesInput
end FrontierResearch.Stages
```

The first test is an abstract implication, and the second checks a concrete special obstruction. They do not check the positive realizations or any unrestricted count.
