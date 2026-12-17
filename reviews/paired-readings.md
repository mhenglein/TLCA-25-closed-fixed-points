# Checks on the two readings

17 December 2026 · [Argument](../notes/paired-readings.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7791228433) · [First test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7791510673) · [Doubling](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7791787128)

Ordinary proofs with dependencies as in the note. Based on 81f22d7b7f65ee4f2a459b838f29bb889f8edec5 in the research branch. No proof of separation for the program with unrestricted trials. No conclusion about a new attainable count.

## Adversarial checks

* One initial conjecture required two different direct neighbours of R. It missed unequal positive front counts. Independent review confirmed the two-child example with a repeated neighbour and the additional case of a match between prints. In the inert case the index that splits the two routes can be earlier than the only neighbour.
* A slot comparison must use **one** endpoint within the two budgets. The exact criterion exempts the dark and inert slots from the bound. They do have ordinary finite joins in the intended application. Counting a long evaluation of a back as free would not give a sufficient condition for a whole-term bound.
* Independent checks of the written proof examined the Scott successor, the two readings before the field is finished and the shared exterior steps. The necessity argument applies to both paths even though the two initial readings need not have matching additive weights. The completion argument was clarified. The argument does not silently change index conventions during an evaluation.
* Two readers checked the symmetric gate and application of the shift test. The shift is required on the specified histories. A join costing n on x need not give an equally priced return from R to the specified developed spelling. The extra n at an arbitrary endpoint was retained. The old forward-cut and gate repair arguments cited in the note are ordinary proof dependencies.
* A first independent control used the J field with a mutable key. The final §5 control uses a first-field switch and a J field with only Ω prints. Two checks on the written version confirmed the last tag, the common old child and the two lower bounds. A suggested strengthening adds the outer F layer in §5. Its first old choice just puts the two former readings one level deeper. The template inside H can advance before the opening. This does not exhibit any approved trial in §3. The counterexample fixes the incoming histories, and a change to the choice of join is outside its conclusion.

## Finite controls

From the repository root with Python 3.12.4, no seed or external input, run

```sh
python3.12 experiments/paired-readings/trace.py | diff - results/paired-readings/check.json
```

[Script](../experiments/paired-readings/trace.py) and [output](../results/paired-readings/check.json). The direct finite calculation builds the rows with zero through two children, independently choosing the two front counts. It propagates both possible equalities of positions, across all assignments of valid levels and symmetric reflexive light relations at four levels, for each filler convention. All 2,674 cases agreed with the formula. The 47 additional successes with dark fillers were classified after testing the other cases. This is a bounded check. The argument for unrestricted sizes is in §1.

The term check uses the existing de Bruijn and fresh-name substitutions, compared at each contraction. It tests the guarded halves, decoding at zero and one, L, C, the exposure of P, the tag paths and the two arms with both old U slots for (d,j) equal to (1,1), (2,2), (3,2) and (1,3). It made 461 literal contractions across the tests and checked 18 terminal copies. The development run initially omitted the identity on the G head in the P installation. The assertion caught the missing step, restored in the final script. The program does not search arbitrary common reducts, check the price lower bound, or run the additional outer F layer. Those are arguments on paper.

SHA-256 for replay

```
48f18c27b68400fbd4535c25bd20fcb01e7ae0deafd49d34a5d56c7eeb6b6f3a  experiments/paired-readings/trace.py
3cc72e88dfae28b8bb726440aa2520020ddf90c380d0c9e15776489420ee9edf  experiments/history-cycles/trace.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  experiments/regular-separation/probe.py
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  experiments/fixed-descent/control.py
056a27038d282fc8ac80ffcf56ccdaf3a139d291ce1720b3c90449f62eb48b26  results/paired-readings/check.json
```

## Lean stdin

Does the forced recursion for different positions with inert fillers really require the second direct neighbour or the indicated other pair of indices? Number the addresses from 1, with 0 reserved for the old input. V marks valid addresses and E is the match predicate. Diff is the necessary recursion at the first unequal counts, after skipping identical choices. The constructors record the comparison at the later old position with some t and the direct or recursive comparison at the earlier one with i. Given a first positive neighbour j, the last theorem gives the alternatives. It does not need the fact j is a neighbour. This checks the inference **from** that recursion. Deriving the recursion, realizing the converse and reading β costs are outside this test.

The following passed with `lake env lean --stdin` from formal, Lean 4.33.1 and one thread. The dependencies reported for Fork.alternatives were propext, Classical.choice and Quot.sound. No full formal build.

```lean
import Std
namespace Fork
-- A split with unequal positions, for inert fillers. 0 is the old token.
inductive Diff (V : Nat → Prop) (E : Nat → Nat → Prop) : Nat → Nat → Nat → Prop
  | direct {k x y i t} : k ≤ i → i < t → V i → V t → E y t → E x i →
      Diff V E k x y
  | deeper {k x y i t} : k ≤ i → i < t → V i → V t → E y t →
      Diff V E (i+1) x i → Diff V E k x y
  | swap {k x y} : Diff V E k y x → Diff V E k x y

variable {V : Nat → Prop} {E : Nat → Nat → Prop}
theorem obstruction {j : Nat}
    (pin : ∀ x i, (x = 0 ∨ V x) → x < j → x < i → V i → E x i → i = j)
    {k x y : Nat} (d : Diff V E k x y)
    (hx : x = 0 ∨ V x) (hy : y = 0 ∨ V y)
    (a : x < k) (b : y < k) (u : x < j) (v : y < j) : False := by
  induction d with
  | direct h l vi vt yt xi =>
    have := pin _ _ hy v (by omega) vt yt
    have := pin _ _ hx u (by omega) vi xi
    omega
  | deeper h l vi vt yt _ ih =>
    have := pin _ _ hy v (by omega) vt yt
    exact ih hx (.inr vi) (by omega) (by omega) u (by omega)
  | swap _ ih => exact ih hy hx b a v u

theorem alternatives {j : Nat} (hj : 0 < j) (d : Diff V E 1 0 0) :
    (∃ i, 0 < i ∧ V i ∧ E 0 i ∧ i ≠ j) ∨
    (∃ i q, 0 < i ∧ i < j ∧ i < q ∧ V i ∧ V q ∧ E i q ∧ q ≠ j) := by
  apply Classical.byContradiction
  intro h
  refine obstruction (j := j) ?_ d (.inl rfl) (.inl rfl) (by decide) (by decide) hj hj
  intro x i xok xj xi vi e
  apply Classical.byContradiction
  intro ne
  by_cases h0 : x = 0
  · subst x
    exact h (.inl ⟨i, xi, vi, e, ne⟩)
  · exact h (.inr ⟨x, i, by omega, xj, xi, xok.resolve_left h0, vi, e, ne⟩)
#print axioms Fork.alternatives
end Fork
```
