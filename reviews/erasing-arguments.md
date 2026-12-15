# Review of argument erasure on branching templates

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7741883413) · [Note](../notes/erasing-arguments.md) · [Checks](../experiments/erasing-arguments/trace.py) · [Results](../results/erasing-arguments/trace.json)

## Scope and adverse tests

* This extends [Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/ac2b4c98cfff9db0a9ce2421c83d6ab0f1bee0b6/notes/route-c-composition.md) and uses the [general erasure lemma](../notes/guarded-arguments.md#2-a-general-erasure-lemma). The single prefix test including the constant zero instance already follows from Route C. The older [two-sided result](../research/claims/C032.md) needs a fixed precomposition. The argument passing here allows arbitrary row operations under the indicated open premise. The result does not assume a particular classifier, a decision procedure for the open premise or a delay estimate.
* In reviewing the first lifting argument we checked that calling a partially applied marked function does not authorize a β to η inference. The final argument starts with full lists inside explicit abstractions. Right readings cover the expanded tuple initially. Recovery on raw inputs costs one additional iterate. The same issue requires adjustment of G even when the displayed F is constant.
* The protected equation strengthens a nonconstant family to a closed injection **in this setting**. Independent review proposed cofinal stages with no proper closed zero, simplified them to the three-binder D₀, then checked the remaining overlap at the entire operator. A changed label alone is harmless because the imposed equation discards it. The recursion theorem is used on indices for total bounded tests with the actual syntax of the wait, even though the predicate searched for is only c.e.
* A separate review tested nested labels in the bare generator. Using two common terminal names would give no way to restore different calls containing different buried cuts. The proof uses one name per maximal site, including both kinds of mixed labels. Each time a single side of the join is read, cuts are made also inside larger marks from the other side. A further check of the final text included backward histories with different X at different generations.
* The attempted replacement of an arbitrary frontier by independent inputs failed. The idempotent example in §6 has a dependent leaf that stays without weak head normal form under every substitution. A specialized argument erases x. No generic iterate can. Independent review confirmed the open failure. The literal tree observation on two axes is valid, while omissions on two axes do not transfer.
* Thus neither private dependence inside a zero nor two inequivalent solutions with no leading binder have been turned into varying arguments. The question about an unrestricted count above one is open.

## Finite checks

Base d37f20b74cb3871794285cc4c07ffc37a2125020 plus the four scoped files. Use `python3.12 -B experiments/erasing-arguments/trace.py` from the checkout, CPython 3.12.4, no random choices. Each of 1586 contractions checks both [index substitution](../experiments/regular-separation/probe.py) and [fresh names](../experiments/fixed-descent/control.py).

1. Test n = 0,…,5 with two finite programs, always miss and hit at positive n. Check the unique initial redex, the proper prefixes and the program result at free c,d. These are control programs. No enumeration of equational proofs is performed.
2. Use I, K and Ω for F and all 36 pairs of six labels each, including open terms, nested calls and divergent terms. Verify the mixed contraction to Q I applied to the second bare call.
3. In 16 row instances compare the translated terms with the direct reading under an extra binder. Include two dropped coordinates, a kept field containing a call and solution-dependent updates. Test the fixed term, idempotence and open normal result of §6 and both axis specializations. Syntactic normalization here skips literal Ω. The step limit of 500 per normalization was never reached.

## Lean test

If an intertwining map only has a section **on outputs**, does erasure at depth r suffice at depth r+1 on all inputs? The following passed `lake env lean --stdin` from formal/ with Lean 4.33.1 and one thread. The reported axiom dependency of extra was `propext`. This checks the composition argument only. In particular the untyped β proofs, the recursion theorem application and the passage to open erasure are ordinary.

```lean
-- If a long decoding has only a section on outputs, how many steps are needed?
universe u v
def power {X : Type u} (f : X → X) : Nat → X → X
  | 0, x => x
  | n+1, x => power f n (f x)
theorem lift {X : Type u} {Z : Type v} (f : X → X) (l : Z → Z)
    (d : Z → X) (law : ∀ z, d (l z) = f (d z)) (n : Nat) (z : Z) :
    d (power l n z) = power f n (d z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp only [power, ih, law]
theorem extra {X : Type u} {Z : Type v} (f : X → X) (l : Z → Z)
    (d : Z → X) (law : ∀ z, d (l z) = f (d z))
    (sectionOut : ∀ x, ∃ z, d z = f x)
    (indep : X → Prop) (r : Nat)
    (lost : ∀ z, indep (d (power l r z))) :
    ∀ x, indep (power f (r+1) x) := by
  intro x
  obtain ⟨z, hz⟩ := sectionOut x
  rw [power, ← hz, ← lift f l d law]
  exact lost z
#print axioms extra
```
