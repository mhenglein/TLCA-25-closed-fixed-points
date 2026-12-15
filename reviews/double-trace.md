# Review of two-copy trace tests

15 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7737826477) · [Proof](../notes/double-trace.md) · [Checks](../experiments/double-trace/trace.py) · [Output](../results/double-trace/trace.json)

## Route and limits

Start at a join for X X = X with an unresolved identity test. Try to account for both copies, including the second run after the last rigid visit of the first. Require the accounting to add information on the same proof even when the graph is ambiguous. Try dropping either copy. Then allow more than two and try to eliminate the proof restriction. Check which parts depend on seeing a normal form.

* The total multiset equation requires counting the final visit to the variable. Keeping only the first display would miss charges in the second copy. The ordered version at two copies explains the boundary. Signed prices only use the combined equality.
* One early fixture with an unused field was inconclusive on prices that counted only applications. Two variable positions supplied a certificate. To rule out **all** nonnegative prices with one copy missing, the final construction also shares the origin of the two lookups of D across initial and field code. A previous version using separate syntax missed exactly one required lookup.
* Independent review checked the hierarchy proof, including the right r and full traversal of M. An initial witness used k visits to the missing field. The count k−1 suffices and dropping one more fails at r. In the discarded example one needs k visits since no leaf is omitted.
* A second review checked the generalization. Keep the environments from the entire earlier path. The end of a substituted segment is determined by the display **in isolation**, even if the continuation is now a pop or a lookup. This applies also to aliases within nonnormal N. The proof makes the limitation at equal weak head trees explicit.
* A final independent read checked the interaction of the two identity traces, including the pending argument during traversal of M, the signed example and the segment simulation. No additional hypothesis or error was found.
* Partial classification concerns the promise restricted by the existence of certificates. To make the search invariant, dovetail also over conversions to the tested representative. Nontermination of this search gives no negative evidence. The equality of weak head trees is used only to exclude the proposed route to the finite-count contradiction.

## Experiments

Run `python3.12 -B experiments/double-trace/trace.py` at the repository root with the standard library. It uses the [word implementation](../experiments/diagonal-choices/trace.py) with [independent substitutions](../experiments/regular-separation/probe.py) and the [application graph](../experiments/pointed-decision/trace.py). The direct closure machine in the new script checks the expanded visit words independently of origin tracking.

* The two earlier fixtures with graph (one vertex, stop, loop) give opposite answers. At the zero, the position under the right operand's binder has positive exterior charge and passes all column comparisons. At the identity the exact word comparisons pass.
* For I, K and D the machine checks 2, 3 and 3 tree segments with 4, 6 and 3 entries respectively. K uses the template x x Ω with the argument Ω erased. D uses λv.x v with an extra reduction under the binder. These test lookups, jumps to pending closures, descent and an uninspected nonnormal subterm.
* Every ordered binary tree of sizes two through four leaves passed (1, 2 and 5 cases). Each row gives k, the two contraction counts A,B and the field cost. Test every omission by comparing the full vector, then reduce the field multiplicity by one to exhibit the shortage. For two leaves the two paths have lengths 55 and 52. Dropping both fields reduces A to 7. A first signed test charged only one dropped field and failed at the other. Charging each separately with −2 passed.
* The first fresh archive run reached the output comparison and failed on a missing `json` import. Added the import and ran the standalone comparison with the committed output.
* These finite checks use proof witnesses. They neither decide arbitrary negative conversions nor search all other proofs of a term.

## Lean

Can signed prices be used after forgetting the order of the visits? The following stdin test uses a list of positions for each column. Concatenate the leaf columns as g. The multiset equality in the proof would give the displayed permutation because the exterior visits contribute just a. No sign restriction on w is used. The first attempt assumed a library lemma about sums of permutations. The version below proves it by induction. In formal/ with the pinned toolchain and one thread the final dependency reports were `propext` for rule and `propext`, `Quot.sound` for reject. This checks only the obstruction from the multiset equality. No machine or fixedness result is formalized here.

```lean
import Std
namespace Charge
variable {A U : Type}
def cost (w : A → Int) (f : U → List A) (s : List U) :=
  ((s.flatMap f).map w).sum

theorem additive (w : A → Int) (f : U → List A) (u : U) (s : List U) :
    cost w f (u::s) = (List.map w (f u)).sum + cost w f s := by
  simp [cost]

theorem rule (w : A → Int) (f g : U → List A)
    (h : ∀ u, ((f u).map w).sum ≤ ((g u).map w).sum) (s : List U) :
    cost w f s ≤ cost w g s := by
  induction s with
  | nil => exact Int.le_refl _
  | cons u s ih =>
    rw [additive,additive]
    exact Int.add_le_add (h _) ih

theorem permCost {s t : List Int} (h : s.Perm t) : s.sum = t.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ i j => exact i.trans j

theorem reject (w : A → Int) (f g : U → List A) (a : List A)
    (h : ∀ u, ((f u).map w).sum ≤ ((g u).map w).sum)
    (pos : 0 < (a.map w).sum) (s : List U) :
    ¬(s.flatMap f).Perm (a ++ s.flatMap g) := by
  intro e
  have l := rule w f g h s
  have r := permCost (e.map w)
  rw [List.map_append,List.sum_append] at r
  unfold cost at l
  omega

#print axioms rule
#print axioms reject
end Charge
```
