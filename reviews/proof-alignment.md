# Review of fixedness proof alignment

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7741089264) · [Argument](../notes/proof-alignment.md) · [Control](../experiments/proof-alignment/trace.py) · [Output](../results/proof-alignment/trace.json)

The proofs about untyped terms are ordinary. The abstract cancellation of words was tested with Lean. The finite count in C and the unrestricted exclusion for those particular answers address different questions. Q001 remains open.

## Failure tests and repairs

* The first test was the prefix shift in [Wrapper pairs](../notes/wrapper-pairs.md#1-why-a-surviving-copy-is-insufficient). Non-erasure of an argument does not identify its final position across two paths. The shift test in §5 instead uses the displacement forced by **any** open join. Review found the restored updates could mention both the recursive variable and the outer argument, since a local variable could be hidden in the specialized shield. The proof permits both. The final displacement is obtained only after applying each specialization to the same open comparison.
* A proposed closed-zero reading of those same two terms fails. The difference is at a bound argument. Independent review identified the surviving path to that name. Following the closed edits instead yields the entire congruence class of §1. Editing the initial syntax only would miss arbitrary prefixes, for instance two copies of Ω I. One must first allow the reference solution to unfold.
* Review of the erasure step in §2 confirmed that the argument of each applied mark persists as a proper subterm up to reduction. One must allow the target letters to have been developed during a cofinal advance. Restoring a closed letter requires the argument induction, not just moving the mark past a binder. The two open possibilities excluded from (3) both fix every constant abstraction.
* The word equation in §3 uses equality of final arguments opened at a **free** x. No inference of open equality from all closed applications is made. An independent check extended the fixed count to all positive periods within C. The existence of K uses the common equality tester before the terms to be tested are chosen.
* The first attempt at separation of the tagged answers required an automaton accepting all their reducts, including arbitrary pending binders. The local form of [A151](../notes/regular-separation.md#4-quantitative-consequence-and-a-local-version) suffices. For the cofinal stages the p-cell inside the W half needs its pending binder contraction after the complete development. In the disjointness proof it is the pending **final argument** which keeps Ω t intact. When exposed, one descends through the pair and down the pending operator stack. No bound on the size of a K field is assumed.
* Independent review strengthened the edit to backward histories. For injectivity use two sorts of labels. The checkpoint tag t is normal. The label in a bare call is arbitrary, so a second mark can occur inside it. Discarding precisely the marks inside a replaced site and replaying any surviving enclosing mark with its changed tags gives the maximal simultaneous edit in either order. None of the whole bare calls can straddle a wildcard boundary.

A final independent pass confirmed both the shift and checkpoint arguments. We made the restriction on the erasure lemma explicit and included the extension of the alignment test to c.e. selections.

## Finite controls

On base 9d93defffc451597685bfc8c38178fdac80b490a with the scoped changes run `python3.12 -B experiments/proof-alignment/trace.py`. CPython 3.12.4 with no random choices. Each contraction uses the [path checker](../experiments/regular-separation/probe.py) and [independent named substitution](../experiments/fixed-descent/control.py).

* Test two distinct zero letters and mixed updates for four prefix lengths. For exponents i = 1 through 4, all initial phases 0 through i−1 and shift powers 1 through 8, compare the first nine state positions literally. For shift by two the possible counts starting at phase zero are 2, 1 and no counts for the last two exponents.
* For p,q from 0 through 2 and tags I, K, J, test a complete development of the pending V and finish the state steps inside all W copies. Here K,J are fixed normal test terms. The 54 full rounds include the isolated W checks. There were 1985 contractions over all syntax checks.
* Over a two-letter alphabet use both possible v, prefixes of lengths 0 through 4 and appended words of lengths 2,4,6. Compare direct finite meetings with the all-v predicate in 5208 cases. There were 30 positive cases. Advancing each arm by at most 8 suffices here since a positive case has a witness advancing by the size of the appended word on just one side.
* These checks do not implement the c.e. tester, the unrestricted orbit argument or the exclusion for other operators.

## Lean stdin

Does the comparison with extra advancements on both sides still force every letter of a nonempty appended word **and** the original prefix to equal the repeated letter? From formal/ with one Lean thread using pinned v4.33.1, `lake env lean --stdin` passed the test below. The reported dependencies were `propext` for clash, and `propext`, `Classical.choice`, `Quot.sound` for split. No equality decision on letters is assumed. The link from β-conversion to these word hypotheses is ordinary.

```lean
import Std
namespace OrbitWords
variable {α : Type}
def copies (a : α) : Nat → List α
  | 0 => []
  | n+1 => a :: copies a n

theorem slide (a : α) (k : Nat) (w : List α) :
    copies a k ++ a :: w = copies a (k+1) ++ w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change a :: (copies a k ++ a :: w) = a :: (copies a (k+1) ++ w)
    rw [ih]

theorem clash (a : α) (k : Nat) (w l : List α)
    (e : copies a (k+1) ++ w = w ++ l) :
    w = copies a w.length ∧ l = copies a (k+1) := by
  induction w with
  | nil =>
    rw [List.append_nil] at e
    exact ⟨rfl, e.symm⟩
  | cons b w ih =>
    change a :: (copies a k ++ b :: w) = b :: (w ++ l) at e
    obtain ⟨eq,tail⟩ := List.cons.inj e
    subst b
    rw [slide] at tail
    obtain ⟨c,d⟩ := ih tail
    exact ⟨congrArg (List.cons a) c, d⟩

theorem split (a : α) (i j : Nat) (w l : List α)
    (e : copies a i ++ w = copies a j ++ (w ++ l))
    (nonempty : l ≠ []) :
    ∃ k, i = j + (k+1) ∧ w = copies a w.length ∧ l = copies a (k+1) := by
  induction j generalizing i with
  | zero =>
    cases i with
    | zero =>
      have h : w ++ [] = w ++ l := by rw [List.append_nil]; exact e
      exact False.elim (nonempty (List.append_cancel_left h).symm)
    | succ k => exact ⟨k,(Nat.zero_add _).symm,clash a k w l e⟩
  | succ j ih =>
    cases i with
    | zero =>
      change w = copies a (j+1) ++ (w ++ l) at e
      have h := congrArg List.length e
      simp only [List.length_append, copies,List.length_cons] at h
      omega
    | succ i =>
      obtain ⟨k,eq,t⟩ := ih i (List.cons.inj e).2
      exact ⟨k, by omega, t⟩
#print axioms clash
#print axioms split
end OrbitWords
```
