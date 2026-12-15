# Review of the reduction at permanent applications

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7742814714) · [Note](../notes/permanent-cuts.md) · [Pullback](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7743399095) · [Congruences](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7743472653) · [Checks](../experiments/permanent-cuts/trace.py) · [Output](../results/permanent-cuts/trace.json)

The results about operators are ordinary proofs. The Lean test below concerns only the last-argument comparison under stated head hypotheses. The original count remains open.

## Attempts, objections and scope

1. A closed map cannot make two zeros differ by whether its open result can omit a fresh parameter. Marking whole zeros replays erasure on a free input. Even hiding a desired lift in the operand of a permanent application may leave it uniformly recoverable. At a fixed zero A = B C with B a zero, a join from F A can meet a whole marked A at the root only if F z = z openly. Otherwise the two children obtained by restoring z are closed operations at A.
2. Directly following an apparent cycle in open syntax is unsafe with different arities. Independent review gave Y₁ = λx.(Y₂ x)(Y₁ x) and Y₂ = λu v.Ω. There is an apparent self-loop, but only the constant solution for Y₁. The final proof insists on full saturation. The call to Y₂ in this example uses both arguments and reaches the root-active terminal row. A cycle is used only at the head after opening the declared formals.
3. A second review checked splitting a visible constructor. The measure applies after opening the formals. A binder split must supply the extra argument in the reconstruction. Changing to a shorter syntax by η is unsafe. Following the review, we split off the last surplus operand by composition **before** the final acyclic expansion. This preserves complete histories at all splits. The induction at termination allows different ages of the argument expressions.
4. Review of the cycle proof replaced a descent at equal state lists by descent at arbitrary states including extra stacks. The tag must come last after the entire changing state. The decreasing spine is the one in the common endpoint. Cases with no surplus anywhere work by the same test.
5. A further review checked projection of external root-active covers to separate names in §5. One must consider a projection becoming a bare name. In (2) that would make an uncovered zero root-active. In the different use in §6, where extra zeros are filled independently of s, instead use this possibility to erase s locally. The decomposition of M(z,s) uses z free throughout to keep V sites from enclosing an inner iterate. It gives one family for all fixed A. We checked separately that (4) does not need the cut hypothesis or constancy on the entire closed domain of labels.
6. On infinite trees the uncovered parameter can escape down a productive spine forever. Passing to powers on zeros cannot remedy this. In §7 the head on the left Ω stutters. Review prompted an explicit restart of factorization on the right. Neither spine is a finite-count example. The proposed inference of a cut from equality on all closed labels is unproved. The graph argument for one-sided reduction relies on having the very same background positions at both ends and supplies no bound for an arbitrary two-sided join.

## Tests

Base 518825d3045a244f6fa37a62ef8c7e5498b6538e plus the four scoped changes. Use CPython 3.12.4, `python3.12 -B experiments/permanent-cuts/trace.py`. No random input. The syntax tests used 7156 contractions checked by [indices](../experiments/regular-separation/probe.py) and [independent fresh names](../experiments/fixed-descent/control.py).

* In 32 cycle tests use arities one and two, with and without an extra operand, four states including open ones and four labels including Ω. Inspect every pre-consumption stop of both calls, then one through four traversals. Test 48 spine stages with and without the L loop, three labels, depths zero through seven. After a permanent push the script enters the operand.
* For all 900 pairs of maps between sets of sizes one through three compare the exact periods in the two orders by direct iteration. There are 412 instances on periodic points where the two unshifted operations move the point, illustrating the index shift in the inverse on histories.
* For one through six positions and each positive number of input sites enumerate all partial predecessor maps on the remaining positions, 21345 graphs in all. The greatest number of steps for the initial color to disappear was six. These finite controls cannot decide any of the general existence questions.

## Lean stdin

Given that the head stops have the two stated forms, does an arbitrary join, allowing internal reductions in both paths, still identify the labels? From formal/ with pinned Lean 4.33.1 and one thread, `lake env lean --stdin` passed this test. The dependencies reported for strip are `propext` and `Quot.sound`. The test imports the [exact endpoint factorization](../formal/FrontierResearch/WeakHead.lean#L284). The abstract predicate pending is instantiated in the ordinary argument by having an abstraction reduct, stable by confluence.

```lean
import FrontierResearch.WeakHead
open FrontierResearch FrontierResearch.WeakHead
open FrontierResearch.T
namespace LastState
variable {A : Type}
def depth : T A → Nat
  | app l _ => depth l + 1
  | _ => 0

theorem strip (state : T A → T A → Prop) (pending : T A → Prop)
    (stable : ∀ {l m}, Below l m → (pending l ↔ pending m))
    (stops : ∀ {t s q}, state t s → Path s q →
      ∃ l r, q = app l r ∧
      ((pending l ∧ Red t r) ∨ (¬ pending l ∧ state t l)))
    {t u : T A} (n : Nat) {v s w : T A} (d : depth v < n)
    (a : state t s) (b : state u w) (e : Red s v) (f : Red w v) :
    ∃ y, Red t y ∧ Red u y := by
  induction n generalizing v s w with
  | zero => exact False.elim (Nat.not_lt_zero _ d)
  | succ n ih =>
    obtain ⟨q, h, k⟩ := factor e
    obtain ⟨l, r, rfl, p⟩ := stops a h
    obtain ⟨q', h', k'⟩ := factor f
    obtain ⟨l', r', rfl, p'⟩ := stops b h'
    cases k with
    | app m g =>
      cases k' with
      | app m' g' =>
        rcases p with ⟨i,j⟩|⟨i,j⟩ <;> rcases p' with ⟨i',j'⟩|⟨i',j'⟩
        · exact ⟨_,j.trans g,j'.trans g'⟩
        · exact (i' ((stable m').mpr ((stable m).mp i))).elim
        · exact (i ((stable m).mpr ((stable m').mp i'))).elim
        · exact ih (Nat.lt_of_succ_lt_succ d) j j' m.red m'.red
#print axioms strip
end LastState
```
