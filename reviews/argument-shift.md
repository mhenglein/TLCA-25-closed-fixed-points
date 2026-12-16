# Review of the argument shift

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7785403883) · [Argument](../notes/argument-shift.md) · Base 3ac644cb17e7e895f7626da1c45bd8eb044de156 on codex/tlca-25-20261214.

**Status.** Ordinary proof under the hypotheses of §§1–3, with one open implication checked in Lean. The test for arbitrary F requires (1), a local omission and control of nested labels. It does not settle the finite spectrum.

## Independent checks and revisions

* The first delay attempt lost the costly successor as soon as a list expansion could use it as an auxiliary. An independent check gave the two complementary expansions for either orientation. At a fixed function of an argument, a single open conversion gives bounded length after every substitution at that argument. This concerns those very spellings.
* The intermediate homogeneous result was checked by different arguments using continuation states and cofinal advances of the tagged calls. For the shift a I there was also a direct argument reading the next tag operand after the a spine, including pending tag binders. These tests prompted the orbit-invariant proof. The existing [erasing theorem](../notes/erasing-arguments.md#1-the-test) already gives the stronger injection for arbitrary homogeneous shifts, so the direct grammar is unnecessary here. The local observation of §1 need not come from a preserved family of omitted inputs.
* The independent checks on the new test required controlling both independently reduced halves, including when b occurs under binders. One reviewer weakened the exclusion to a cofinal set and pointed out that only two finite choices of predecessors are needed. The earlier bound p₀ is chosen before the erasing paths, then N after both. We do not presume a common rate of erasure. In the two specializations the group being cut can already be empty. Open perpendicularity with an extra free variable is essential. Two reductions losing b alone would not suffice by the [example at the end of Erasing arguments](../notes/erasing-arguments.md#6-how-to-get-the-open-equation).
* Another check gave the bounded multiplicity and relative theory arguments. Under Θ close **b** at every closed assignment before using compatibility. The ambient binders cannot capture it. The extra equations only protect the continued presence of b and never license any identification of solutions. An opposite mark altered in its labels still unfolds to the next mixed-call reading. For recovery after the cuts one can substitute an entire tuple of different calls with the first-side cuts in their labels. Each projected entry is fixed, so every exponent in front of it can be removed by β. Omitting the buried cuts here could change the claimed equality on the open variable.
* The §4 example with a changed label tests a failure of unrestricted persistence. A(b) is taken in the literal Ω presentation. Thus its entire inner call is available for the indicated edit after exposing the R layer independently in all copies of S(b). Neededness of b itself is proved using the two separate finite-cut arguments, first at F and then at R. The example chooses A after fixing the label shape. It supplies no contradiction to the choice of a larger label for a given A.

## Finite traces

From the root run `python3.12 -B experiments/argument-shift/trace.py | diff - results/argument-shift/check.json`. [Source](../experiments/argument-shift/trace.py) and [output](../results/argument-shift/check.json). Python 3.12.4 and 3.13.13 agree. No random choices.

The first control checks the fixedness join for X, projection to Y and the nine indicated open iterates. Outermost contractions skip Ω and identical subexpressions, with failure on a blocked goal or 240 steps. The second uses r = 1,2,3 with three specified pairs of normal inputs. It restores the exact R code and every copy in the nested term, then counts free occurrences before and after the edit. The initial locator looked at the tag field instead of the code field, and was corrected after the multiplicity assertion failed. The edit itself is a substitution for the whole inner call, **not** counted as a β-step. In total 1,337 contractions were checked by de Bruijn substitution and [fresh names](../experiments/fixed-descent/control.py) via the [existing driver](../experiments/regular-separation/probe.py) and [template encoder](../experiments/printed-answers/trace.py). These checks test literal terms. They cannot establish necessity at a divergent term.

SHA-256

```
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  experiments/fixed-descent/control.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  experiments/regular-separation/probe.py
e62d7d4b390747940e8e8c83ff791a240dc4af310f1f03cf097c853c98a7231d  experiments/printed-answers/trace.py
43ed763e969671dce34fe840568636d1d70308f5a0a2deb9b4ae0853fe2587cc  experiments/argument-shift/trace.py
2ed49203cb7d6279b132907ad00c3ad4fb04339df8e5462fc1a9a6f35eea9a02  results/argument-shift/check.json
```

## Lean stdin

Run this block in formal using `lake env lean --stdin` with the pinned Lean 4.33.1 and LEAN_NUM_THREADS=1. The report gave propext and Quot.sound. No full build or new Lean files. This strengthens the [earlier check](erasing-observations.md) to explicit substitution hypotheses and a closed reduct over any decidable variable type, allowing the third variable b. Neither substitution can alter b. The proof checks the argument about M in §2, given the specialized conversions. It does not check how the two conversions are obtained.

```lean
import FrontierResearch.Recurrence
namespace FrontierResearch.ShiftCheck
open T Factor BohmView BohmSeed Bohm Recurrence
variable {A : Type} [DecidableEq A]
theorem axesClosed (m : T A) (x y : A) (ne : x ≠ y)
    (s t : A → T A) (fx : ∀ i, i ≠ x → s i = var i)
    (fy : ∀ i, i ≠ y → t i = var i)
    (X Y : Closed) (hx : Beta (sub s m) (closedIn X))
    (hy : Beta (sub t m) (closedIn Y)) :
    ∃ Z : Closed, Red m (closedIn Z) := by
  obtain ⟨_,r,_,u⟩ := pullClosed (Mask.inst x s m fx) hx
  obtain ⟨_,d,_,w⟩ := pullClosed (Mask.inst y t m fy) hy
  obtain ⟨p,v,z⟩ := r.confluent d
  obtain ⟨P,h⟩ := pushClosed u v
  obtain ⟨Q,k⟩ := pushClosed w z
  refine ⟨sub (fun _ => X) p, ?_⟩
  unfold closedIn
  rw [renSub]
  have e := fillUnique (s := fun _ => closedIn (A := A) X) (t := var)
    P Q h k ne (fun i => nomatch i) (fun i => nomatch i)
    (fun i => nomatch i)
  rw [subId] at e
  exact e.symm ▸ r.trans v
#print axioms axesClosed
end FrontierResearch.ShiftCheck
```
