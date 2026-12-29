# What the cost example excludes

29 December 2026 · [Proof](arc.md) · [Review](../../reviews/moves28/arc.md) · [Replay](arc-replay.md)

## Read the quantifiers in this order

The positive theorem fixes g and s. The parameter Z_g(s) depends on both. The choice of u may depend on s, but works for all h. Each resulting closed supplier uses that h and that parameter. Nothing requires enumerating tags outside a specified β-class. The injection is a lower bound sufficient for infinitude. It does not cover all fixed points.

The negative theorem fixes h and the desired factor first. It constructs z,x,y,r anew. It says nothing about a uniform cost function at a single z. All three of z,x,y represent the very same β-class. The lower bound concerns their given finite trees and directed reductions. In particular there is no contradiction with confluence.

* It refutes unconditional strict descent from infinite Ω depth and the selector equations, even with two actual hits at one anchor.
* The same example refutes every fixed multiplicative relaxation of that descent, across the class of parameters.
* It leaves open descent assuming both old inputs are **literally** Q_h,z Q_h,z ⟨Ω,⟨I,t⟩⟩ for the same h,z. The constructed inputs are R_h R_h ⟨Ω,x₀⟩ and R_h R_h ⟨Ω,y₀⟩, using self-reference for the printed parameter. A common class or hit equation cannot transfer a bound on all joins of particular representatives.

## What changes with just one exceptional entry

The [one-link audit](../../results/moves28/arc/OneLink-archive.json) considered a flag implementation printing a,z at zero and I,I later. The two-list test alone still allows a contact with a representative of z. The quoted hypothesis controls β equality with z but need not give a short reduction **from z** to the contact. Nor does confluence bound the size of the next join.

The cost example needs two independent prints, including a print made inside the lambda after moving to the next level. Try [W36](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8170301003) by looking directly at the pending operators. The new implementation has a,z at zero and a,a later. A literal list implementation matters even when the generated equations are the same. The zero-level back is excluded from neither table's general two-list lemma, so any improvement has to use more information than this lemma alone supplies.

## Remaining question

For the repeated list, is it possible for V(t) to equal z for every closed t? The [W34 implication](twin.md) would settle this family in the infinite direction if the answer were negative. The positive example rules out that behavior at many parameters. The cost counterexample tells us why a proof of the stronger endpoint claim would fail. Neither result decides whether arbitrary closed terms can have a finite total above one.
