# Review of counting with extra equations at Ω

18 December 2026 · [Argument](../notes/erased-operator.md) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7840323461) · base `2d8cdf422828a0257ee2b42ed19b720d9cdaf4fa`.

## Scope and checks

The question was whether to interpret a closed operator as Ω, classify its arbitrary closed solutions using that interpretation and enforce the corresponding identifications in β. [Literal exits](../notes/literal-exits.md) has finite counts with extra rules. [Rewired proofs](../notes/rewired-proofs.md) computes the arity on a β promise. Neither previous result alone supplies an effective theory where all classes have the actual β-fixed representatives used here and the classification also covers newly periodic inputs.

* An independent derivation used the exit and display bounds with separate restorations for the two comparisons. A second reader checked §§1–4 against the old-edge and interval proofs. All restorations start fresh at the stated source. In the depth argument the inequality for the last comparison needs Z to have no finite exit. This is why the additional join at Z occurs. Neither a syntactic absence of a terminal atom nor a large but unpriced finite prefix gives that premise. The negative test is used on paths whose steps have already been justified. It does not require typing, normalization or deciding failure of an arbitrary mixed search.
* In proving confluence, a collapsing left side is closed even in a binder and never supplies a binder. The finite proof rule is positive in earlier approvals. In particular one can put an extra price certificate on a step of the forward closure. No charge has to be computed merely from the rank of the approval. If the label is known only modulo E, use a proof of membership in the default class or a display or exit, by dovetailing. The conclusion gives the class modulo E. An input periodic only after a merger need not reveal its original arity by this algorithm.
* The reader testing possible stronger claims found the two controls of §5. A further independent check verified the records by common pending forms, including the empty word on base 2. Postponing E until after applying the closure, or inserting cancellation into a proof of leastness without it being required, would be unsound. Neither control presupposes that the computation of a word terminates.
* Independent attempts at §6 found the literal erasure peak and the extra slot that becomes a default only after supplying a half. Reversing the equation with disjoint rigid heads would allow easy tracking of β peaks but does not give conservation at the intended names. A marked forward calculation gives both directions of recognition for the stated literal guard rule. A later reader checked the obligation on all other slots, the cofinality proof and why the final two bodies must have both been boxed. The positive recognition is consistent with the merger control. Neither an erasure simulation of arbitrary mixed joins nor a complete rejection procedure in β follows.

## Reproduction

[Driver](../experiments/erased-operator/trace.py) · [Output](../results/erased-operator/trace.json). Python 3.12.4 and Lean 4.33.1, no random choices. From the root with the pinned toolchain available

```sh
python3.12 -B experiments/erased-operator/trace.py | diff -u results/erased-operator/trace.json -
cd formal
export LEAN_NUM_THREADS=1
python3.12 -B ../experiments/erased-operator/trace.py --stdin | lake env lean --stdin
```

The exact state update with two forwarded programs is essential to the claim that H becomes fixed. The stdin kernel test uses the repository's untyped syntax with an open variable. The three β conversions `advanceT`, `advanceS` and `advanceH` print no axioms. They use congruence and two, three and four head contractions respectively. The arithmetic checks `add` and `noReturn` use propext and Quot.sound. They check the rank increment on the two bases and the impossibility of its translating by a positive multiple of two while unchanged. They do not formalize the word argument. The full results are ordinary proofs.

The finite driver checks 1,563 β steps by two substitution implementations. It tests names at k = 0 through 6 and the outside name, 120 nested updates, and one literal front/back match with exchanged slot positions for the constant-I control. It tests the exception at base 2 and all 2,046 words up to length nine with the two bases. The 300 mixed comparisons use m = 1 through 6, zero through nine edges to the atom and left charge zero through four, with 2,250 elementary extra collapses. The atom is represented by a free index in those traces. No finite test establishes inequivalence.

SHA-256

```
3166808a8f353b893283344297adff6e71a48f622eecb6f06897e4fa91566ee7  experiments/erased-operator/trace.py
2c5e6e10bfb820f9a29a3ae1ab150b6762ee08f2a2d6e5217ab6215d70416df3  results/erased-operator/trace.json
e62d7d4b390747940e8e8c83ff791a240dc4af310f1f03cf097c853c98a7231d  experiments/printed-answers/trace.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  experiments/regular-separation/probe.py
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  experiments/fixed-descent/control.py
3715306243c094bb6fbaae9650c11fb1943aac21ffa846a2514ee39ef722b08c  formal/FrontierResearch.lean
```
