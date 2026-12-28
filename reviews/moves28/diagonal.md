# Review of the feedback construction

28 December 2026 · [Proof](../../notes/moves28/diagonal.md) · [Lean fragment](../../notes/moves28/Diag14.md) · [Replay](../../notes/moves28/diagonal-replay.md) · [First independent review](diagonal-independent.md)

## What is checked

The input compiled from the full W26 source and Diag14 has SHA-256 `b49c0b04a3e8c5c92f9870b1106c400d3bc0ca87685b7a4af2fbc594afaf5813`. Strict stdin, object compilation and kernel replay passed. The 76 axiom readbacks contain only propositional extensionality, classical choice and quotient soundness. The independent readback addressed Diag6, including the descent and finite collapse of the labels. The later exact kernel, escape and transition theorems are additional checked results.

1. `diagonal` supplies the extra U after choosing H_{q U}. The label in `frame` receives the abstraction λg.r r g w, with the original w. Only the recursive value uses s w. The equation under the binder comes from `firstStep`, `secondStep`, `thirdStep` and `openBinder`. This proof does not convert an arbitrary term to its η expansion.
2. In `examinePath` an early pending operator would require the first half to lose its second lambda to equal δ. Weak head factorization is used on its body as well. In `descend` only the left-hand parameter sequence must avoid the anchor. The right-hand label can be arbitrary. The strict decrease concerns the selected last operand within the original common reduct.
3. `DataOK` is discharged with `closedProbes` and `initial`. It includes a real tuple theorem for all closed suppliers. `oneTuple` iterates the observation law for the diagonal itself. A periodic diagonal need not follow one constant row. The three-way equivalence in `fixedTests` assumes a **fixed** state.
4. `exactKernel` gives the equivalence at I for the identity transition. `escape` preserves avoidance of a searchable saturated P by applying the [previous missing-class argument](../../notes/commands28/GrantEdge.md) to the inputs. The existential choice of g does not assume a quotation function on running terms. `noD` works directly with the entire supplier. `oneOrMore` is an inclusive disjunction. Other fixed solutions may exist even when the displayed suppliers all equal D.
5. The necessary direction of `exactFixed` propagates observed equality with the next state via `sameRow`. The sufficient direction moves backward only finitely many times, using equality of the labels. The transition need not be injective. The assumption on the initial label is explicit. `earlyReset` addresses the constant transition with a constant reference selector. `stationaryTransfer` is about closed families inside the fixed set of the transition. It does not imply coverage of that set.

## Limits and record corrections

[The controls](../../notes/moves28/diagonal-limits.md) separate a hypothetical external selector from a closed one. They correct the overly broad “only when” comment on Stationary. Some raw accounts describe a sufficient condition as needed. Stability of one entire row under the selector is one sufficient route. It has not been proved necessary. The original references to `fibreTransfer.src` denote the archived `fibre_transfer.src`. Its combined test is ContextChecks. The repaired constants logs do not establish replay of missing earlier versions. The old folders were private worker scratch when the reviews were written. Their retained material is now in the [archive](../../results/moves28/diagonal).

The fixed count for an arbitrary selector remains open. Any finite nonsingleton in this construction must escape the checked families. This is not a reduction of arbitrary closed F to this construction.
