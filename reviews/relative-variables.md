# Review of closing a fixed equation over a parameter

18 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7840735444) · [Proof](../notes/relative-variables.md) · Base 0a8eefd7c8087cdd6f06222b2543553fe6cef4fe on codex/tlca-25-20261214.

**Status.** Ordinary proof for pointwise operators. One general open substitution step checked in Lean. Literal finite traces checked in two substitution implementations. No unrestricted conclusion.

## Adversarial checks

* The first comparison at the already specialized argument ran into [proper nesting](../notes/argument-shift.md#replacing-a-buried-call-can-remove-the-argument). A protected eraser inside a label might preserve the use of a name inside that label, yet an edit at a whole inner call can also erase uses elsewhere. The two normal keys at a free argument remove this overlap before specializing. An independent checker suggested using the **same** representative at both axes after substitution. Thus only the first join needs the restriction on tags. The checker reread the change from two halves to three label positions. The extra operand gives the shift by one in the power.
* The parameter set Γ on the axes is arbitrary. Both specialized terms admit representatives over Γ. Losing just one extra name without eliminating the opposite fresh input would not suffice. A predecessor in the intersection of all images is chosen before the two reductions, a further predecessor after them. No infinite coherent choice or uniform price is used.
* A separate review tested the zero cover independently. A zero coefficient equal to the bare a can cover that operand alone, which is why §3 excludes it. A right-side coefficient residual cannot enclose a live packet. The two kinds of right-side mark are disjoint after the discarded arguments are cleared. A further checker verified the cleanup, reading at different generations and passage to all zero realizations. Copies distinguished for the independent fillings are free variable occurrences **before** replay. No variable is inserted into an arbitrary contractum of a previous substitution.
* The first subterm criterion checked only the written coefficients. The universal example passes this criterion. Its final naked argument lets one match marks directly and proves that the tuple of variables is a realization. The stronger equation test excludes the finite case when retention holds. No root-activity property is assumed of the calls or inferred from a containing zero.
* Independent review rejected the initial suggestion to rotate every operator to a nonconstant pointwise one. The identity counterexample and the proof for a zero L y are in §5. For a chain, multiplying L₁ L₂ … Lₖ and Rₖ … R₂ R₁ in composition order gives powers of the two endpoint actions, by the adjacent intertwining identities. This obstruction addresses these factorizations, leaving more general transfers open.

## Checks

Run from the repository root with the pinned Lean 4.33.1 environment and one Lean thread.

```sh
python3.12 -B experiments/relative-variables/trace.py | diff - results/relative-variables/check.json
(cd formal && python3.12 -B ../experiments/relative-variables/trace.py --stdin | lake env lean --stdin)
```

[Driver and Lean stdin](../experiments/relative-variables/trace.py) · [Output](../results/relative-variables/check.json). No random choices. Both Python 3.12.4 and 3.13.13 gave the same data. The check uses both keys at three substitutions and three label triples, including a mixed opening. It checks the pending redex, both steps of the mixed join and the cut reading at five offsets. On a separate pair constructor f x = λk.k (Ω a) x, the projection taking j right children then the left one reaches z K at depth j and Ω a at every tested greater depth. For j = 0,…,6 the three rows have fields i = 0,…,j at depths j+1, j+1+i and 2j+1−i respectively. These instantiate the replay with different offsets across the fields. There were 2,253 contractions checked by de Bruijn and fresh-name substitution. The first unguarded trace strategy ran into the 240 step limit by starting a self-application before decoding both halves. The final trace contracts identity redexes first and skips exact Ω. A missed endpoint is a failing check.

Lean checked that one joint reduct admits literally equal fillings by any two substitutions agreeing on the external names. The axes can specialize to terms depending on the external names. The first probe omitted the decidable equality instance required by Mask.inst. The final theorem twoAxes reports only propext and Quot.sound. The remaining reading, occurrence and finite count arguments are ordinary. No new Lean modules or full build.

SHA-256

```
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  experiments/fixed-descent/control.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  experiments/regular-separation/probe.py
e62d7d4b390747940e8e8c83ff791a240dc4af310f1f03cf097c853c98a7231d  experiments/printed-answers/trace.py
43ed763e969671dce34fe840568636d1d70308f5a0a2deb9b4ae0853fe2587cc  experiments/argument-shift/trace.py
5b54fd60652bea7f40d44e60ba54d8d494012298dd880eee23bdbe702529adac  experiments/relative-variables/trace.py
15857a6e1ef1e1ceeca29494c210faa7e00b55500295945c459b62bdbe15acfb  results/relative-variables/check.json
```
