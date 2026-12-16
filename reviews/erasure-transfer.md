# Checks on the forward unfolding bound

16 December 2026 · [Argument](../notes/erasure-transfer.md) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7760717680) · Local pre-edit revision `44819074b734b179dad21fa371e970ed88f60b7d`

## Review

* An independent derivation checked the descending induction and effective bound in §§1–2. Pruning is part of the auxiliary calculus. A step can project to pruning if the binder was already hidden. The proof that root raising preserves SN refers to a term in isolation. Its use as a binder by a further application is handled separately in assertion 1. The induction in assertion 2 is on the original template before substitution.
* Checked [A015 dates](../research/approaches/A015.md#dates-on-syntax-nodes), [projection](../notes/open-speed.md#2-transporting-a-supply-of-an-argument) and the [finite cut](../notes/slot-depth.md#3-the-remaining-erasure-question). No rate, head-event or finite-count bounds are imported. Binder ranks of selected residuals persist. An application label can change. Loss is invariant under conversion.
* [Qualification](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7760977257) to the early generalization. Literal powers satisfy the corrected condition. The gate example tests intervening open bodies. The changing-source example from independent review tests a bound based just on parallel cost. An attempt at the stronger statement used an intersection type for a-free values with a decreasing level under active binders. A subproof at higher level could return such a value to a lower application and then receive an argument built at the lower level. Substitution into the higher body had no justified level bound. The case of separated closed ancestors is unresolved.
* An independent falsifier supplied the periodic example, with a separate reading of §§3–5. The first draft counted the E heads as operands. The corrected late arities are 2+j and 1+j. The proof now compares both early heads against both late ones even at equal counts. Read [Below](../formal/FrontierResearch/WeakHead.lean#L183) and [factor](../formal/FrontierResearch/WeakHead.lean#L284). These allow arbitrary reduction in the head binder body and separate reductions of entire operands. D is not normal. The test distinguishes periodic sequences only. Replacing Ω entries can create redexes which can be left uncontracted in the replay.
* A common reduct may require consuming the right input even at bounded parallel cost. The periodic example has infinitely many fixed classes. Neither control settles Q001.

## Finite checks

From the repository root with Python 3.12.4, no additional dependencies or random sampling

    python3.12 experiments/erasure-transfer/trace.py

[Source](../experiments/erasure-transfer/trace.py) and [output](../results/erasure-transfer/trace.json). Every β contraction is compared using [indices](../experiments/regular-separation/probe.py) and [fresh names](../experiments/fixed-descent/control.py).

1. Every binary word of lengths 1 through 5. For each suffix on the cyclic presentation check the shift at a common term, the test at a free variable and both unfoldings. Totals are 62 words, 258 phases and 4062 contractions including normalization of the zero choice.
2. Compare a root contraction against all single interior steps on seven bodies, four arguments and four labellings. The inner-first route is compared with reduction of all residuals on the other route, including duplication and erasure. Compare syntax and all endpoint labels in 192 squares. Check a literal spine and separated gates through depth 24. Across the 760 contractions use cutoffs 1 through 5 to compare pruning before and after movement, giving 3800 comparisons. Rank substitution is shared between the two orders. These controls do not prove the general labelled square or termination.

No new formalization. The general assertions are ordinary arguments. SHA-256 in order of source, output and the two dependencies

    42478dd2359ed5cd58b2ab381583be9977de879b052e634b1ec2b9da6f8e6b22
    9d5d9bf22e04c4f56acb386712870d5465ab28c767b263c2fe5f5474760101fc
    d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b
    1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f
