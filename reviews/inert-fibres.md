# Review of Changing just one inert argument at a time

18 December 2026 · [Note](../notes/inert-fibres.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7829091193)

Two separate read-only checks covered the construction and the obstruction. Neither found a counterexample or a missing hypothesis. The author also checked the following points against the literal definitions.

* The construction review traced the unique back expansion, separation of packets even across tables, absence of a first split, and work inside the two copies of the driver before the head steps. The extension to nonrigid entries now explicitly takes finite common further reducts by position and choice. Literal b(i) needs no such change. The argument needs strict subjoins at the original endpoint. Merely recovering equality of the old inputs would be insufficient.
* The obstruction review checked transitivity using the common middle reduct, nonnesting of b(i) and b(j), substitution of closed labels under binders, the joint tagged-seed comparison and persistence under further reductions. The note specifies that U must be a tagged centre, so the statement does not pass from a random T-related pair to that premise. The polynomial bound only uses vertices in the chosen iterate's actual range.
* The author rechecked the driver by [Lean stdin](../experiments/inert-fibres/trace.py) with the binder and strict-subjoin hypotheses explicit. The printed packets have disjoint numerical namespaces and each auxiliary packet is incident only once. Neither a bound on mixed substitutions by fixed classes nor bounded degree of a conversion search follows.

No new formal library files. The conditional Lean result leaves the invocation of [Ordered links §2](../notes/ordered-links.md#2-actual-joins-including-unfinished-reductions) to the ordinary argument.
