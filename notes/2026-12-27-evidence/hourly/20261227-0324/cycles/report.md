# Cycles review: the alpha/beta potential is not yet a valid exclusion

27 December 2026, H27-0324. Private independent review of the proposed
finite graph potential against the exact v2 residual-word controls. Base
`2d6fe3160a8816a06a16f183d0a870122a509a89`. No repository files, branches,
issues, publication files, or external records changed.

## Verdict

**PENDING / currently refuted as a general lemma.** The proposed route could
become a minimizer-specific theorem after it proves a new invariant, but the
available residual and word rules do not imply

```
depth(alpha_z) <= depth(beta_z) + 8
```

for the eligible U nodes. The same exact B/M/D/P opening lineage used by the
project gives a finite control with a larger difference already at the first
reset. This control is deliberately not a minimizing approval, so it does not
refute a possible theorem whose hypotheses include a newly established
minimizer invariant. It does refute using the alpha/beta inequality as an
unconditional consequence of one-binder structure or residual projection.

## Exact control

I used the existing C0 word-chain control
`../../TLCA-25-swarm-live/C0/word-chain/chain.py`. It uses the project
`payments.py` B, M, D, P, guards, and the ten-round opening script. In an
in-memory instrumentation of `run`, I compared the maximum nested R/A bracket
depth of the A0-inherited labels (`alpha`) and B0-inherited labels (`U`, the
beta reset) on corresponding syntax nodes. No source file was modified.

The deterministic output was

```
RESETDEPTH 2 maxdepth alpha-beta 18 maxweight diff 4 points 28477
RESETDEPTH 3 maxdepth alpha-beta 26 maxweight diff 6 points 39139
```

The controls themselves pass their existing checks. For m=2 the chain reaches
16 old openings and the final selected word has 160842843834657 letters. For
m=3 it reaches 12 openings. The largest m=2 difference occurs at path
`011010011010`, which is under the designated old P carrier
`ARG + OLD + 0`, rather than the independent terminal. Thus this is a
relevant carried subtree, although the control does not claim that it is an
eligible minimizing witness.

The same phenomenon is stated symbolically in the existing C0 report
`../../TLCA-25-swarm-live/C0/word-chain/report.md`.
For its repeated opening blocks it has

```
w_k[alpha] = v_k
w_k[beta]  = v_(k-1)
```

and the selected masses grow without a bound depending only on the initial
trial. The exact one-binder replay in
`../../TLCA-25-swarm-live-direct/mass/followup.md` gives the local recurrences
`next-left-bracket-mass = 8*current-left-bracket-mass + 16` and the analogous
letter recurrence. Mass is different from nesting depth, but it confirms that
the one-binder restriction does not provide the proposed fourfold or constant
history comparison.

## Where the proposed graph argument loses information

The two labelings are histories transported through different residual paths,
not canonical labels of a syntax tree U. A node of U can have several residual
ancestors after duplication, or no ancestor on one arm after erasure. Fresh
preorder relabeling forgets that provenance. The sibling reset control in
`../reset/report.md` gives a small concrete collision. An inherited R history
of arbitrary depth m is copied into two siblings, then fresh relabeling gives
the two different singleton labels. Therefore support inclusion alone does
not preserve the bracket depth or the identity of the written event.

Consequently the step “replacing U letters by beta equals projecting B0 over
D_(j+1)” needs a residual-family relation with multiplicity and erasure,
not a substitution on one fresh label per U node. The same issue applies to
the closure S. It can copy one support into several destinations, lose it on
one branch, and acquire new binder brackets from a surrounding contraction.
The max over V_j is therefore not shown to dominate the corresponding alpha
labels by the stated recurrence.

There is a second gap in the proposed bound on `w`. A record of n bits bounds
the written source trees and p,q bound the submitted arms. It does not bound
the number of horizontal residual blocks or the size and histories in
`V_(r-1)`. The exact C0 control above produces enormous words from a fixed
finite trial after repeated projected openings. “Choose a maximizing beta
route and longest paths” is not a bound until the route is proved to remain in
a finite support graph with a total transition relation. Existing reports
explicitly leave this minimizer-specific upper estimate open.

## The proposed positive-cycle refinement

The graph with vertices `(x-letter, phase mod 8)` is not yet a finite directed
graph of the residual process. Its edges would need to record which residual
copy of a letter is used, whether that copy is erased, and which newly emitted
R/A bracket surrounds it. The reset collision shows that one inherited letter
can have several fresh endpoint labels. Hence an edge is not a function of the
listed vertex. Some policies may terminate by erasing the support or move into
an excluded closed zero, so an infinite path and a positive cycle are not
automatic. Even with an infinite path in a finite quotient, telescoping yields
a positive cycle only after proving that the endpoint phase and residual
support return to the same state. That return is exactly the missing
provenance invariant.

The suggestion to omit sites under certified ineligible closed zeros is sound
only after proving that the zero is carried as a protected residual pocket.
The prior prune review correctly found counterexamples for arbitrary
beta-equivalent candidates such as a lambda wrapper or an unprotected P
boundary. The stronger pocket condition may be useful, but it does not repair
the alpha/beta support relation by itself.

## What survives

The two-region lower bounds in `../20261227-0220/central/{stationary,exterior}.md`
remain valid as conditional necessary conditions already reviewed. The new
potential would be valuable if it proves one of the following additional
lemmas for a genuine minimizing approval.

1. Every eligible U support has a fixed residual-family correspondence on
   both arms, including copies and erasures, with a pointwise alpha/beta depth
   bound.
2. The closure S is finite and total, and every continuing policy returns to
   the same support and phase state after one period.
3. The resulting bound on `w` depends only on the submitted record, rather
   than on the number of horizontal residual blocks.

None is currently established. The exact finite controls answer the first
falsifier for the unconditional version, while the full Q001 classification
and the genuine minimizer case remain open.

## Reproducibility

Toolchain was Python 3.12.5 with the pinned resolution modules. The
instrumentation was evaluated in memory from the existing `chain.py`, with
the depth function `depth(s)=0` for source letters and
`depth(R/A[w])=1+depth(w)`. Existing chain checks and the sibling reset output
were read back. No Lean file was needed because the first test produced a
concrete labelled residual countercontrol. No external actions were taken.

Status: release this review. Keep the potential as an open minimizer-specific
conjecture, with the provenance and finite-state obligations explicit.

## Follow-up verdict on `central/graph.md`, `Cycle.lean`, and `Route.lean`

This revised statement is correctly scoped as a necessary positive-cycle test
for a given minimizing first visible switch. It does not claim that every
beta grid has a feasible potential. `Cycle.lean` compiles, and its
`telescoping`, `noBound`, `powBound`, and `room` lemmas correctly verify the
arithmetic once a `Back` walk and Bellman potential are supplied. The edge
orientation is consistent: `weight = |a|-|b|-8` and
`w(source)+|a| <= w(destination)+|b|+8`.

The concrete finite walk also behaves as the revised claim allows. For the
one-block period `ARRRRRAA`, the unpruned carrier has a positive self-loop
at `(41150, phase 0)`: alpha route `ARRRRRAAARRRRRAA` (length 16), empty beta
route, weight 8. After excluding that carrier, `certify.py` finds the stated
zero-potential certificate. This is only a diagnostic finite check.

`Route.lean` materially repairs my earlier generic concern. In its word
algebra, `cat` is an alternative of routes, not concatenation of an old
bracket with a newly emitted one. `factor` handles simultaneous substitution,
`replace` gives the exact alpha-prefix/beta-response decomposition, and
`preserve`/`replay` show that a `Good` predicate for routes longer than `q`
survives contextual beta steps whose binder words satisfy `Low q`. Thus the
pattern `A[R[x]]` is not a counterexample to the current `put`/`fire` model.

The remaining risk is an instantiation gap rather than a refutation of the
abstract route lemma. `Route.preserve` requires an actual contextual
reduction `Star (Low q)` and an initial `All (Good K q)` invariant. The graph
argument still needs to spell out, for the labelled residual rectangle, that:

1. every selected B0 binder in the serialized projection satisfies `Low q`,
   including labels after earlier projected rounds;
2. `K` means presence of the same complete route and integer in the
   non-omitted part of `V_j`, not merely a route somewhere inside a copied
   closed-zero pocket; and
3. the fresh `w[beta]` term is exactly the contextual B0 reduct to which
   `preserve` is applied, with the phase and the next fresh U node retained.

The current Lean file proves these implications only after those objects are
provided; it does not define the actual V_j residuals or the omitted-pocket
predicate. Distinct original integers help with provenance, but duplication
can still put the same integer at several residual sites, so the proof should
state whether K is global over eligible sites or carries a site tag and why
either choice is enough for the next edge. Also make the inherited arithmetic
premises explicit in `graph.md`: the formal `room` theorem needs
`16 <= n`, `p+q <= n`, `2^n <= i+1`, `8*d <= p`, and `m <= n`.

### Separate verdict

**PENDING, but no concrete counterexample found to the revised abstract test.**
The arithmetic and finite graph layer is PASS, and `Route.lean` closes the
specific simultaneous-substitution/long-route objection when its `Good` and
`Low` hypotheses are instantiated. The result is not yet a verified
minimizer exclusion because that instantiation, eligible-site preservation,
and the exact V_j-to-V_(j+1) residual decomposition remain ordinary proof
obligations outside the compiled Lean statements. Keep the theorem as a
conditional necessary test until those obligations are written down.
