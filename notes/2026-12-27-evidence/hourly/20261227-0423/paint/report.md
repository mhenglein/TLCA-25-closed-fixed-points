# Paint propagation review

H27-0423, private review of the final propagation paragraph in
`central/next.md`, with `live.md`, `square.md`, and the v2 residual-grid
premises. No project, branch, issue, or publication files changed.

## Verdict

**The confinement lemma passes, but the propagation conclusion does not yet
follow.** A marked closed zero can be tracked through a fixed residual script
as a set of painted residual descendants. Internal reductions keep a mark in a
descendant of the zero. A redex above it either carries whole painted copies
into its result or erases them. A zero is never consumed as an operator, and
an external substitution cannot extract a proper subterm of a closed zero.
This remains true with nested or overlapping painted zeros, provided the
paint is attached to each residual occurrence rather than to one immutable
syntax address.

The sentence that painted letters “can never occur in any future printed list
exterior” is too strong. A horizontal block can duplicate the whole old input
into an old copy and a printed copy. For a generic residual context, take a
closed zero `Z`, reduce an old input to `U = F[Z]`, then apply a duplicating
redex `(λu.⟨u,u⟩) U`. One descendant of the painted `Z` is in the designated
old copy and another is in the printed/list copy. No letter escaped `Z`, but
the painted letters do occur in the list exterior. The v2 `A_j` blocks are
precisely the steps that duplicate the old child into the two sides, so this
generic warning cannot be dismissed by the word labels alone.

If the intended conclusion is only that a letter cannot occur **outside a
painted descendant**, that is valid. To use it for the graph, every painted
descendant in a list exterior must then be omitted as a whole, and the proof
must establish that the descendant remains an ineligible zero. An eligible
`βP`-equivalent painted region is allowed to be a genuine printed child and
cannot be discarded by this argument.

## Residual-square gap

Containment of every `A₀` survivor inside “some `B₀`-painted region” does not
by itself identify a corresponding region after `A_j/B_j` projection. A
`B₀` region may be copied, erased, or have several residual descendants. The
`A_j` side can select a different copy in the commuting square. The residual
identity `A_j/B_j = A_(j+1)` preserves a marked occurrence only after a
specific residual map for the **whole painted boundary** is chosen. It does
not preserve one arbitrary region name or prove that it remains in the old
slot. A correct induction should carry a finite family of painted residual
occurrences, with separate IDs and an explicit alternative for copy and
erasure, through each selected square.

The claim that a path to an exterior at offset `k` requires `k` paint
transitions also needs the same boundary lemma. One beta contraction can
duplicate an entire painted old input into a printed child and the next old
input. A transition count is valid only after proving that each field boundary
crossing is a distinct selected residual tile and that no enclosing redex
creates the required printed occurrence in one step.

## Narrow repair

The safe statement is therefore

> Every surviving marked letter remains inside a residual descendant of its
> original closed-zero occurrence. If a selected printed root is outside all
> such descendants, the letter cannot contribute to that root. If the root is
> inside a descendant, that occurrence must be omitted only when its whole
> descendant is certified ineligible.

For the finite propagation idea, prove a paint-residual lemma for the actual
`B_s/A_s` tiles. It should specify the marked boundary, all copied
descendants, the old/list component of each descendant, and the condition
under which a descendant is erased. Then apply the graph only to sites whose
marked route reaches a printed root outside every ineligible descendant.
Without this extra source-site and boundary-location proof, the proposed
propagation is **PENDING**, not a counterexample to the v2 construction and
not a solution of Q001.

Status: confinement PASS under fixed residual scripts; claimed future-list
exclusion and layer-count propagation PENDING.
