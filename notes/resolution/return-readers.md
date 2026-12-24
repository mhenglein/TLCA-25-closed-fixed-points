# Late comparisons along a repeated head computation

24 December 2026. [Issue 150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8028112436).
Base 5cc9dc8. This continues [Short joins](late-reductions.md).
A proposed proof for the exceptional row would read a parameter
and the next input repeatedly. It needs to exclude an arbitrarily
late first cheap comparison with K while consecutive parameters
have short joins. Can the repeated computation itself supply the
finite state needed in that argument? In particular what about
doing actual head computation on a growing argument at each step?

Here are two sufficient conditions on a fixed comparison. They
allow arbitrary **unbounded weak head computation** between outputs
in the first case. Test first the risk of a hidden variable reached
only after passing through many binders. On the second side test
whether a step in an unused argument can be demanded arbitrarily
late. The distinction between reduction in either direction and a
join through a third term remains important throughout.

## 1. The setting and result

Use finite untyped terms up to renaming bound variables and ordinary
beta. A reader uses deterministic weak head reduction, without
reducing arguments on the way. It may read an exposed abstraction
and proceed under the binder, or read a variable with its list of
arguments and proceed in specified arguments. A finite reading fixes
the expected nodes, including variable identities and arities, and
two positions left unevaluated, called E and T. A reading can stop
at an unevaluated subterm only *after* entering a binder or selecting
an argument this way. Use closed inputs. **After** selecting each
output, close any outer binder variables in it by literal substitution
of fixed closed terms, for example I. This is part of E and T, even
if the first outputs happen to be closed. For example read the outer
binder and the head variable
of λh.h e v, leave e and v alone and take E = e, T = v. The reader
may require actual head computation to uncover the binder and again
to uncover the variable. All such steps are included in its trace.

Suppose the reading succeeds at U, and write U₀ = U,
Uₙ₊₁ = T(Uₙ), eₙ = E(Uₙ). Supply one of the following actual reductions.

    (a) T(U) →* U.                 (b) U →* T(U).

Then the reading continues forever. For **every** finite syntax
algebra of [Short joins §2](late-reductions.md#2-a-finite-algebra-can-look-through-a-full-development)
the values of the eₙ are ultimately periodic with an effective
bound on transient plus period. The bound is computable from
the finite data including the first successful trace. For (a)
only the algebra size and |U| are needed. Neither direction
requires the eₙ to have normal forms. Idle returns are allowed.

Hence given K and r there is an effective L such that

    j(eₙ,K) ≤ r   implies   j(eₘ,K) ≤ 2r for some m ≤ n, m < L.       (1)

Here j is least sum of parallel rounds to a join. Use the algebra
of [Short joins, (1)](late-reductions.md#1-statement) for all
splits of the budget and take an earlier occurrence of the same
state. If j(c,e₀) and all j(eᵢ,eᵢ₊₁) up to n are at most r, it
follows that j(c,K) ≤ (L+2)r. Those distance assumptions are
separate. They do not follow just from ultimately periodic values
in finite algebras.

## 2. Carrying finite information about an expansion

Let the algebra have set D of size d. The value of an open term
with v allowed variables means its entire table on assignments,
a function from Dᵛ to D. These tables compose by literal substitution.
No conversion, extensional equality of lambda terms or beta law
for the algebra is used.

To cover a term V by a finite pattern S put a term at each node
of S, starting with V at its root. Allow the pattern to have
wildcards standing for arbitrary subterms. Write H for an actual
path of zero or more weak head steps. At each node with assigned
term X require the following data.

* At a variable x require X H x.
* At an application with children Y and Z require X H (Y Z).
* At a binder with child Y require X H (λx.Y), keeping its name
  fresh in the outside scope.
* At a wildcard require nothing.

The path at an application may stop before a head redex. The
paths may have unbounded length. Keep as the finite description
**only the table of X before these steps at each node**. The
description has at most (d^(d^h))^h possibilities for a closed
pattern of h nodes. Wildcards each contribute one table. Covering
an exact pattern implies reduction to it by reducing children.
Conversely a reduction to a fixed term gives a cover. This follows
by starting with the identical cover and using the change of
pattern below. Wildcards can be introduced afterwards.

Here is the key compositionality assertion. Given two covers
of the same pattern with identical descriptions, the following
operations can be performed on both with descriptions still
identical. This includes at variables whose assigned terms have
not yet reached the variable.

1. **Substitute covered arguments into a covered body.** Use
   substitution on the patterns as well, leaving wildcards
   opaque. For every old node replace its assigned X by the
   substituted term. Its new table is obtained by composition.
   Head steps remain head steps under substitution. At an old
   variable x the substituted term has a head path to the
   actual argument for x. Continue with the argument's cover
   but retain at its root the table of the *substituted old
   term*, before this path. All strict children come from the
   argument. This is valid for a binder, application, variable
   or wildcard as the argument pattern. The operation includes
   arbitrary copying. Under a binder lift the assignments with
   the new variable sent to itself.
2. **Reduce the pattern, leaving the actual term untouched.**
   At a contracted redex of the pattern first follow the
   application path and then the operator's binder path in
   function position. Contract that actual redex. Use step 1 on
   the body and operand covers. The concatenated head path lets
   us keep the old assigned root term and its table. The other
   nodes are as given by substitution. For a contraction below
   the root apply the construction just in that child. This
   proves the assertion for arbitrary finite reductions, with
   any additional pruning to wildcards.
3. **Perform a reading.** When taking a weak head step in the
   pattern use the same path construction at the redex as in
   step 2, this time *actually following* the head path. The
   table of the resulting term after the contraction is given
   by step 1. For a step under pending arguments first expose
   the applications above the redex along the spine. Each
   retained application now has the table of the actual
   application built from the two child tables. When the
   pattern exposes a binder, or a head variable with arguments,
   follow the paths at those nodes too. These are precisely
   the deterministic weak head steps to the indicated form.
   Descend to the specified children in both covers. Use step 1
   with identical covers to close the selected outputs. Thus
   the two actual output tables agree, and the two
   actual continuations have covers with equal descriptions
   over the continuation pattern.

For (a) use S = U. All the Uₙ are covered by S. Indeed, read the
cover by step 3 and change its resulting continuation pattern
T(U) back to U by step 2. Start with the identical cover. Of
any two equal descriptions encountered, the two outputs agree
and the construction gives equal descriptions again. Equivalently
we can use an arbitrary fixed implementation of the indicated
path recipes throughout. This proves the claimed finite bound.

More generally it suffices to cover U by a pattern S on which the
reading succeeds without inspecting a wildcard and for which **T(S)
reduces to S allowing pruning**. Several patterns with a specified
next pattern work as well. A wildcard at the reading's requested
head is not allowed. The tables of untouched arguments at wildcards
are essential, since a future substitution may copy them.

## 3. When the continuation is itself a reduct

For (b) head step counts cannot increase. A single contraction
on the input either is the next deterministic head step, saving
one, or commutes past that step by reducing its residuals in
the body or argument or in other pending arguments. A contraction
in an argument can have many residuals. All are internal until
they themselves reach a head position. At an exposed abstraction
or neutral spine proceed independently in the requested children.
Thus each reading of a reduct has the prescribed shape, no greater
total number of head steps, and the two unevaluated fields are
reducts of the old ones. The fixed closing substitutions preserve
these steps. In particular we may project the given
path P₀ from U₀ to U₁ to a path P₁ from U₁ to U₂ by reading its
continuation. Repeat to obtain Pᵢ for all i.

Here is an effective stopping rule at any current U, renumbered
as U₀. Look at the cumulative path

    Dⱼ = P₀ P₁ ... Pⱼ₋₁      from U₀ to Uⱼ.

Use individual contractions, even for equal source and target.
Start with the exact tree of U₀. On Dⱼ prune a subtree to a
wildcard whenever its root is contracted, ignoring events already
inside a wildcard. Call the remaining pattern Sⱼ. All intermediates
are literal instances of this pattern. Each outermost wildcard
position in the final pattern has seen a root contraction there.
Indeed its ancestors were never contracted. Sⱼ can strictly lose
nodes at most |U₀| times.

If the reading cost drops, restart at the new term with its
projected path. Otherwise, among the first |U₀|+1 transitions
there is j with Sⱼ = Sⱼ₊₁. We claim S = Sⱼ is already sufficient
for §2. There are two details.

* **The reading on S succeeds.** Perform the reading on U₀
  with the pruned subtrees treated as unknowns. Keep each such
  occurrence with its list of substitutions for the surrounding
  variables. Up to the first demand on an unknown the trace
  commutes with the whole of Dⱼ. In particular all these
  occurrences are copied or erased by exactly the same outside
  substitutions on all intermediates. If a surviving unknown
  is demanded, the contraction at the root of its original
  position in Dⱼ survives in this copy, even with its variables
  instantiated. Reading this copy on the original and changed
  sides then saves at least one head contraction. To see the
  strictness, at the intermediate term immediately before that
  root contraction the demanded position has a literal redex,
  the next head step. All other changes are nonincreasing in
  cost. This contradicts equal total cost on Dⱼ.
* **The continuation pattern can be pruned to S.** In T(S)
  each outermost unknown is again a copy from a specified
  wildcard. The projection of Dⱼ to the continuation contracts
  the root at that position, by precisely the same copying
  argument. There is no need to count unknowns in its hidden
  arguments. This projection is P₁ ... Pⱼ, by the choice of
  paths, so the contraction belongs to Dⱼ₊₁. Hence the position
  lies at or under a wildcard of Sⱼ₊₁ = S. All visible syntax
  of S is unchanged from U₀ to U₁. Thus T(S) agrees with S
  wherever S is visible, as claimed.

A restart strictly decreases a natural number, and the wait for
a restart or an invariant pattern is effectively bounded at every
stage. This proves (b). It also explains why using only one count
of steps for an entire infinite computation would be unwarranted.
A decrease at a late stage has to be justified by some position
of a finite intermediate term.

The same pruning argument works with a **zigzag** P₀ between U
and T(U) if all intermediate inputs have the same reading cost as
U, including throughout the first |U|+1 projected zigzags. Run
the proof in either orientation at each individual contraction.
The position of a root expansion also starts a wildcard, and
persists in the projected walk as a root expansion. In the
strictness argument use the higher-cost endpoint of the step
that changes the demanded root. Constancy on just the two
endpoints would not be enough. This last finite sufficient
test has no restart guarantee for a general zigzag.

## 4. Limits of the application

For a fixed comparison, the first trace, return evidence and bounds
can all be charged to the written script if provided. Taking a
maximum over checked scripts of bounded size is then effective.
The parameter at a long delayed test need not be described in
advance by a register expression. A reader and return as above
suffice.

This does not show that an arbitrary minimizing trial of
[One trial per level](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/level-proof.md)
has such a reading. In particular an old list position is tracked
by ancestry. It cannot simply be declared a neutral head with
two readable arguments. And even for an actual reading, a join
U →* W ←* T(U) does not give either directed return on the
given spelling. Restricting which proofs are admitted would
need a new proof of coverage at every parameter away from K.

## Checks

Lean 4.33.1 from formal/ at 5cc9dc8, external WHcovers.lean via
`lake env lean --stdin`, SHA-256
`356d98a435be626f7ccda2a930a1685a56feb45bafa0c306c6dbe630cc237c66`.
PASS. DevLift.Cover.contract checks the paired substitution for
exact patterns, including the hidden variable case. Cover.shrink
checks change of pattern through an arbitrary parallel round.
Cover.project checks the two weak head prefixes corresponding to
an arbitrary head path of the pattern. All report propext and
Quot.sound. Wildcards, the reading, finite-state argument, pruning
and application are ordinary arguments only. Next test cyclic
patterns for a two-sided join where the charges inside the join
never stop changing.

**Follow-up.** [A returning term can run a tape machine](return-machines.md)
gives a nonperiodic observation and rules out a computable bound
in (1) for arbitrary two-sided joins, even with bounded directed
moves on the outputs.
