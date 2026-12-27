# D26-2108/A binder grouping review

## Verdict

The one-binder factorization is algebraically correct *conditional on* the
existence of a single binder-aware active pattern `H` with open equations
`G_i(v,y) =β H(A_i(v,y))` for every body in a group. I found no direct
counterexample to the active-head relation itself in the allotted tests.
The claimed derivation of that pattern from a single filled coincidence is
not established by the LA note. It needs a residual/transport lemma that
tracks holes and every enclosing binder through an arbitrary finite β
conversion, including a redex whose operator is supplied by a hole. Until
that lemma is proved, the reduction from the original finite system to
one-binder rows remains conditional and cannot discharge Q001.

## Exact source and scope

Base `779e9762f19ac47d5ebc4315a6453ad8c396325a`. I read the project files in
the required order and inspected LA's report and private note. The report SHA
is `a75f10dab1a5f1715aea987d9640bea3a5ded3c2851444ddb0c89351b759394f` and
the note SHA is
`191ff6527fb96574bb685d0f0f4106c3d8d55d276ef1a2686b886bbf5bbc40f9`.
No repository files were changed. This report is private under
`TLCA-25-swarm-live-direct/binder/`.

## What survives the audit

Assume the open factorization

`G_i(v,y) =β H_g(A_i(v,y))`

with a root-active `H_g`, and define `P_i(y)` as the tagged tuple of the row
arguments. If `J(v,P_i(y)) =β A_i(v,y)` then

`U_g(v) = λp.H_g(J(v,p))`

and

`D_i(w) = λy_1…y_a. w_{g(i)} P_i(y)`

give `D(U(v)) =β R(v)` openly. Therefore an old fixed tuple `v=βR(v)` maps
to a new fixed tuple `U(v)`, and a new fixed tuple `w=βU(D(w))` maps to the
old fixed tuple `D(w)`. This is a genuine bijection on fixed tuples and uses
no η step. A zero-arity row is handled by dropping the leading lambda in
`D_i`, provided the same open factorization is available.

Root activity of `H_g(J)` is also plausible from the standard weak-head
argument already used in `root-cover`: a hole in an active pattern cannot lie
on the inert pattern's head path, so substitution cannot expose a head normal
form. This part is conditional on the stated root-active substitution lemma.

## First falsifier and the missing transport lemma

Take a fresh neutral outer operator `o`, a hole `h`, and the pattern

`H(h) = o (λx. h x)`.

For `h := I`, an internal β-step turns the body into `x`, giving
`o (λx.x)`. For another filling `h := K`, the body remains `K x`. If a
transport proof replaces the changed subterm `h x` by an ordinary fresh hole
`q`, the apparent pattern is `o (λx.q)`. No capture-avoiding substitution for
the free `q` can fill this term with the bound variable `x`: a substitution
for `q` is made outside the binder and is lifted under it. The correct
binder-aware pattern is `o (λx.q x)`, with `q := I` for the first side and
`q := K` for the second side. A copied hole under several binders needs a
separate parameter applied to the complete enclosing-binder list at each
occurrence.

The LA note mentions this idea in one sentence by saying that enclosing
binders are abstracted at each hole. It does not state or prove the required
induction. In particular, the following cases remain unproved.

1. A β-step occurs inside a hole and the contractum refers to a binder that
   was outside that hole.
2. A hole-filled abstraction is the operator of a redex on one filling but
   not another. The transported pattern must replace the whole application,
   keep the two fillings distinct, and prove that the inert pattern is still
   root-active.
3. A redex duplicates a hole into different binder environments, or erases
   one copy. The parameter lists and their lifting must be shown coherent.
4. The two open bodies have only one closed coincidence
   `G_i(a,c) =β G_j(b,d)`. The note says that this suffices, but it does not
   provide a labelled development that lifts this closed conversion to a
   common open pattern while retaining all occurrences of `v,y`.

The existing `notes/resolution/guards-under-binders.md` treats the analogous
nested-mark problem with two readings and labelled developments. That is
evidence that the binder bookkeeping is substantial. LA's Lean checks
`LA.cross`, `LA.allSections` and `LA.overflow` are conditional on the section
and tuple equations. They do not formalize this pattern-transport step.

## Automatic grouping is not rescued by the current falsifier

LA's own two-row controls `C_1` and `C_2` with different head-step spacings
remain a valid adverse example against *automatic* grouping from mutual
feedback. They do not refute the restricted grouping relation, because the
claimed relation would preserve the active head schedule. A filled coincidence
would therefore need to be shown to preserve this schedule and the full
residual structure, not merely one β endpoint.

## Positive route if the missing lemma is supplied

There is a plausible way to prove the filled-coincidence assertion. Choose a
common reduct of the two filled terms. Trace both reductions with labelled
occurrences of the substituted fillings. At each step project a skeleton
contraction and carry a hole through copies and erasures. For a redex whose
operator comes from a filling, replace the whole application by one fresh hole
and record the two resulting terms as its two fillings. At each hole store the
complete enclosing-binder list and abstract that list before using the hole as
a parameter. The union of the two hole sets at the common reduct then gives a
single pattern. Its inert filling is active because any weak-head entry into a
hole would have produced a display in the original active source. This route
would prove both open factorization and transitivity, but the labelled
development and the binder-list invariant are currently absent from LA's
record.

## Result, limits and next test

Status is **PENDING / conditional**, not PASS or FAIL. The grouping theorem is
usable only after a formal or fully written binder-aware transport lemma proves
the four cases above. The decisive next test is to state that lemma with a
decorated syntax carrying, at every hole occurrence, its complete enclosing
binder list. Prove one β-step preservation theorem for substitution and one
composition theorem for two transported reductions. Then instantiate it with
the single filled coincidence. A bounded success on the `o (λx.h x)` example
alone does not settle the general claim.

No Lean test was run because the missing theorem is a new open transport
statement rather than a small imported semantic lemma. No external writes,
repository edits, builds, or publication actions were made.

## Release

I release the private review and all paths under this directory to the parent
coordinator. No ownership is retained.
