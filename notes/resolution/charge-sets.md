# Distinct tests across all uses of a proof

22 December 2026, #150. Base d558744. The pulse calculation in
[checked index](checked-index.md) suggests charging for the *set* of
different tests that one proof can pay, even with no bound on its
repetitions. First test the monotonicity on projections with arbitrary
copying. Then try the actual unrestricted one-list proof. The intended
gain over a height or parallel count is that repeating a contributor
cannot increase the set. Coverage fails as an argument if an open
redex can pay an unbounded family and no other proof is guaranteed.
Check precisely which side conditions are needed, including on the
other payloads reached from a given comparison.

## An absolute index test

For the machine in checked-index.md even the head steps after
arbitrarily many changes inside the payload have an absolute index.
At pulse n the redex operator has the form

    λd.d d (s n̄) V d

with arbitrary V in the appropriate scope. No two operators at
different indices can be beta equal. Take a common reduct. The
binder, bound head and operands persist with the normal numeral
unchanged. Thus the same test for an arbitrary redex e is possible
at at most one index if the operator of e is closed, no matter how
the redex is projected. The argument does not require the operand to
be closed. More generally one can count all indices achievable by
substitution and reduction of the operator. They can only disappear
on passing to a residual. Restriction to a closed subterm retains this
bound, treating names abstracted by local binders as available names.

In particular, for an actual iteration

    q_0 empty,     q_(j+1) = b followed by (q_j / a) restricted to U,

every contraction of q_j / a at *every* j has one of the contractions
of b as an ancestor. This is immediate by induction for pure residual
projection and restriction. It still holds if projected over further
paths, provided those paths are not themselves included as payments.
If b has r individual contractions with closed operators, the union
of the paid pulse indices has size at most r. Even an unbounded number
of repetitions cannot reach more than r successive pulses starting
at a fixed site. If other payments are included one has to include
their indices too.

## A version using both components on the one-list program

We use the program, negative trial and itinerary of
[Carried activations](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/carried-activations.md).
Change the serial preparation at address i to

    (λv_1 ... v_H.I)  H̄ ... 2̄ 1̄ A_Y,       H = H_i > 0.

The v's are unused, I is identity, the bars denote Scott numerals,
and A_Y is the same normal guarded code. The indicated sequence
omits 2 for H=1. All operands and the operator are normal and only
the head redex is initially available. Supplying the H arguments and
then A_Y produces A_Y. The same normal guarded program construction
outputs this closed syntax using the numeral of the address. It only
changes the computed syntax of unused arguments. In particular before
it fires, the decoder still has the form M(t) I with final identity,
M(t) normalizes to A_Y, and supplying it still decodes in two rounds.

For a beta redex e, write C(e) for all integers k ≥ 1 for which some
one simultaneous substitution for the outside variables makes its
operator and operand beta equal to the respective components of

    (λv_1 ... v_k.I) k̄.                                                   (1)

Alpha-convert away from capture and treat enclosing names as variables.
If *either* component of e is closed then |C(e)| ≤ 1 by confluence
and distinct normal forms. A residual in a commuting diagram of beta
steps has a subset of the original C. The two components have only
undergone internal reductions and common substitution, which compose
by replaying reductions after substitution. The same reasoning applies
when moving to or from a subterm at its local names. If a redex is lost
it contributes nothing. This proves that for a path p, taking C(p)
to be the union over individual contractions,

    C(p/q) ⊆ C(p),          C(p followed by q) = C(p) ∪ C(q).

The slash denotes projecting p over q. It never includes q. Copied
redexes each satisfy the inclusion separately, also when a surviving
copy has further work inside its two components.

If the final I is supplied on a path p from M(t) I, its prefix on
the operator M(t) has reached a binder. Project that prefix over the
preparation. Its endpoint still has a binder. At the prepared start
one must have performed **all** the instances (1) with k ≤ H because
there is just one possible redex before I A_Y. In particular

    {1,...,H} ⊆ C(p).

Continue the projection through the supply of I and the remaining
decoding to Y. The outgoing residuals have C contained in C(p).
There is no claim of subtraction or disjointness with the H tests.
## Collision at arbitrarily late minima would require an excess

Write B[x] for the literal tagged field and S,P for the two specified
solutions of that construction. At each successful front i use the
submitted exposure and its right arm

    a_i : x_i →* E_i[U_i] ←* B[x_i] : c_i.

Let J_i be the union of C for the right restriction b_i from x_i to
U_i and the right restrictions from the births of all other wrappers
to their payloads in E_i. Use the actual, possibly unnormalized births.
Put J_i empty for a failed front. The following sufficient condition
does **not** limit how long an itinerary can stay on one approval:

    for all i,  {1,...,H_i} is not contained in ⋃_{t ≤ i} J_t.           (2)

Under (2), P ≠β S. This assertion takes the display, negative walk and
firing lemmas of the cited construction as hypotheses. It is an ordinary
argument, not a formalization of those lemmas.

Indeed a merger gives an infinite itinerary of successful fronts with
depth values D. Choose a visit of no later smaller D. There are
infinitely many such visits, by taking a minimum in successive tails.
There is some such visit with address i for which a later address is
at least i. Otherwise the addresses at the chosen visits strictly
decrease forever. Stop at the **first** later address j ≥ i.

Use the actual incoming paths from that minimum, starting with the
empty path. By the firing lemma every decoder reached, including the
one at j, fires on the incoming path. The path there has C contained
in the union of J_t over the departing approvals:
* At an approval project onto the supplied exposure and prepend the
  right restriction at the chosen earlier wrapper. This adds at most
  its contribution to J_t. At a new birth in the completion waves
  there is no such addition.
* Use the [bare exterior waves](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/repeated-residuals.md#3-two-ways-to-finish-a-field)
  on a finished field, with no free internal developments. The path
  after the waves consists only of residuals in payloads. Parent indices
  can be normalized at births in the waves. If the original index
  reductions are prepended for the route, their redex operators at
  the successor calculation normalize to spine numerals λh.h I ... I,
  so cannot supply (1). At old births in c_t keep the actual paths.
* Literal fields, the opening at S with its unique old S, and the
  decoding comparison need only projection and restriction. They add
  no payment. In particular use the preparation on the opposite side
  at a decoder.

Thus all of 1 through H_j belong to the union for t ≤ i ≤ j, in
contradiction to (2). The stop at the first return is important. There
is no assumption of a periodic route, or that a least depth at one
spelling remains least after a move.

For example enumerate trials so the number of individual contractions
in the finite list of right restrictions is at most the address i,
using padded addresses. Set H_i = 1 + i(i+1)/2. Require each of those
contractions to have a closed operator or a closed operand at its site.
Then (2) holds even if one of those contractions has arbitrarily
many copies on the incoming paths. More generally one can allot any
effective upper bounds on the cardinalities in the finite tests and
choose H_i to exceed their prefix sum.

The sharp gap is coverage. An open contraction (λx.f x) u with
distinct free f,u has *every* k in C, by substituting the two
components of (1). The quantifier is joint, not over two unrelated
substitutions. A restriction on actual syntax is therefore not
automatically a restriction on the beta class of an input. An
unrestricted proof with the original negative condition still gives
at most two classes by the earlier link argument, but condition (2)
has not been shown for it. In the example of the preceding paragraph
the proof gives at least two, with no such upper bound.

**Follow-up.** [The moving-data test](charge-obstruction.md) rules
out finite coverage under (2) itself, using this same choice of the
two guard components. It also treats initial unions that miss only
one test. Freeze this separation criterion.
