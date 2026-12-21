# Which recursive equations retain a tag?

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7916776955) · [Problem](../research/problem.md) · [Tests](../experiments/route-c/switches.py)

**Ordinary argument in λβ.** Start with any closed F and a finite
set A of at least two distinct F-fixed classes. No exhaustiveness or
injectivity assumption. We construct a computable array of closed
operators Tᵢⱼ with Tᵢⱼ x = F(Tᵢ₊₁,ⱼ x) at free x. All indices start
at zero. The nonuniform choices for this construction are finite.

Take finitely many distinct column numbers j. In each column choose
a level i(j), a closed operation Pⱼ on the vector of inputs, and
two values aⱼ,bⱼ in A. Write a,b for the two vectors. Require a ≠ b.
Consider **all closed solutions** of

    zⱼ = Tᵢ₍ⱼ₎,ⱼ (Pⱼ(z)).                                               (1)

Here and below tuples of arguments may be supplied separately.
For each changed column require a closed Lⱼ with the two β proofs

    Lⱼ(Pⱼ(a)) = aⱼ,      Lⱼ(Pⱼ(b)) = bⱼ.                                (2)

Unchanged columns have no condition. Pⱼ can use the whole system,
copy, discard or diverge. In particular P need only have a,b as
two fixed tuples to pass, by taking the identity readers.

**Conclusion.** The tuple map on the right of (1) admits a closed
injection of all closed classes into its points of each prescribed
least positive period. The claim includes a single equation with
arbitrary closed preprocessing P and recovery at just two inputs.

This tests an attempt to return to F by coupling auxiliary equations.
At **every** solution of (1), the recovered answers in the changed
columns miss A under every forward F iterate. This holds throughout
the whole product of the column images. Hence **any** one of those answers
ever settling gives a new F solution outside A. If A is exhaustive
then none settles. We do not force settlement.

## The stronger comparison

Fix the column numbers, the choices aⱼ,bⱼ and the Lⱼ. We may choose
a priority order of the changed columns. The order works for every
subsystem on any subset of the columns having a change. Restrict a,b
to the subset, allow fresh levels and P satisfying (2) there, and
choose any closed tag update N. With separate arguments in increasing
column order, write

    R = λc r h.h … (Tᵢ₍ⱼ₎,ⱼ (r (N c) r Pⱼ)) …
    X(t,H) = R t R H
    zⱼ(t) = Tᵢ₍ⱼ₎,ⱼ (X(N t,Pⱼ)).

The dots supply one operand per column. Hence X(t,H) = H(z(t)) and
z(t) is the map in (1) applied to z(N t).

Let l be the earliest changed column of the subsystem. For any
closed H and C with C(H(a)) = aₗ and C(H(b)) = bₗ,

    X(t,H) = X(u,H)   iff   Nᵏ t = Nᵏ u for some k ≥ 0.                 (3)

This includes H = Pₗ, C = Lₗ. Equality after k updates gives equality
back at the start by k unfoldings, for all H simultaneously. For
necessity we give the construction below. Thus z(t) also has exactly
this equality test. Take N to rotate a finite selector on a pair of
a closed label and a phase, as in [the unary argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e85faad938afc7d2658f0acacf20404662d6fd36/notes/route-c-interleaving.md#one-family-for-all-updates).
This proves the assertion about every period, with the tuple map
traversing phases backwards. For N = I all distinct labels give
different solutions.

## Choosing the waits

Write K v = λw.v and use Church tuples with projections. For any
distinct closed α,β there exists a closed p with no closed D giving

    D α p = α,     D p β = β.                                          (4)

Use the [adjacent test and clean waits](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e85faad938afc7d2658f0acacf20404662d6fd36/notes/route-c-interleaving.md#the-cut-at-one-waiting-program).
Choose such a pin for each nonempty subset of the ordered distinct
pairs from A, using as α,β the two packed columns of that subset
in a fixed order. They are distinct by projection. These are all the
choices needed even for systems of unbounded width. For any supplied
assignment of a,b, the relevant subset consists of the different
ordered pairs actually changed. Write dⱼ(v) for the corresponding
projection of v, or the constant aⱼ on unchanged columns. Thus

    dⱼ(α) = aⱼ,     dⱼ(β) = bⱼ.

Use a single wait Wₛ at each slot s. Set Tᵢⱼ = λx.Wᵢ j̄ x for
distinct normal Church numerals j̄. Ordinary return at s gives
λj x.F(Wₛ₊₁ j x). At a permanent wait every reduct reaches a
stage with no proper closed zero, where a zero has no abstraction
reduct. The wait itself is a zero then. At that slot put Bⱼ = Wₛ j̄.
Each Bⱼ is a zero with cofinal reducts having no **proper B-label
copy**, meaning no proper subterm that is a reduct of any Bₖ.
Indeed in a stage applied to j̄ the only possible proper closed zero
is the stage itself. It cannot be a reduct of Wₛ k̄, since such a
reduct has a proper closed zero as its operator. Different labels
cannot meet since the last normal numeral stays in place.

At s schedule finite data as follows. In all slots use actual terms,
indices i(j) ≤ s, and finite β proofs. All possible data are tried
by padding. As in the unary construction, a numerical recursion
theorem gives the compiler the texts of W without running any wait.
Finite lookup on the supplied column numerals gives a closed term
V(v) with V(v) j̄ = K(dⱼ(v)), defaulting to K I elsewhere.
Vector arguments below mean lists of separate arguments.

* To protect (3) take a nonempty set S of changed columns. For every
  l in S supply one proposed collision on a subsystem containing l
  whose changed columns are contained in S. Each collision gives
  the left equality in (3) and both response proofs for its own H,C
  at l. Levels, update, widths and operations can differ between
  collisions. The column assignments and readers are shared. Check
  (2) wherever required. No test on the order or on tag inequality
  occurs here.
* Race proofs of a synchronous meeting for **any one** supplied
  collision against proofs, for every l in S, of closed Dₗ with

      Dₗ((K aⱼ)ⱼ,(Bⱼ)ⱼ) = aₗ,     Dₗ((Bⱼ)ⱼ,(K bⱼ)ⱼ) = bₗ.               (5)

  Here j ranges over the entire finite assignment. The first outcome
  returns ordinarily. On the second return V(p) for the chosen failed
  pin, impossible. Indeed substitute Bⱼ = K(dⱼ(p)) into (5). Use the
  Dₗ on inputs (K(dⱼ(v)))ⱼ,(K(dⱼ(w)))ⱼ to construct D(v,w) in (4),
  taking one representative per changed pair in S and packing the
  results. For this slot use **only the changes in S** to choose
  α,β and p. Drop all other changed columns from the assignment
  before forming (5), since no supplied collision uses them.
* Separately test any certificates Fᵐ(H(z)) = d, Fⁿ(H(v)) = e
  for distinct d,e in A. The vⱼ are arbitrary certified F-fixed
  terms. The zⱼ must have certificates zⱼ = Tᵢ₍ⱼ₎,ⱼ uⱼ with arbitrary
  closed uⱼ. Here j are distinct and i(j) ≤ s. There is no response
  law, no need to specify a system, and no tagged form required.
  On success return the finite lookup j̄ ↦ K vⱼ. At a first such
  departure from ordinary returns, Tᵢ₍ⱼ₎,ⱼ is constant at vⱼ by earlier
  returns. Consequently z = v in β on the original texts, even if
  H and the uⱼ mention the waits. Advancing to the larger exponent
  gives d = e, impossible. Taking H to include the reader in (2)
  and v to be the one of a,b giving a different answer proves the
  assertion for all solutions. Every periodic tuple also belongs to
  the product of images, by taking a predecessor around its cycle.

Interleave the two slot types fairly, one per natural number.
Each slot acts on its own certificate. It never waits for a preceding
slot to finish. Invalid slots return ordinarily. Break ties in a fixed order. It
remains to rule out a first permanent wait in the race.

## Why a loss at every changed column is impossible

Suppose s is that first wait. Use the same literal Bⱼ in every
comparison. At each earlier level in a supplied system we may
replace Tᵢⱼ by λx.F^(s−i)(Bⱼ x), by ordinary returns, including
the defining equality for i = s. Inline these replacements in R,
leaving Pⱼ, N, H and C as supplied. Both copies of R now use this
literal body. Write X for this spelling. The supplied comparisons
still hold by congruence, and none of their tags meets synchronously.

For each l in S consider all joins of X(t,H) and X(u,H) with the
following data. Use any of the supplied systems, including its
update. Require the tags never to meet synchronously. Take either
a supplied observation with its reader for l or the input program
Pₗ with reader Lₗ when present. In either case C(H(a)) = aₗ and
C(H(b)) = bₗ. Minimize the number of syntax nodes of the common
reduct for each l. The original comparison for l supplies a join.
We construct (5) in increasing order of these minima.

On each path box each indicated Bⱼ in the **first** R only.
In that copy the operands after the boxes have the form
r (N c) r Pⱼ. Use [the two-path replay](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e85faad938afc7d2658f0acacf20404662d6fd36/notes/route-c-interleaving.md#descent-on-the-original-common-reduct)
with the following details.

1. Before r is consumed, each operand remains r V r Pⱼ′ with r
   bound by the indicated binder. Before c is consumed N c reduces
   to V. Afterwards N t reduces to V on the first path. The extra h
   binder is inside r, so none of these operands uses it. No step
   inside the body around the boxed application can substitute for
   c or r. It can copy or erase the entire application. After r is
   consumed the operand is a closed reduct of R (N t) R Pⱼ. The
   unmarked R supplied at the second step can have reduced before
   substitution. Such reductions replay independently in both
   copies. The same applies to Pⱼ. This proves the tracking
   assertion by induction even if h later uses the inputs many times.
2. Call a position **shared** exactly when both paths have a box
   at that same position in the original endpoint. Its indices j
   agree. One pending operand cannot coincide with a
   closed one. Two pending operands identify the same r binder.
   Its parent tells whether c was consumed. If still under λc,
   the argument of that abstraction gives t = u. Otherwise the
   middle operand gives N t = N u. This excludes pending overlaps.
   Shared positions with two **closed** operands remain possible.
   Each supplies a strictly smaller common reduct of
   X(N t,Pⱼ) and X(N u,Pⱼ). If j is changed the pair of next tags
   still never meets and this is one of the eligible comparisons
   for j. Writing mⱼ for the minimum of column j, we have
   mⱼ ≤ size of that operand < mₗ. This rules out j = l, but a
   different j with smaller minimum already has its program Dⱼ.
   For an unchanged j we need no smaller program.
3. For replacement, retain shared positions and the outermost of
   the remaining positions. A shared box cannot contain another
   box of either side or be inside any box, since each individual
   path has disjoint boxes. Leave those positions untouched.
   At unshared outer positions advance inside
   the box to the cofinal stages applied to numerals above. A
   strictly inner opposite box retains its immediate application
   around it, hence cannot survive at the root or properly inside.
   Append the same steps on both paths. This changes no size test
   from step 2. No step above a retained position is used. Hence
   surviving positions are pairwise disjoint, with exactly the
   original shared positions carrying both marks. Identical
   unmarked text is never selected.

Turn this last term into a program of two vectors Y,Z. In a box
only on the first path put Yⱼ. In a box only on the second put Zⱼ.
In a shared box put K(Dⱼ(Y,Z)) for a changed column and K aⱼ
otherwise. This is well founded by step 2. At the first inputs of
(5), the shared sites therefore give K aⱼ. The second-only sites
give Bⱼ, which can reduce to the actual box contents there. Replaying
the first path with K aⱼ at its boxes gives H(a). Indeed all the
outer powers of F preserve these values and the marked applications
ignore the recursive argument. Symmetrically the second inputs give
H(b). Apply the reader C to obtain Dₗ. This finishes the induction
and forces the forbidden second outcome of the race.

Consequently all slots return ordinarily. For every nonempty S,
some l in S admits no bad collision on **any** of its allowed
subsystems. Otherwise one finite collection of witnesses would
supply the permanent wait just excluded. Choose such an l first,
remove it and repeat. This yields the order asserted in (3).
There is no claim of an algorithm finding the order.

## What finite exhaustion would force on every successful operation

Suppose A is the full finite fixed set of F. Take a minimal ordered
pair p,q as in [Diagonal chains §5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/diagonal-chains.md#5-one-pin-for-every-fixed-pair).
Among ordered distinct pairs of A, put an arrow when one closed
unary program sends the first pair to the second. Composition gives
a finite preorder. Choose p,q in a terminal component so any such
arrow from it has a reverse.

Set every changed pair to p,q in that order. Suppose each changed
Pⱼ on the two tuples reaches two distinct F-fixed classes, allowing
different times and arbitrary behaviour elsewhere. Applying a common
sufficient power of F and abstracting a single input in all changed
positions gives the outgoing arrow. Its reverse after that power
supplies (2). The same applies to **any** observation H with two
distinct settled responses on the same tuples. Since all changed
pairs agree, (3) holds for every such H whatever the order.

In particular for N = I, every such H injects all labels on the
same tuple family. Its outputs **never settle on the whole product
of images** by the extra slots. Even a single settling output for any such H in the case
of a proposed list with the two distinct responses already in A
would give a genuine solution outside A. This last assertion needs
no minimality or exhaustion.

## Controls and scope

As a comparison take an injective contractive classifier J from
[Contractive tails §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/contractive-tails.md#1-contracting-all-the-lists-together)
with trivial prescribed kernel. Replace every Tᵢⱼ by Tᵢⱼ ∘ J.
The history equation still holds. Now **every** system (1) has
exactly one periodic tuple, regardless of (2). For any two periodic
tuples x,y, impose J(h x) = J(h y) for all closed h. The first
images agree in that theory, hence so do all subsequent images by
congruence. At a common return time x,y agree there. Joint contraction
gives β equality. A fixed tuple exists by ordinary tuple recursion.

The contrast holds already with P the identity and one column.
Thus neither mutual recursion nor the history equation alone
forces a return to the original fixed count. In the first family
one actual settlement of a changing response would defeat the
supplied list. Can it be forced for a suitable system, without
assuming any new fixed class?

Run `python3.12 -B experiments/route-c/switches.py`. Two reducers
check 270 unfoldings and a constant row erasing the tag despite a
change in another row. The script tests 620 tuple projections and
compares elimination against all priority orders for 4,096 patterns
on three columns. Only 121 admit an order. The proof above excludes
the other patterns for the specified collisions. The finite checks
alone do not establish that exclusion.
