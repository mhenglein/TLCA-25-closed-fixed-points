# Which mixed orbits can have a common time?

22 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/152#issuecomment-7927850362) · [Earlier tests](mixed.md) · [Notation](../universal-dec20.md#270-one-closed-test-for-predecessors)

Use closed finite terms modulo β throughout. Fix a single closed F.
A point is **deep** if it has preimages at every finite depth. It has a
**history** if there is a sequence Z₀,Z₁,… with F Zₙ₊₁ = Zₙ starting
there. The distinction matters in [a branching example](branching.md).
Let a **component** be an equivalence class for eventual meeting,
allowing different numbers of forward steps on the two sides.

The question is whether choosing mixed inputs from genuine histories,
even outside the protected family, makes a return to a fixed point
inevitable. We can force nonreturn simultaneously for all the tests
below. In particular one can read the support and, in a nonperiodic
case, the relative depths of the inputs from any meeting. No part of
this argument changes the operator or turns a history into a fixed point.

## 1. Simultaneous tests

There are uniformly computable closed texts Z(i,n), i,n ≥ 0, with

    F Z(i,n+1) = Z(i,n),         Xᵢ = Z(i,0).

Here are three kinds of tests one can impose on a single choice. The
first two have no assumption on the number of fixed classes.

**Finite substitution test.** Before constructing the texts, choose
any computably enumerable list D of deep terms and any computably
enumerable list A of pairs of β-inequivalent closed terms. Lists can
be empty or finite. For instance D can include all periodic points,
enumerated by witnesses. It can also include particular deep points
not known to admit a history.

Take finitely many β-equations true of the Z(i,n), with any designated
uses of those texts in closed contexts. In each column i choose any
level mᵢ at least as large as every designated n. Replace all those
uses simultaneously by

    Z(i,n)  ↦  F^(mᵢ−n) dᵢ       with dᵢ ∈ D.

Then **even adjoining the changed equations** to β in a contextual
congruence cannot identify a pair in A. The changed equations need
not themselves be true in β. Undesignated subexpressions, including
constants whose syntax happens to contain a Z, stay untouched.

**Fixed points and supports.** Let U and Y be different fixed points.
Take any finite list of fixed points containing both, exhaustive if
available. A test expression B uses a finite nonempty set S of distinct
column indices as arguments, one input xᵢ per index. The expression
may duplicate or ignore syntax. We require certificates that it gives
U at the all-U tuple, and Y whenever just one input is Y and all others
are U. Select the input from any integer time tᵢ of the column, where

    Xᵢ[t] = Fᵗ Xᵢ      if t ≥ 0,       Xᵢ[t] = Z(i,−t)      otherwise.

Every such output avoids the components of all listed points. Outputs
on different supports belong to different components. This includes
single columns. If a closed T satisfies the pin exclusion
[(742)](../universal-dec20.md#270-one-closed-test-for-predecessors),
the same outputs avoid the components of **all** H T with

    Fˢ(H(K U)) = U       for some s ≥ 0.

Here K U means λw.U with w fresh. H and the powers are arbitrary. No
zero requirement is imposed on H T. This last assertion needs the
single pin exclusion for this ordered pair U,Y. In particular it goes
further than having a single point outside the fibre. The entire
component stays out.

**Relative depths.** For this test assume only a fixed U and a closed z
with pairwise different forward iterates. Require, for each index i in
the nonempty support, an open proof

    B(U,…,xᵢ,…,U) = F^dᵢ xᵢ,        dᵢ ≥ 0.

These proofs give the all-U law as well. If the outputs of B and C on
their time-shifted columns satisfy

    Fᵃ B((Xᵢ[tᵢ])) = Fᵇ C((Xᵢ[sᵢ])),

the supports agree and, writing eᵢ for the depths of C,

    a + dᵢ + tᵢ = b + eᵢ + sᵢ           for every i.                  (1)

Thus each such output has a nonrepeating forward orbit. The conclusion
alone does not assert a history for the output. If U,Y are available
the preceding support test also applies. Nonrepetition of z is provided,
for example, by (741) applied to P(T a,T b) and its very own expression
as H T with H(K U) = U, under the hypotheses of that result.

## 2. One search and its replies

Use the numerical recursion theorem and a finite syntax interpreter as
in [§276.1](../universal-dec20.md#2761-making-the-lengths-depend-on-actual-computations).
Generate all the texts by one program with access to its own code. At
Z(i,n) inspect the first n stages of one dovetailed search on the
*texts*, always breaking ties in the same order. At a stage N accept
only certificates involving designated levels ≤ N, including the mᵢ
and all negative time depths. Delay the checks if necessary. With no
success yet, output F applied to the unevaluated Z(i,n+1). This is
possible by emitting the syntax of that thunk and decoding it without
running its own search. If there is a first success by n, output the
reply bᵢ determined by that first certificate and its stage N. All
positive tests use finite syntax, reductions or congruence derivations.
In particular no list of negative β-decisions has to be enumerated.

A hypothetical first success at N gives, simultaneously,

    Z(i,n) = F^(N−n) bᵢ   for 0 ≤ n ≤ N,       Xᵢ[t] = F^(N+t) bᵢ
                                                    for t ≥ −N.       (2)

The β-proofs in its certificate are about the actual texts and remain
valid. The replies below make each such success impossible. Use any
fixed closed reply on unmentioned columns.

1. For the substitution test, search for proofs of the original
   equations and a finite derivation of an A-pair from the changed
   ones, with enumeration witnesses for D and A. On success at N,
   find bᵢ with F^(N−mᵢ) bᵢ = dᵢ by β-proof search. This computation
   is **after** the event, and terminates by the stipulated depth of
   every enumerated dᵢ. No coherence or effective history of dᵢ is
   needed. Now the changed equations are true by (2), a contradiction.
   Arbitrary unverified promises of depth would invalidate this step.
2. For a meeting of two different supports, select an index in their
   symmetric difference. Reply Y there and U at every other involved
   index. The two sides become Y and U. For a listed hit choose between
   all U and one Y to differ from the target. Use a fixed finite list
   of **distinct representatives** and its indices for this choice.
3. For a protected meeting, include proofs of both the meeting and the
   return at K U. Reply Y at one participating index and U elsewhere.
   This would give Fᵘ(H T) = Y for some u. Then
   G(h,k,l) = F^max(s,u)(H k) realizes both equations forbidden in
   (742), since it gives Y at (K Y,T,K U) and U at (T,K U,T).
4. For a violation of the depth test, reply z at a differing index and
   U elsewhere. For different supports this compares an iterate of z
   with U. For equal supports it compares unequal powers of z, since
   the same N occurs on both sides of (1). Both are impossible.
   This also excludes a meeting with any fixed point, by testing a
   repetition one step after the alleged hit.

Consequently there is no first success. The fallback paths give the
history laws, so the texts really are computable histories. This
argument also works with only the tests whose hypotheses are available.
In particular no infinite list of pairwise distinct fixed classes or
decision method for β-inequality is being assumed.

## 3. A consequence for all finite binary trees

Suppose P(x,U) = Fᵖ x and P(U,x) = Fᑫ x openly, p,q positive. Build
any finite full binary tree with P at all internal vertices and distinct
unshifted columns at the leaves. Include one-leaf trees. Its depths for
the last test are the sums of edge weights p on the left and q on the
right along each path. Under the nonrepetition hypothesis of that test,
a meeting forces **equal forward times and equal labelled depths**.

Indeed choose the unique 0 < r < 1 with rᵖ + rᑫ = 1. Summing r^dᵢ over
the leaves gives 1 by induction from the leaves upwards. The two sums
with exponents increased by a and b are equal by (1), so rᵃ = rᵇ.
For p = q = 1 this is the usual binary tree identity with r = 1/2.
No conclusion about left-to-right order or tree shape at equal depths
is justified. Nor does the proof cover arbitrary repeated column labels.

## 4. Where the histories land in the two-list injection

Return to the particular injection of [§§274–276](../universal-dec20.md#274-arbitrary-predecessor-lengths-on-the-actual-changes).
Use the notation Vᵢ = T tᵢ, Qᵢ = P(F^dᵢ Vᵢ,F^eᵢ Vᵢ) of (749).
Write D_T = {H T | H(K U) = U}. Two useful distinctions follow from
the ordered word and exact depth there.

* Every Qᵢ is **inside** D_T. Use H(z) = P(F^dᵢ(z tᵢ),F^eᵢ(z tᵢ)).
  The same is true of its forward shifts by composition with F.
  Every strict predecessor w at positive distance n, however, lies
  outside D_T. Even w = H T with Fᵗ(H(K U)) = U would contradict the
  comparison of [§276.2](../universal-dec20.md#2762-exact-image-and-depth)
  at s = max(t,n), r = s−n. These predecessors are zeros as required.
  For a total column the W(i,n) are an actual computable history,
  with F W(i,0) = Qᵢ. These earlier points therefore do have a member
  of D_T downstream. The support test in §1 avoids even this.
* For **arbitrary** x,y both different from U, P(x,y) is in the image
  precisely when (x,y) is one of the displayed pairs
  (F^dᵢ Vᵢ,F^eᵢ Vᵢ). In fact after cancelling Ω use the outer J kernel
  of (746). The inner word of L(x,y) is y,x after deleting occurrences
  of U, here two letters. M(w) has length at most one. A walk to M(w)
  has to start at a printed endpoint, and every Cⱼ is an M word.
  Consequently L(x,y) equals some Bᵢ. Both of the latter's letters
  are different from U, so the ordered word gives the indicated
  equalities. Conversely (754) supplies a predecessor. The exact height
  result of §276.2 gives a history precisely at a total column.

No powered Vᵢ has a history. A history would cancel back through the
powers by injectivity, putting Vᵢ in the image, impossible by its
exposed head T against Ω. In particular P(x,y) has **no predecessor**
when x,y are history points different from U. The many available
genuine histories do not imply closure under mixed changes. This
injection has infinitely many fixed classes for an independent reason.

## 5. What can happen even under actual finite exhaustion

Now take only the [one-class construction](certified.md), including
its certificate links throughout. Use U as the single fixed class.
For z take Ω, a root with a nonrepeating orbit by [the inverse
argument](inverse.md#5-the-inverse-obstruction). The relative depth test
applied to the single-coordinate identity gives a family of disjoint,
nonperiodic histories. Use P at an actual call link as in
[the mixed change](onto.md#a-genuine-mixed-change).

Every P(Xᵢ,Xⱼ), **even for i = j**, is a root. Indeed the score using
the indicator of the packet component of αU is

    [F Xᵢ = U] + [F Xⱼ = U] − 1 = −1.

The packet kernel includes the certificate links. A one-payload
image has score 0 or 1. No Wₖ is such a mixed value, since cancellation
of Ω would identify the divergent forest under the binder with a
numeral. Every positive iterate of Wₖ and U itself is in the image.
For the indicator of the component of αXₖ the offset is zero and
the score counts occurrences of k among i,j. Thus the mixed classes
are different for different unordered pairs with multiplicities.
By [the bound on root paths](inverse.md#6-other-consequences-and-checks-on-the-scope)
even after r forward steps each has at most r(r+1) past classes for
r ≥ 1 and one for r = 0, including the point itself.

In the contextual congruence generated by equating all the history
points, each P(Xᵢ,Xⱼ) nevertheless agrees with P(U,U) = U. There is
no β-equality to U and no implication of even one predecessor from
this use of congruence. See [the projection test](projection.md) for
the stronger obstruction using cancellation.

## Limits

These are ordinary arguments. The two applications import the concrete
kernel, injectivity or root results as specified. The external Lean
tests for congruences do not verify the numerical self-reference or
those applications. For a finite fixed set of size greater than one,
the unresolved step is a reason for a **genuine** additional fixed
class. The support test shows why an argument that forces a fixed
return simply by starting with two available histories would have
to impose further hypotheses on their choice.
