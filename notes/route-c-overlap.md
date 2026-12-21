# Two image hits force all subsets in a single reduct

21 December 2026 · [Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7923404874) · [Problem](../research/problem.md) · [Controls](../experiments/route-c/overlap.py)

Consider the [numerical identity switch of §§237–240](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/ea62f5c971b5f803f38ae9f75ea5e354988126f5/notes/universal-dec20.md#240-the-intersection-test-on-two-different-answers).
A total computation sends each closed text g to a closed G(g).
On every spelling of c it gives I up to β, on every spelling of d
it differs from I. No invariance elsewhere. All equalities are β.

Suppose each image contains two distinct members of one fixed finite
list A of closed classes, for instance the alleged full solution list
of F. **Then** there are infinitely many computably supplied operators
Gᵢ with the following properties. An infinite subsequence has the same
two hits a,b. The subsequence need not be supplied. On it choose
**any** preimages

    Gᵢ xᵢ = a,        Gᵢ yᵢ = b.

* At every joint reduct of any n left equations, mark the residuals
  of each supplied xᵢ by i. **Every subset** of the n indices occurs
  as the labels encountered down a path from the root to some site,
  allowing a stop before the root. Replacing all sites of any one
  colour by yᵢ gives b. The same holds with the two roles reversed.
* For F ≠ I fixing a, even the **open** F z has, cofinally, at least
  2ⁿ−1 subterm positions with no abstraction reduct, of which at least
  binomial(n,⌊n/2⌋) are mutually disjoint for n ≥ 2. They have no
  free names from the surrounding binders. We give the stronger
  labelled conclusion below. The same holds for any finite list
  of H ≠ I with H u = a at closed zeros u, chosen before the waits.
  A zero has no abstraction reduct.
* Relative to the identity decision of [§236](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/ea62f5c971b5f803f38ae9f75ea5e354988126f5/notes/universal-dec20.md#236-every-single-starting-class-including-the-missing-case),
  the xᵢ are **pairwise distinct and comparable by persistent occurrence**.
  Yet no xᵢ can be obtained from any finite tuple of the other xⱼ
  by a closed operation preserving a on its constant tuple. This
  forbids even using a different such operation for every dependency.

The single-hit version gives the same conclusions at one hit except
for replacing one colour to obtain the other answer. Thus the growth
alone cannot refute one hit, by §239. The concurrent
[construction in §§241–244](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/eaa1a88ad71b4db04a1993cf615bc8132d40db6a/notes/universal-dec20.md#241-exactly-two-genuine-solutions-in-every-negative-image)
gives both hits with infinitely many further F solutions. The point
of this ordinary argument is to obtain a constraint directly on
an arbitrary presentation, without using that controller's records.

## One simultaneous wait

Hardcode the distinct representatives and which are zeros. Use the
[numerical waiting argument](../research/approaches/A019.md#a-general-waiting-argument)
for countably many texts gᵢ sharing a single search, Gᵢ = G(gᵢ).
A program index generates each text by inserting i and the index of
the search. The search computes those same texts by the recursion
theorem. Generating syntax runs no wait. Race finite certificates
fairly, with one first winner. Only the finitely many indices named
in a command need receive a reply. All computations and positive
proofs used to issue commands concern the very same texts afterwards.

1. If Gᵢ z at fresh z exposes a binder or z with operands, command c.
   If it exposes bare z, command d. The latter is sound since the closed
   Gᵢ must first expose a binder, and reducing its body at the fresh
   variable to z gives Gᵢ = I without η. Both replies contradict the
   switch. Hence on permanent silence the open run diverges, before
   inspecting its input. Every image value is then a zero by weak head
   normalization. In particular every hit belongs to the zero sublist.
2. On proof of Gᵢ x = a for a listed zero and exposure of a binder
   by x, command c. This too is impossible. Thus on silence all such
   preimages are zeros.

## The path test

Take finitely many distinct i, proofs Gᵢ xᵢ = a at one listed zero,
and a common reduct W of the applications with specified paths.
Such reducts exist by confluence. Track the argument of each
application on its own path. Internal steps update a marked term,
outer steps copy, erase or move it. Reject a certificate if a marked
term supplies a binder across its boundary. Thus for each colour
the result on replacing all its residuals in W by a fresh z equals
Gᵢ z openly. Indeed the exterior steps replay and all interior steps
can be omitted. This check is finite even before silence is known.

Optionally fix finitely many H ≠ I and zero inputs u in advance.
Include F on each listed fixed zero if F ≠ I. Allow a guard consisting
of disjoint sites of W equal to such a u, with a proof that replacing
them together by z gives H z openly. For each nonempty subset S
check for a marked site strictly outside the guard sites (neither
inside nor equal), whose path including itself meets exactly S.
A site strictly containing a guard site is allowed.

**If S is missing**, issue c for i in S. For each remaining i
independently, **keep waiting**. Reply c on a binder reduct of xᵢ
and d on a proof Gᵢ = I. Neither reply can occur, by the same
contradictions as before. Thus even after this first trigger all
xᵢ are zeros and exactly the requested Gᵢ are identities. Issuing
d immediately to nonmembers would not ensure their inputs stay zeros.

Run W by weak head evaluation with environments. Entry means visiting
an indicated original subterm with empty argument stack. For each
colour, entry at some copy is equivalent to Gᵢ = I. Replace its sites
by z. Evaluation up to first visit is unchanged. With arguments
pending we get z with operands, and in the original run the closed
zero can never remove those arguments. With empty stack we get z
alone. With no visit the replaced run cannot expose z. This uses
weak head standardization and the open equation above. Likewise a
guard site cannot be entered with empty stack since H ≠ I.

Once inside a closed zero no lookup escapes it. Thus the entered
marks lie on one syntax path. Every marked ancestor of the deepest
entry was also entered with empty stack, since a closed subterm
cannot be entered from its exterior except through its root. In
particular no guard can cover this site. This supplies exactly the
missing S, a contradiction. This argument uses no uniqueness of
residuals across different histories.

## What survives

There is no trigger. Pick an infinite subsequence with the same two
hits by finite pigeonhole. At **every** joint reduct W the test now
applies because all inputs are zeros. Replacing just colour i by yᵢ
gives Gᵢ yᵢ = b by replay. To count sites, select one for each nonempty
S. Distinct subsets need different positions. Incomparable subsets
need incomparable positions, by inclusion down a path.

Start with any reduct of H z. Fill with u and join to all the left
applications. The residuals of the inserted u give precisely an
allowed guard. Erasing their contents back to z replays the reduction
from the chosen open reduct. All counted positions survive. Their
subterms may now contain z, but no surrounding bound variable since
they were closed before replacement. A binder reduct there would
persist upon filling z by u, impossible. The same proof works with
no added guards for closed joint reducts. We do not infer β-inequality
from a count of positions.

## Nested yet independent

Say X persists in Y if some reduct of Y has a reduct of X as a
subterm in every continuation. For two inputs xᵢ,xⱼ at a common hit,
one persists in the other. Otherwise take a joint reduct with both
markings. Inside each outermost marked copy with a strictly nested
opposite colour, reduce until no reduct of the other input occurs.
This is possible by nonpersistence. Neither colour nests inside itself.
Exterior sites are unchanged. Coincident colours would already give
equal classes, hence persistence. The resulting paths cannot realize
the full pair, contradicting the test.

For the independence assertion add one more finite-certificate race.
Given Gᵢ x = a and Gⱼ xⱼ = a for finitely many other indices, look for

    x = D(x₁,…,xₖ),                 D(a,…,a) = a

with D closed and subscripts renumbered among the other indices.
Command c on those other indices. Then Gᵢ a = a. On this promise
use §236 at the fixed representative a to decide Gᵢ = I, commanding
d on yes and c on no. The finite list allows hardcoding its decision
procedures. Even a late command concerns unchanged syntax. Both
replies are impossible. Projections exclude equal preimages, and
D = Fʳ excludes every forward iterate of another preimage. This
last race alone uses §236. The same reasoning applies on the b side.

[Finite controls](../experiments/route-c/overlap.py) compare two β
reducers on copying, erasure and nesting. They enumerate two-colour
forests through four sites and check the subset count through ten
colours. They do not prove the wait argument.

In (688) of the concurrent construction, D(z) = Wᵢ(J z) does send
xⱼ to xᵢ at the designated answer a. It sends a itself to xᵢ too,
since J xⱼ = J a. Thus it fails precisely the preservation premise.
The remaining question is whether a switch hitting two actual
solutions on each input forces infinitely many solutions outside
any proposed finite cover, without assuming the special controller.
