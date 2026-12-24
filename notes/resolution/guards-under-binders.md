# Allowing a protected term to use its enclosing binders

24 December 2026. [Question on #149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8032411871).
Draft base 7cdded7. Work up to pure beta throughout.

## Question and test

[Overlapping guards](overlapping-guards.md) requires the marked
terms to have no references to local binders outside themselves.
For example in λy.Ω (x y) the displayed divergent application
needs the local y. We want the cut to record a **function** of
the local names. A first objection is a substitution that puts
a second marked term inside the first, followed by erasure of
the second. The first call may still need its argument in the
open equation. Even keeping all the original free local names
could be insufficient if a previously unused name appears in
the reading. Try taking every binder in scope, keeping a second
reading at each marked site, and check the square for both
readings before trying to compose. Check the arities in the
fixed equations without eta.

## 1. Statement

Let F be closed and suppose there are n ≥ 1 and a reduct of
Fⁿ(x) at free x in which **each x is inside a subterm having
no weak head normal form**. Test a subterm on its own, with
all names bound outside it treated as free. Arbitrary such
subterms are allowed. Equivalently a beta-equal presentation
with this property suffices, by confluence and transport below.
Call this property of F the hypothesis in this note.

Set L = 2n−1. There are finitely many arities aᵢ ≥ 0, tuple
maps B,D,T as in [the earlier result](overlapping-guards.md#1-statement),
and the same open equations at independent variables:

    F B = B T,        T D = D F,        B D = Fᴸ,        D B = Tᴸ.      (1)

Dᵢ(x) has the form λy₁…yₐ.M(x,y) with a = aᵢ and M divergent
at the head, i.e. having no weak head normal form. Tᵢ(v) has
the same initial a lambdas. The inverse maps of
[the word result](lifting-word-equations.md#4-recovering-the-other-composite)
therefore still preserve all closed least-period counts.

For the fixed count one can further obtain equations

    vᵢ = λy₁…yₐ.Gᵢ(v,y)                                              (2)

with each Gᵢ divergent at the head at independent v,y. If
the covering subterms in the hypothesis are all of the form
Ω N, with arbitrary N, then the bodies in (2) can all be
taken to be Ω Hᵢ(v,y), writing Ω applied to the **whole**
value Hᵢ(v,y). Neither the operations Gᵢ nor the solutions
need be independent of y. There is no claim of an operator
that recovers the payload of Ω N on arbitrary inputs.

## 2. Two readings

Use cuts and the preorder of paths from
[§2 of Overlapping guards](overlapping-guards.md#2-comparing-cuts-along-specified-paths),
with one change. At the endpoint of the path p, a cut P
marks disjoint terms Aᵢ which are divergent at the head,
can refer to **any** of the enclosing binders and cover all
free x. Name all enclosing binders at each marked occurrence
from outside to inside, avoiding capture. In the definition
of Dₚ abstract *every* binder in that list. In Bₚ put in its
place the fresh variable vᵢ applied in order to the same list.
Thus Bₚ(Dₚ(x)) reduces to the endpoint, even for an unused
binder. The number of arguments is fixed at introduction
of the mark and does not change along its history.

Transport actual marks just as before. No marked term ever
supplies a lambda for an outside contraction. It stays
divergent at the head under reductions **and substitutions**.
Disjoint marks can now become nested. A contraction of
(λy.M) N can put a mark in N inside a mark in M referring
to y. But descendants of an already nested pair can never
escape their container. Keep both markings in case of
coincidence. The enclosing mark still surrounds the result
when a contraction at its root returns an inner marked term.
The outermost marks of a union still give exactly the outside
positions of all surviving marks of the union. One must allow
an outer position to absorb a formerly disjoint one in making
this statement. More explicitly, transporting the outermost
list and then taking outermost positions gives the same
positions as transporting every mark and then taking the
outermost ones. Every omitted mark started with a retained
ancestor, which continues to surround it if it survives.

For **one** cut at a time give each mark two readings. At
introduction store

    [ Aᵢ   |   vᵢ y₁ … yₐ ].

On the ordinary side use the left term. On the variable side
use the right. Contract according to the ordinary history.
At a step inside a mark change its ordinary side, preserving
its variable side. At an exterior substitution substitute on
**both** sides, including in the variable-side arguments,
using the corresponding readings of the operand. If two
marks become nested the outer variable side takes precedence
in the reading. It can contain the other variable side as
part of a substituted argument. Internal steps may then
erase the actual inner occurrence without touching this
stored argument. The variable reading is the replay of
the exterior computation beginning with Bₚ(v). It has no
free x. At each outermost site restoring vᵢ := Dₚ,ᵢ(x)
for every i gives back the ordinary term there up to beta,
since the original applications do so, substitutions preserve
the equalities and internal steps are beta steps.

For example, consider (λy.Ω (y I)) (Ω x), putting a mark
on each whole Ω application. The two variable sides at these
sites are v y and w. Contraction makes the first reading
v w even though the second ordinary mark has now gone inside
the first. In the variant Ω ((λb.I) y) the ordinary side
can subsequently erase that inner mark. Replacing only the
final visible marks by fresh variables would give the wrong
substitution rule.

## 3. Coherence of the variable reading

The comparison needs the reading **at individual outermost
sites**, not just equality of two results in an enclosing
context. Here is a justification using labelled developments.

Enlarge term syntax by a constructor [M | N] and by a labelled
redex as in [the development calculation](universal-loops.md#2-interchanging-histories).
Develop sets of selected old labels. Substitute and develop
on both branches of a bracket like an ordinary two-child
constructor. Selecting the ordinary side everywhere gives
the ordinary development. Selecting the variable side
everywhere gives a development of the variable reading.
A labelled redex outside brackets has its literal lambda in
that syntax. This suffices to represent every ordinary choice
because a bracket in the operator position cannot provide a
lambda from its ordinary side. A redex at the root of a
marked term gets its label just **inside** the bracket.
In the variable branch one can start with no redex labels.

The two orders of developing a union of old sets give the
identical decorated term, by the substitution calculation.
Projecting to ordinary paths drops any work performed solely
in the stored variable branches. For example a redex in an
operand may have been copied to both branches, with the
ordinary copy erased and a residual in the stored branch
still developed in the square. Such extra work changes only
the beta class representative of that stored term. It can
be omitted. To see the pointwise justification, quotient
decorations of a fixed ordinary marking by beta equality
of the stored readings at each outermost bracket. Ordinary
steps respect this equivalence. A step within one outermost
bracket leaves its stored reading unchanged, and an exterior
step substitutes beta-equal readings in exactly the same
places, possibly nesting them. In particular at the new
outermost brackets the readings are again beta equal.
An extra development entirely on stored sides also respects
this equivalence, since each stored reading undergoes only
beta reductions.

This proves agreement around each ordinary residual square
on the variable readings at individual outermost brackets.
It also gives identical ordinary marking transfers with
their nesting. For a rectangle compose the squares, and
for paths mutually ≤ use the rectangle with empty residuals
on both sides. For marks introduced later work from the path
where they were introduced. This is the coherence needed
for taking further joins of histories. It does not assert
agreement for unrelated proofs with equal endpoints.

## 4. Transfers

Use [the previous precedence condition](overlapping-guards.md#3-a-transfer-that-composes)
at a witness h ≥ p,q. Its transition h/q is internal to Q
and each P mark at h is in a Q mark, allowing coincidence.
Q therefore still has its original disjoint positions with
the same lists of enclosing binders. Read the P variable
side at those Q positions and abstract the whole Q list in
each case. The result is M(P,Q)(v). No external free names
are left besides the P variables. Keep the whole list even
if the actual term at h no longer mentions a binder.

Two witnesses give beta-equal transfers, row by row. As
before their join is reached internally to Q on both sides.
On the P reading this gives beta reductions within those
positions. At the join apply §3 over p. Equality at each
outermost P mark implies equality inside each Q position
since no P mark strictly surrounds it. The two equations are

    Bₚ(v) = B_q(M(P,Q)(v)),         M(P,Q)(Dₚ(x)) = D_q(x).

Replay h/p for the first, reducing the applications of the
abstracted rows to the Q binder lists on the other side.
For the second use restoration at each P site, and that
the ordinary transition from Q was internal. Abstract the
same list on both sides.

**Composition test.** Let h witness P before Q and j witness
Q before R. Over q write α = h/q, γ = j/q. As before the
join of h and j witnesses P before R. Indeed α is internal
to Q. Its residuals over γ stay inside surviving Q marks,
hence within R. All surviving P marks stay inside Q marks
on the other arm. These statements use ordinary markings,
including nested ones. The projection of an internal step
still has only internal residuals. An outside substitution
can enter its site but cannot move the selected redex out
of its surrounding mark.

We claim again

    M(P,R) = M(Q,R) ∘ M(P,Q).                                          (3)

Here is a proof allowing Q copies to enter one another's
arguments. Follow γ on the Q reading, substituting M(P,Q)
for its variables. In parallel follow γ/α on the P reading
at h. After each prefix of γ compare the ordinary Q sites
on its two sides, taking just the outermost ones. They have
identical exterior syntax and positions since the intervening
projection of α is internal to Q. All P marks on the second
side are within these Q sites. The readings **at each of
these sites** are beta equal:

* Initially this is the definition of M(P,Q) applied to
  the Q binder lists, with the applications contracted.
* An internal step of γ does nothing to the first reading.
  On the other side its projection acts within the same Q
  site, possibly in several steps or none. It gives beta
  reductions there on the P reading, skipping steps inside
  P marks.
* For an exterior step of γ the same exterior redex is
  contracted on both sides. Corresponding operands have
  beta-equal readings by the assertion for their Q sites
  and identical exterior syntax. The resulting readings
  at retained Q sites are therefore beta equal under the
  substitutions, even if an operand is copied into another
  site's stored arguments. Copies outside such sites agree
  by the same assertion, and erased sites need no comparison.

One may use one contraction at a time for γ, taking the
inside-first sequentialization of a development. In particular
the proof does not assume that the opaque reading at a Q
site has retained only the arguments still used by its
ordinary side. At j all Q sites lie within R positions.
The induction gives (3) by abstracting the R binder lists.
The projection of α reaches the same P reading as the
chosen witness for M(P,R) up to §3.

## 5. The shifted strings

Repeat [§§4–5 of the previous proof](overlapping-guards.md#4-overlapping-copies-of-one-proof).
For clarity, join all n shifts of the path on 2n−1 factors
and take the outermost transported positions as cut K. At
this moment **introduce fresh brackets** at those positions,
with their own binder lists. The earlier shifts serve to
select positions, not to define the variable readings.

In a string of 2n factors every shift except the first and
last is shared by F(K) and K(F). In the disjoint pair, the
inside computation after the outside one takes place entirely
within the outside marks, because the free name it replaces
was covered. The same holds for any remaining residuals after
projecting over the other shifts. Nested marks still stay in
their containers. Thus F(K) precedes K(F). Its transfer T
gives the first two equations of (1). The third follows
directly from K.

Moving this comparison into additional syntactic operands
F(−) and substituting further powers for x does not change
T. The added applications introduce no enclosing binders,
the marked terms stay divergent at the head, and the original
variable reading contains no x. For a shift by L, (3) gives
Tᴸ. The disjoint square for K against K gives D B. Indeed,
on the inside reading the substituted operand is B(v).
The outside reduction runs with this operand in place of
its free name. It reaches the original outside positions
with precisely this operand substituted wherever that name
remains. One can first substitute the whole inside reduction
into the outside path, without doing any extra contractions
enabled by the operand. The inside binder lists are applied
to their original names, weakened when copied under new
binders. Abstracting the outside binder lists therefore gives
D(B(v)), with no extra lambdas on v. This proves (1).

## 6. Which rows remain?

Write Tᵢ(v) = λy.tᵢ(v,y), using a list y of length aᵢ. We
have tᵢ(D(x),y) divergent at the head by T D = D F, using
fresh y. Therefore if tᵢ(v,y) has a weak head normal form it
can only be

    vⱼ R₁ … Rₖ,                  k ≥ aⱼ.

A lambda or a local variable head would persist. With fewer
arguments Dⱼ(x) would leave a lambda after the application.
Draw i → j in this case. A path of length L would make the
corresponding row of Tᴸ, applied to its full list of names,
variable-headed. At each step enough arguments are present
to consume the full prefix of the next row. Substitution
into its body leaves the next free head and all surplus
arguments on the right. This contradicts D B.

Keep the rows without arrows. At the others replace **only
the leading occurrence** of vⱼ in the displayed weak head
form by its new right hand side, working outwards from the
terminal rows. Leave the arguments alone. The result after
the aᵢ initial lambdas is divergent at the head, by stability
under arbitrary substitutions and extra operands. The new
and old fixed equations at i are equivalent once the fixed
equations at smaller distance hold. Induction therefore gives
(2) with exactly the same solutions. This does not replace
any equation with a statement of agreement on all closed
arguments. The entire abstraction is the right hand side,
as required without eta.

For Ω N sites each P mark in a Q site either coincides with
it or is in N, since Ω contains no such site. Thus each body
is either Ω applied to a term or, at coincidence, the stored
reading vⱼ with its original aⱼ arguments, possibly subject
to substitutions. There are exactly aⱼ arguments in that
case. Replacing the leading heads along the arrows therefore
yields bodies Ω applied to terms, still with the aᵢ original
external lambdas.

## 7. Tests and limits

Ordinary proof pending independent review. Two temporary
Lean 4.33.1 tests from formal/ at 7cdded7 using lake env lean
--stdin, with sources outside the repository:

* OpenCube.lean, SHA-256
  8e6c6ee61105cc6a7eced699166df501a71e3544cd11a3636efdd52a3303d11f.
  PASS. On labelled syntax with brackets, seeSub checks
  substitution for both readings, seeFire checks that
  either projection of a development is parallel reduction
  of ordinary terms, and agree checks both orders of firing
  two selections, including labels copied into stored sides.
* OpenSites.lean, SHA-256
  78fd22f2e6aba7a86034e46af5c1ae8dff0c2a1e9d86b0cc23cdb0d260535852.
  PASS. Extending that test, Agree.subbed and Agree.develop
  check preservation of agreement of the exterior and beta
  equality **separately at each outermost site** under
  capture-avoiding substitution and development. Interior
  ordinary terms and actual uses of binders at those sites
  need not match.

Both use propext and Quot.sound. These tests use explicitly
labelled redexes. They do not prove that the marking of an
ordinary path can always be made, the transition to path
joins, the full composition argument, or the count in Lean.

The extension removes the restriction on scope. It leaves
the divergent cover hypothesis, and does not yet exclude a
finite nonunique system (2). In particular, a name missing
from every finite weak head observation need not have an
obvious finite cover. An infinite productive unfolding might
keep the name forever further down its syntax. Whether a
collision of recursive calls forces a finite cover is a
separate question.
