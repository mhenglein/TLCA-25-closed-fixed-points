# One bare input in every closed presentation

21 December 2026 · [Question and first test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7929073561) · [A123](../finite-without-return.md) · [A139](../fixed-traces.md) · [Earlier injection](../route-c-unanchored.md)

## Result and scope

Take exactly the normal generators of A123 §2. Write J for their closed
classifier, L(x) for the literal output λa.B₀(x) and Pₖ,Qₖ for the two
printed ends at level k. Use only finite λβ. All equalities are β unless
we specify syntax or a direction. A class is listed
if it contains a Pₖ or Qₖ. Allow arbitrary pairs and repetitions.
Write ≈ for the least **equivalence relation** on closed terms
containing β and every pair (Pₖ,Qₖ). No compatibility with application
is imposed on ≈. Any unlisted class is an entire ≈ component. A presentation G is a closed term with
G v = J v for every closed v. We do not assume G = J.

**Input lemma.** If there is even one unlisted class, every presentation reduces to an abstraction whose body
is a finished A123 forest under its binder. Exactly one payload reduces
to the bare input variable. After reducing that slot, the other payloads
jointly give a fixed finite multiset of listed **components** at
every closed input. They need not reduce to closed terms while the input is free.

**Finite menu theorem.** Let Y be a closed term with Y f = f (Y f) at
every closed f. If Y G★ is unlisted for even one presentation G★, J
has infinitely many distinct closed fixed classes. More precisely, put

    R = λr t.L(r r t),            Z(v) = R R v.

Suppose Y G★ is unlisted for one presentation G★ and Z is constant on
closed inputs. For any finite menu of presentations G₁,…,Gₙ chosen in
advance there is one closed H, depending on G★ and the menu, such that

* J (H q) = H q for every closed q.
* H q = H r if and only if q = r.
* No H q equals p[Gᵢ/f] for any menu entry and any productive p(f).

A term p(f) with only f allowed free is productive if it belongs to a
set of such terms in which each member is β-equal to f n for some n
in the set. This is the Live condition of FixedTraces.Demand.
The menu can include G★. It is fixed before choosing H. Avoidance of
all presentations at once would be false since H q will itself be a
choice at a new presentation. The fixed set throughout is that of J.

**Uniform strengthening.** Under the same two hypotheses there is a
single closed H′ such that H′ n̄ q is J-fixed and unlisted for every
natural n and closed q. Equality of two results forces equality of the
indices and β equality of the arguments. For each presentation G there
is an effectively obtainable threshold after which **every** row misses
all p[G/f] with p productive. Only n is restricted to numerals. There
is no restriction at all on q. No finite menu is needed to choose H′.

The finite-menu proof and uniform strengthening have had separate
independent mathematical reviews. [Lean tests](#targeted-lean-tests)
cover parts of the input argument, numerical interpretation and
conditional implications for descent. They do not formalize this theorem.

## From a zero to an open presentation

First choose one unlisted closed term A. By the
[specified waiting program](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/9080c1098a6fda54fb3b8ee77c96bab4b57fadb0/notes/binder-return.md#a-waiting-program-with-a-specified-failure-path)
construct z which searches for a β proof that z equals any printed end
and decodes the text of A on success. Store only its number in the
instruction, so even a zero A requires no inserted zero subterm. Use a
numerical index that computes the actual text of z without running the search. Only positive proofs are tested.
A return would list A. Thus z is an unlisted zero, and each of its
reducts can be advanced to an application whose two parts contain no
closed zero. This last property is about whole cofinal stages.

Take a join of G z and L(z) and continue it to a finished forest from
the latter side by A123 §2. Mark z on the G side. A mark cannot supply
a binder. Replace all its surviving descendants by x, skipping steps
internal to marks and replaying exterior steps, also under binders.
Each survivor is a closed zero so occurs inside a payload by A123 §3.
This gives an actual reduction G x →* λa.B with B the same forest
shape and open payloads pᵢ(x). The generators, indices and a are
untouched. To recover the operator itself, factor this reduction into
weak head steps followed by a restricted suffix. To reach the binder,
the head path consumes x after G reaches λy.b. Rename y to x. The
rest is a reduction of b to λa.B, which can run under λx.
Consequently G →* λx.λa.B. No η rule or open extensionality is used.

Write [v] for the ≈ component of a closed term here, and add components
as finite multisets. Let E count a front component [Pₖ] for each tail
application at its own level k, including nested applications. At
**every** closed v, using the indicator of each component in A123 (3),

    Σᵢ [pᵢ(v)] = [v] + E.                                           (1)

At v=z exactly one position hits [z]. At v=P₀ no position does. Since
z is unlisted, a hit means actual β equality with z. Continue a join
of pᵢ(z) and z to one of the clean stages just described. Replaying
the left path with x replacing surviving marks yields either x (a mark
at the root) or the entire closed stage (no marks). There are no other
locations for a closed zero. The closed case contradicts the miss at P₀.
Thus pᵢ(x) →* x. There is just one such slot since each would hit at z.
Reduce it and cancel it in (1). Every other payload takes a listed
value at **every** closing, even if it is not openly closed.

**The original Ω versus I test.** If all printed pairs already agree in
β then ≈ is β. No unlisted class is needed for this version of the
input lemma. Lift the forest at Ω = (λx.x x)(λx.x x). At Ω there is
one more occurrence of its class than at I = λx.x, even if Ω occurs
in E. Some position therefore hits at Ω and misses at I. The same
marking argument applies since Ω only reduces to itself and its two
halves are normal. For uniqueness take a Church numeral outside the
finitely many classes of E. There is only one hit at that numeral.
Without agreement, counting the individual β-class of Ω may fail
the required link invariance. The unlisted wait avoids this problem.

## Two different uses of a join

We need two facts about arbitrary finite forests with open payloads
independent of a. A term is grounded if it is β-equal to a closed term,
equivalently if it has a closed reduct by confluence.

1. For a common reduct r of two finished outputs, each selected payload
   on the first side joins some original payload on the second side or
   a printed end at a term strictly smaller than r. Size means the number
   of syntax nodes. No closing substitution has been applied.
2. Convertible finished outputs have the same multiset of **ungrounded**
   open β-classes in their payloads. This assertion has no size bound.

Here is the size argument in 1. It follows the
[selected argument proof](../fixed-traces.md#2-two-positions-inside-one-output)
but uses the literal normal A123 generators. At fresh a these are

    f₀ = λf g t y z.f f g t (a E(t)) ((f f g s(t) y (g f g s(t))) z)
    g₀ = λf g t.(f f g s(t) (a D(t)) (g f g s(t))) (g f g t).

In this display E(t), D(t), s(t) have their meanings in A123 §2,
independent of the name E for the offsets in (1). Let Hₖ(p,V) be
f₀ f₀ g₀ k̄ (a p) V and let Gₖ be g₀ f₀ g₀ k̄. A tail V is Gₖ, a stage
at k+1 applied to another tail at k, or a fresh name for a pending
tail argument. Permit unnormalized indices convertible to the designated
numerals. All payloads avoid a and all pending tail names. We track
one chosen position on the left. On the right every available payload
must be one of the original right payloads or a closed print, up to β.
For the actual directed conclusion below keep the original spelling or
a **reduct** of it. Newly exposed prints may be taken in their actual
closed, possibly unnormalized spellings.

Prove the assertion for pairs of stages and pairs of tails together by
strong induction on the node count of the shared reduct. An induction
step returns a join at a proper part of that reduct. Factor each stage
path into weak head blocks, an incomplete block, and a restricted suffix.
A complete five-step block sends

    Hₖ(p,V) →* Hₖ(E(k̄), Hₖ₊₁(p,Gₖ₊₁) V)

up to index spelling. It keeps the selection exactly once and introduces
only a closed payload. The head therefore never reaches a binder without
arguments. After 0,1,2,3 contractions of the incomplete block the final
two operands are a p and V for the **current** head p. After four,
the immediate operator is a binder whose body is the next stage with
Hₖ₊₁(p,Gₖ₊₁) applied to the bound tail name in its tail. In each case
the last operand is V. The restricted suffix reduces the displayed
parts separately, also inside the binder.

* If the selection is now in V, use induction on the right operand.
  Otherwise compare the immediate operators. For two applications
  their final operands give a join of a p with the corresponding
  a p′. Strip a. A binder cannot equal an application. For two binders,
  open both at one fresh name. The chosen occurrence now lies in the
  indicated child of the body. Apply induction to the strictly smaller
  bodies, allowing that name as the pending tail. Opening preserves node
  count. No old payload can acquire the name by reduction.
* In the tail comparison a selected occurrence requires a first stage
  applied to a further tail. No stage can reach a binder, so the two
  children reduce independently. A bare name cannot match the result.
  For Gₖ on the other side the first three head contractions can be
  taken first. At any earlier stop its immediate operator still reaches
  a binder even after the suffix, by confluence, unlike a stage. The
  three contractions expose Hₖ₊₁(D(k̄),Gₖ₊₁) Gₖ. Descend into the
  corresponding child, again strictly smaller.

Strip the common outside binder before applying this induction.
The endpoint for the selected payload is reached by the given
directions, including when the opposite source is a freshly exposed
print. Its size is strictly smaller than the original join. In
particular, when the other original payloads are all closed we obtain
an actual smaller **closed** reduct. We do not first advance the join.

For 2 we may instead increase the size. Continue a join to a finished
forest by developing all old redexes and completing the blocks at the
old nodes on one side, as in A123 §2. Free names within payloads cause
no new boundary redex, since a protects each payload. Use as weight
the indicator of any **open β-class** having no closed representative.
Every newly exposed printed value has weight zero. Along any reduction
between finished forests, compare the stage spine lengths after head
factorization. A target with five operands forces a complete number
of blocks. Strip a and recurse on the smaller target tail. A tail
application reduces separately in the two children and cannot reach
Gₖ. A Gₖ reaching a tail application starts with its three-step block,
as above. Both scores for Gₖ against Gₖ are zero. Induction on the
finished target now preserves the sum, with no offset. Apply this to
both paths to obtain 2. This comparison need not match the occurrences
chosen in 1.

## A tag that detects an open argument

Suppose Z is constant on closed arguments, with value M. Then M is
listed. Otherwise take a smallest join of Z(I) and Z(K), with
K = λx y.x. Before the first output binder, both possible head stops
retain the supplied final argument. The two normal arguments differ.
A binder cannot match either stop. At the binder the join is a join
of L(Z(I)) and L(Z(K)). By 1 the old slot cannot meet a listed end
and gives a smaller join of the same two terms.

For open v, if Z(v) is grounded then v is grounded. In a closed reduct
of Z(v) the pre-binder stops give a closed reduct of v in the final
argument. At the binder, compare the path from L(Z(v)) with its copy
closing every parameter by I. The endpoint stays unchanged. Fact 1
gives a smaller closed reduct of Z(v) since all right payloads and
prints are closed. Induct on the size of the original closed reduct.
The converse is by congruence.

Let U be any closed term with no abstraction reduct. For closed q,r
and open a,b we have

    Z(U q a) = Z(U r b) ungrounded  implies  q = r.                  (2)

Use a smallest join. Before the binder the last operands meet. Neither
application with head U can fire at a head boundary, so their two
arguments meet separately. At the binder use 1 as above. No closed
end can match an ungrounded term. The recursive alternative contradicts
minimality. Also Z(U q a) is grounded exactly when a is grounded, by
the preceding paragraph and the same splitting of applications.

## Add more tags than the menu can supply

Use the open presentations just obtained, including that for G★.
In each chosen reduced template first reduce the bare slot to the
literal variable x. At input a the exposed payload there is now a itself.
Choose m strictly greater than the number of payload positions in **each**
of these reduced templates, including that of G★. Choose an actual end
Pₖ = M or Qₖ = M in β.
In the forest of G★ obtain a node at level k by k successive front
expansions, following the new first child. In the Pₖ case expand its
head m further times at that level. In the Qₖ case follow its tail
at level k to the terminal generator and expand the generator m times,
always continuing at the terminal generator of the same level. Either
procedure adds m payloads in the actual β-class of M and keeps every
original payload once. Replace just these m new payloads by
Z(U q x). Abstract x to get D_q. The construction is one term in U,q.

Whatever the closed U and q, D_q agrees with J on all closed inputs.
When U = λq x.I, D_q = G★ even under the binder. This last assertion
uses the actual expansion of G★ and the closed equality Z(I) = M.
No extensional inference is used.

For now assume U has no abstraction reduct. Fix an unlisted J-fixed X.
Suppose the open outputs of D_q at a and of a menu member at b join
at r, where a and b each admit some closing substitution to X. The
substitutions may differ. The same argument below applies to D_q
against D_s with q ≠ s.

Select the bare a on the first side. Every other payload on the
second side takes listed values under every closing substitution.
Use one substitution closing a to X and extend it arbitrarily to any
remaining names. This also closes b, whose extra positions are listed
at every closing. Thus 1 gives
a join of a and b **strictly smaller than r**. If a is ungrounded,
the m copies of Z(U q a) are ungrounded. Fact 2 requires that class
at least m times on the right. A menu member lacks enough original
slots. For D_s the added slots at levels before k are closed and
the slots of its original G★ are too few. Thus at least one of the
m tags on its side would have to match, contrary to (2).

Hence a is grounded and so is b by their join. Both are openly equal
to X by specializing their closed reducts. They therefore have binder
reducts before closing, since X = J X. Retain the **original** smaller
join. The use of a finished continuation to count tags did not replace it.

This is precisely the open hypothesis Split of
[Descent.separate](../../formal/FrontierResearch/FixedTraces/Descent.lean).
The other hypotheses hold. Both operators have literal abstraction
outputs. For the Back hypotheses, an input y with either
output equal to X has J y = J X, hence y ≈ X by A123 §2 and y = X in β
since X is unlisted. Use the bodies below λx.λa as the two templates.
Split quantifies over arbitrary free names, with separate substitutions
to X. It gives the two open binder reductions and the strict join
just proved. X itself has a binder reduct by fixedness. Productivity
gives Live for both raw programs. Installing the reduced operators
preserves the two β equalities to X by congruence, giving the two Ans
premises. Thus no productive terms at the two operators have common
value X. This step uses the implementation-independent descent, including
its argument under pending binders. It does not specialize a theorem
for the old C021 generators to new ones.

## Force an unlisted choice

Let H q = Y D_q. Use the [numerical wait](../route-c-unanchored.md#put-an-open-tag-in-the-extra-position)
for U. Search for any proof H q = Pᵢ or H q = Qᵢ with q closed. The
program can compute its own finite text by the recursion theorem.
Building D and H runs no search. On a hit return λq x.I. Without a
hit the successive bounded tests continue by head steps forever, so
U has no abstraction reduct. A hit would give H q = Y G★ unlisted,
a contradiction. Hence all H q are unlisted and the no-binder case
applies. They are genuine J-fixed points by closed agreement. Y f is
productive by the two inert tests in [A139 §6](../fixed-traces.md#6-from-closed-choices-to-the-theorem).
The two open comparisons give avoidance and injectivity. The converse
for equal labels is congruence.

If Z is nonconstant its closed range is already infinite by the
finite range property, and every Z(v) is J-fixed. This proves the
unconditional infinitude implication. In the constant case the
construction also avoids any computably enumerable set of closed
classes containing the ends but missing Y G★, by using that set as
the target of the same wait.

## Uniform avoidance after a threshold

We can carry out the same construction at once for rows of increasing
size. Let π★ be the number of payloads in the chosen reduced template
of G★. In row n add mₙ = π★ + 1 + n tags. For the label use the
pair ⟨n̄,q⟩ = λz.z n̄ q. Two such pairs are equal exactly when their
indices coincide and their second arguments are β-equal, by applying
the two selectors. In particular every row can still take an arbitrary
closed argument, even a zero.

Here are the effectiveness details. The template of G★, level k and
choice of side are fixed finite data. A program given n writes the
closed syntax of

    Aₙ = λu q.λx.(the expanded output with each added slot
                 replaced by Z(u ⟨n̄,q⟩ x)).

Use the same front or tail instructions as above, making exactly mₙ
insertions. This is finite syntax manipulation. It neither evaluates
the waiting instruction nor needs a code for q. By numeral
representability and the [closed term interpreter](../../formal/FrontierResearch/Interpret.lean)
there is one closed A with A n̄ = Aₙ for each n. Thus the comparisons at
the reduced templates apply unchanged by congruence, including under
λx. No interpretation at nonnumerals is asserted.

Take a single numerical wait U searching over n, **all** closed q,
indices i and both ends, for proofs that

    H′ n̄ q = Y (A n̄ U q)

equals an end at i. Here H′ means the closed term
λv q.Y (A v U q). It is enough for the search to construct the text
of the expression on the right, using the same numerical fixed point
as above. If it succeeds return λq x.I. Then at its own row the
operator is openly equal to G★, which contradicts the choice of G★.
So U stays a zero and every entry is unlisted. Closed agreement gives
genuine fixedness at each entry.

For any two entries use the smaller-join argument with the first
entry on the left. Its mₙ tags outnumber the **original** π★ slots on
the right, regardless of the right index. The newly printed but
untagged positions are closed. Thus any ungrounded comparison would
identify a pair of tags across the two sides. By (2) this would equate
the two labels. For different labels Split and descent apply as before.
For equal labels use congruence.

Given G with the promise of being a presentation, obtain any reduced
template with one literal bare slot by the input-lemma construction.
This can be done by finite proof search. Keep the computable wait z
used there, find a join of G z and L(z), finish it by the forest
advances and replay with x. Dovetail reductions of each payload to x
until one succeeds. No test of the promise or of inequivalence is
needed. If π(G) counts the original positions there, every n with
mₙ > π(G) works, in particular every n ≥ π(G). Hence an individual
presentation can meet only finitely many rows. The threshold argument
alone does not bound the number of hits in one row. The theorem does
not avoid the union of all presentations.

## Targeted Lean tests

[Both exact stdin blocks](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7930093486)
were checked with Lean 4.33.1 on the formal sources of 035ddde.
The first has SHA-256
`75569bcdfa7410fb27507de81eb03fc67d583e306d82dbdd281c3bd20c3e6f10`.
From `formal/` the command was `lake env lean -j1 --stdin`.
The declarations hit, bareSlot and uniqueSlot prove the open Ω
dichotomy, existence from the two counts, and uniqueness given a
third count of one. They use Probes and the actual untyped syntax.
The axiom printout for hit gave propext and Quot.sound. The two
count statements also use Classical.choice.

The second input has SHA-256
`c7765a22c2cd00aa4f0f812be28580b759ecd443178b6dec4cc3336c78c3d1e1`.
Under Good z, the clean-zero hypothesis above, hit and change prove
the open dichotomy and the consequence of a miss at a second input.
The declaration productive needs only pointwise fixedness at every
closed operator. Their axiom printouts gave propext and Quot.sound.
An independent check reran both blocks with matching hashes. No proof
admission. The construction of z, the counts in (1), the head comparisons for A123 and the finite menu
theorem are ordinary arguments, outside this test.

[Further exact inputs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7930920235)
checked reader and normalEnumeration on Church-numeral codes, decoded
with arbitrary arguments, and forbidden and overlap with explicit
premises using the imported descent theorem. These require the actual
smaller-join, binder and Back hypotheses as indicated in the input.
Lean 4.33.1 passed with warnings treated as errors on the formal tree
of 035ddde. The construction of Aₙ on syntax, the wait and its application
to arbitrary forests remain outside this check.

## Remaining question

Can a closed unlisted fixed X be realized as Y G for one such
presentation and a pointwise fixed point combinator, or can one
obtain the same strict descent directly from its fixedness proof?
Under a finite fixed count the theorem already makes each Y G listed.
Obtaining such a representation would exclude any unlisted fixed X
in that case. No such representation follows from the proof. A direct
comparison would instead have to extract a smaller join from the given
fixedness certificate in place of Live. Several listed fixed classes,
operators outside A123 and [Q001](../../research/questions/Q001.md)
remain open.
