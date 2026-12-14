# Equating two inputs of a return

14 December 2026 · [issue 119](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/119) · base `a0f9fdf57622960edf64b289aee7e6374f7dd9d0`

## Plan before proof

Resolve [C016](../research/claims/C016.md) at n = 1 in the [original calculus](../research/problem.md).
Use the [two-input question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/295b2fe53c3ddb426779335fd6f7362ca0ef7a31/notes/tree-return.md#7-a-two-input-test-for-the-remaining-question).
Start with exact C and one closed map giving the first label on every datum. Test whether any assignment extending the data can preserve both label equations when inputs are equated. Compare adding one equation, interpolating on arbitrary finite sets with closed maps and using the same maps everywhere. Try to force a contradiction from the need for consistent choices at different inputs, or build a return with the exact kernel. Check the two orders, coincidences on data, mixed inputs, delayed and nonterminating searches. Use the known syntax-only and partial closed examples as controls. Count fixed classes on all closed inputs for any proposed solution. Separate ordinary proofs, scoped Lean conclusions and bounded evidence. Bounded failures stay UNKNOWN. Keep [Q001](../research/questions/Q001.md) separate.

## 1. Result

**Both constructions of [A076](suffix-return.md) fail even with separate
equational proofs.** The proof rules out more than a closed map matching
three values. At a particular third input there is no possible first
label that agrees with the two fixed data under the respective equations.
No algorithm, uniform term, or relation between the two proofs is required.
This holds for the first construction with *any* allowed earlier family
of rules. The second construction passes all the mixed tests of the
first one.

There is a test on single closed terms for **any** exact classifier.
It only mentions the labels and the two distinguished label values.
On one sequence of zeros chosen before the classifiers, both constructions
fail this test at every sufficiently late term. The thresholds can depend
on the two constructions. A further consequence in §6 excludes arbitrary
functions preserving congruences from carrying the two new labels to
two prescribed earlier targets.

**The general existence question stays open.** The descent proofs in
§§4–5 use different facts about the two lists. We have no argument
deriving either set of facts from the kernel alone. The statement for arbitrary C in §2
is a necessary test. No converse from passing it to a closed return
is claimed.

### Setting

Use finite untyped terms with bound renaming and capture-free substitution.
Arguments range over **all** closed terms, including unsolvables. Write
= for β-conversion. There is no η or ω rule. Use the following notation.

    I = e₀,    δ = e₁,    eᵢ = λx.x(x(…x)) with i+1 copies of x,
    ⟨u,v⟩ = λs.s u v,    p = (u,v),    p* = (v,u),
    c(p) = C ⟨u,v⟩,    a = (I,I),    b = (I,δ),    α = c(a),    β₁ = c(b),
    W = λu v w z.z (u u w v),    T(v,w) = W W v w,    L = λx z.z x,
    Z(p) = T(c(p),c(p*)),    A = Z(a),    B = Z(b),    D = { Z(p) }.

The case n = 1 requires c(p) = c(q) iff p E q. E identifies all
diagonals, joins b to b* and otherwise compares both coordinates by
conversion. It respects reversal. Thus α and β₁ are distinct, and
A = T(α,α), B = T(β₁,β₁). By [C016](../research/claims/C016.md)
T reflects both coordinates, L interchanges them and A,B are exactly
the L-fixed classes in D.

Write Θ(x,y) for the least equivalence on closed terms containing β
and the single equation x = y and respecting application on both
sides. Membership is written u ≡ v [x = y]. We never infer a
β-conversion just because it holds in one of these extensions. If
x = y already in β, the extension is β.

## 2. A test without slot encodings

For each closed X, ask whether there is **one** closed pair p with

    c(p) ≡ α   [X = A],          c(p) ≡ β₁   [X = B].             (1)

Call this Hit(X). These are two **separate** theories. Adding both
equations to one theory would identify A and B, and hence α and β₁
given a first map. That would lose the test.

A closed map U with U A = α, U B = β₁ and U X = c(p) suffices for (1).
Indeed apply U to each generator. Even different maps for the two
comparisons suffice if each gives c(p) at X and its correct value at
the one anchor it compares with. Thus failure of (1) rules out arbitrary
finite interpolation by closed maps for any assignment agreeing with
these two data. It also rules out a much weaker property. Suppose q
assigns pairs to closed syntax, q(Z(t)) E t, and whenever two inputs are
equated, their assigned first labels agree in that extension. Apply this
to (X,A) and (X,B) to obtain (1) with p = q(X). Effectiveness and a
second answer are unnecessary. In particular failure excludes the
[rule sought in §7 of the tree test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/295b2fe53c3ddb426779335fd6f7362ca0ef7a31/notes/tree-return.md#7-a-two-input-test-for-the-remaining-question).

For a single term x define S(x) by

    ∃ p,     c(p) ≡ α   [x = α],        c(p) ≡ β₁   [x = β₁].     (2)

Equivalently x belongs to the same class as some label in the
intersection of these two congruences. Every label passes (2).

**Proposition.** Assume exactness and a closed M satisfying just
M A = α and M B = β₁. The following are equivalent.

* Hit(X) for every X.
* Hit(T(x,x)) for every x.
* S(x) for every x.
* S(wᵢ) for unboundedly many i in the single sequence of
  [A083 §3](zero-return.md#3-one-sequence-chosen-before-the-maps).

For the second implication take X = T(x,x). Equating x with the
respective label equates X with the respective datum. Each proof in
(1) therefore gives the corresponding proof in (2). Conversely S(M X)
implies Hit(X), since X = A gives M X ≡ α, and X = B gives M X ≡ β₁.
These two implications may use different witnesses at different inputs.
They do not assert pointwise equivalence of Hit(T(x,x)) and S(x).

S is a positive search invariant under conversion. Guess a Church pair
by a closed program code Y, use c(π₁ Y,π₂ Y) for the common candidate,
and check two finite proofs. Every raw pair is reached up to conversion.
For either proof enumerate a finite tree of the generating equation,
reflexivity, symmetry, transitivity and application, with conversion
checks at joins and both ends. See [Search](../formal/FrontierResearch/TheoryReturn/Search.lean).
One missing value misses a whole β-class. The defining property
of the A083 sequence then forces failure eventually. This proves the
last equivalence. We make no claim that the sequence is computable.

Consequently a single failure of Hit gives, at **every sufficiently
late** zero wᵢ, failure of S(wᵢ) and of Hit(T(wᵢ,wᵢ)). Each wᵢ lies
outside the labels, so the doubled term lies outside D by slot recovery.
It is L-fixed. We use “zero” for a term with no abstraction reduct.
The late terms are distinct by separation of the probes in A083.
This gives a common infinite family for the two lists in §§4–5.


## 3. Reading a proof with one equation

Here the four cells r,s,u,v are **arbitrary closed terms**. Add only

    T(r,s) = T(u,v).                                               (3)

The following description works for closed consequences of (3). It
also controls the intermediate open terms needed when comparing
abstractions. It extends the one-step comparison in
[A076 §5](suffix-return.md#5-all-replacements-fail-at-a-mixed-input).

Use [Shape](../formal/FrontierResearch/Slots.lean) to record the current
two cells of a reduct of an encoding. This relation allows the raw
encoding, the two pending applications, and a wrapper λz.z m whose
inner shape has the opposite order. Its cells are unique. Reduction
preserves the shape with reducts of the cells. Conversely a shape
converts to the raw encoding of its two cells by
[shapeBeta](../formal/FrontierResearch/SuffixReturn/Bridge.lean).

One step can act structurally, with unchanged variables, application
on two steps, and abstraction over one step. At a whole shape it
may instead cross (3). Its left and right cells must then be actual
reducts of the displayed sides, taken in the given order or with both
orders reversed. Either direction is allowed. In an open term each
such reduct must literally be the weakening of a closed term. A
structural step can cross at many disjoint sites. It may also do
nothing. Write m ~ₖ n for k consecutive steps with no intervening
β-conversions. Call a term clear if it has no shape.

**Path lemma.** X ≡ Y under (3) iff some reduct P of X and some
reduct Q of Y satisfy P ~ₖ Q for some finite k.

* Reduction from one side of a step can be followed on the other
  by reduction, retaining one step. Inside a whole replacement
  update the four cells. When a root contraction consumes the
  left abstraction of a marked operator, its shape is a wrapper.
  Expose a wrapper on the other side and contract there too.
  Each argument is now applied to an inner shape, with both
  orders reversed. At an ordinary redex use substitution of
  related terms. Closed cells survive substitution, including
  duplication and erasure of the whole site. This proves replay
  by induction on parallel reduction, then finite reduction.
  Repeating along a chain preserves its length.
* β alone needs length zero by confluence. The generator needs
  length one. Reverse a path for symmetry. To compose two
  comparisons, join the two middle reducts by confluence and
  replay from that join outwards along the two paths. Concatenate
  the resulting paths. Application follows by changing one child
  at a time, padding the other child by identities. This proves
  the forward implication for arbitrary congruence proofs.
* For the converse use shape conversion at a replacement and
  apply L to (3) in the reversed case. Each replacement is
  legitimate under binders. In detail, abstract a closed hole
  as an extra variable. When taking a binder, exchange the extra
  variable and the newly bound one. The term to be plugged is
  closed, so filling before or after that exchange gives the
  same result. At the closed root the filled terms come from
  applying the same abstraction to the two related terms. This
  uses just closed application and β. Compose replacements, then
  include the reductions at the ends.

See [Edge](../formal/FrontierResearch/TheoryReturn/Edge.lean),
[Path](../formal/FrontierResearch/TheoryReturn/Path.lean) and
[Exact.paths](../formal/FrontierResearch/TheoryReturn/Exact.lean).

**First whole replacement.** Given shapes at the two ends of a
length k chain, either both corresponding cells are joined by
length k chains, or **from each end** there are chains of a common
length i < k on the two cells to one of the allowed columns of
(3), possibly reversed. The i and column can differ between ends.

Indeed, until a step replaces the whole shape, its structural
part carries the shape to a shape and projects to one step on
each cell. The fixed W pieces cannot change since they are
normal. At a pending binder a cell that is a bound variable
cannot be marked. A weakened cell stays weakened. To check the
last assertion, if two substitutions agree on a term then they
agree on the other end of any step on that term, by induction.
At a replacement this holds because substitutions cannot change
the closed cells, which determine the substitution result for a
given shape derivation. Apply this with the identity and the
substitution removing and reinserting the extra binder. Erasing
the unused binder gives the projected step. The wrapper case
exchanges the two cells. This proves the assertion in one
direction by induction on k using uniqueness of cells at k = 0.
If the direct projections fail, repeat from the other end by
symmetry. See [Transport.carry](../formal/FrontierResearch/TheoryReturn/Transport.lean)
and [Boundary.eitherEnd](../formal/FrontierResearch/TheoryReturn/Boundary.lean).

### What a chain can read

A term with no shape cannot acquire one by a step, by applying
the preceding transport backwards. Thus clear applications and
abstractions can be read componentwise along a chain. Boxed
pairs admit this reading twice, with unused binders removed. A
normal term stays literally unchanged along the chain since no
shape is normal. By replay, a term comparable after reductions
to a normal term converts to it. In particular tag numbers
are read exactly. At a visible stage argument f (z m), with z
a variable, a whole replacement is impossible. The last cell
z m cannot be a weakened closed term. Thus the payload m can
be followed through all intermediate terms.

Both lists below use the stages of
[LiteralReturn](literal-return.md#2-one-closed-classifier).
We record the comparison used for both. Give each source of a list
an integer weight, constant on both sides of every link. Suppose
sources compared through a chain of length k have equal weight
whenever the left reduct has fewer than n nodes. A chain of length
k between two J-output reducts with left size at most n implies
equal weight of their input sources. This is the
[stage induction](../formal/FrontierResearch/TheoryReturn/Weight.lean)
with k held fixed. For clarity, at stage level j count the current
source plus the tail. Empty tails and the bound name contribute
zero. Adding a next-level item of source M contributes its weight
minus the weight of the first endpoint at j. Advancing the current
stage to that endpoint and adding the item preserves the sum.
The two endpoints have the same weight. Visible operators compare
the smaller payloads as above. Pending abstractions compare
strictly smaller bodies after renaming. The mixed case is excluded
because the pending abstraction has no shape. A nonempty tail cannot
match the name or a head reducing to an abstraction, by replay
and absence of an abstraction reduct for a stage. Thus the two
tail contributions agree by the same size induction. Reading
through the initial abstraction gives the claim.

For a pending list program whose last argument normalizes to its
marker, it suffices that no marked cell converts to the marker.
The last argument then cannot be swallowed by a whole replacement.
At each structural step it still converts to the marker, by replay
to normal form. This proves [Stops.pending](../formal/FrontierResearch/TheoryReturn/Stops.lean).
An exposed box cannot be compared to a pending application, since
its outer abstraction is clear. We use these facts on actual
reducts only. In particular a prefix of a chain need not itself
have ended at another label.

## 4. The first list

Use the classifier of [A076 §§3–5](suffix-return.md#3-the-list-and-the-self-reference),
including the incoming rules fⱼ. Fix raw pairs a′,b′ with a′ E a′*
and b′ E b′*, and form

    X = T(c(a′),c(b′*)).

The result is that if **any** p satisfies

    c(p) ≡ c(a′)   [X = Z(a′)],      c(p) ≡ c(b′)   [X = Z(b′)],   (4)

then a′ E b′. Take a′ = a, b′ = b to refute Hit. Reversing their
roles works as well. Exactness and recovery show X cannot be in D
in these two cases. The proof uses literal J labels for the cells
of (3). Replacing a generator on either side by a convertible term
does not change the generated theory.

Use the auxiliary walk of test 7 in A076 with these same a′,b′.
For clarity, let R be the conversion congruence also admitting
**both** equations from (4), weakened under binders as needed.
Let ∼ on raw pairs be equivalence generated by E, coordinatewise
R and the following rule. Related inputs under R give related
answers from the same row fⱼ, with the same choice of direction.
There is no arbitrary application rule on ∼. The walk is invariant
under simultaneous reversal by flipping the bit in a row step.
A076 gives

    a′ ∼ b′   implies   a′ E b′.                                    (5)

Indeed a walk between them requests their coupling, which
makes both orders of their labels equal. Both extra equations
then hold in β, and every generator of the walk respects E.
Each step of a chain for either single equation gives R on
its endpoints. We will use R only at raw coordinates and at
the arguments of an incoming row. Applying (5) directly to
label equalities in R would be invalid.

Assume a′ and b′ are different modulo E. Fix **one** destination
t ∈ {a′,b′}. We prove

    c(r) ≡ c(s)   [X = Z(t)]    implies    r ∼ s.                   (6)

Compare reducts of literal labels by §3. Induct first on chain
length k, then on the size of the left reduct. Give each source
weight one when its assigned pair is related to r by ∼, zero
otherwise. This respects all links by the list hypotheses and
[A076 §4](suffix-return.md#4-exactness-and-the-two-kinds-of-maps).
Apply the stage induction of §3. For smaller source comparisons
on chains of length k, pending markers normalize, exclude all
labels and give equal addresses, hence equal weights. For exposed
tags the indices agree. Raw tags compare the two coordinates by
R. At an incoming tag the row numbers agree by normality, the
two arguments agree under R and the tag fixes the direction.
Both cases give the same weight.

It remains to compare the two literal data at a forward or
backward tag. Write these data as Z(u), Z(v), reversing the
assigned pairs first if necessary. In the direct alternative of
§3 the first cells have a length k chain with smaller left size,
so u ∼ v. In the other alternative reason independently at each
end. From the u end the two cells are related by shorter chains
to the following possibilities.

* Reaching the mixed column gives u ∼ a′ and u* ∼ b′* by the
  induction on length. Reversal and transitivity contradict (5).
  The reversed mixed column gives u ∼ b′* and u* ∼ a′, with
  the same contradiction.
* Reaching the data column gives u ∼ t or u ∼ t*. Both imply
  u ∼ t by symmetry of t modulo E.

Use the same proof from v. It is essential that the t at this
end is the **same** t. Hence u ∼ v. Reverse back if needed.
All comparisons required in §3 preserve the weight. Since r
has weight one, so does s. This proves (6), including k = 0
when a shorter chain is impossible. Use (6) separately for the
two theories in (4) to obtain a′ ∼ p ∼ b′, contradicting (5).
See [Separate.conflict](../formal/FrontierResearch/TheoryReturn/Separate.lean).

**Control on the orientation.** The proof would fail for an
arbitrary pair and its reverse. For b′ = a′*, X is T(c(a′),c(a′)).
L fixes X. Either equation identifies X with both data by applying
L. A closed map giving the first label on data then identifies
the two labels in that extension. The common candidate p = a′
works even when a′ and a′* are in different E-classes. This is
[Anchors.otherOrder](../formal/FrontierResearch/TheoryReturn/Anchors.lean).
The old obstruction to *one closed map* on three inputs did
apply to this case.

## 5. The list allowing any second cell

The [second list](suffix-return.md#8-a-different-classifier-passes-every-mixed-test)
has closed maps giving both labels at every T(c(p),y), for all y
including Ω = δ δ. The first map therefore witnesses Hit on
every such term. For this list take X = T(m,n) where each of m,n
is a zero or I, independently. Then for **any** target t the
following holds. Put χ(p) = 1 when p belongs to the block of b
and χ(p) = 0 otherwise.

    c(r) ≡ c(s)   [X = Z(t)]    implies    χ(r) = χ(s).             (7)

This uses only the schedule of the second list. It makes (1)
impossible since χ(a) = 0 and χ(b) = 1. In particular it works
at T(I,I), on any doubled zero and with two distinct zeros.

Induct on length and left size as in §4, now using χ as the
weight. It respects E and is invariant under reversal. At a raw
tag it suffices to transport an equality to either of the normal
terms I,δ along a comparison. This follows from §3 in both
directions. At a forward or backward tag we have first cells
that are literal labels and completely arbitrary second cells.
In the direct alternative use only the first projection and the
smaller left size. In the shorter-chain alternative, at either
end that first cell cannot reach m or n. A literal label is an
abstraction with no normal reduct. A zero cannot reach an
abstraction, and the chain preserves the distinction by §3,
since any reduct of a term with no abstraction reduct also lacks a
shape. A comparison with I would force a normal reduct. So the
first cell reaches one of the two literal labels for t,t*.
By induction on length the source has weight χ(t) at either end.

For the pending case, each marker is a closed normal form
different from I. A zero cannot convert to it since a closed
normal form starts with an abstraction. A literal label cannot
convert to it either. To see the last assertion, strip the one
binder of J. Its body is a stage with no weak head form even
after substitution, by [Exclusion.hidden](../formal/FrontierResearch/DuplicationGroups/Exclusion.lean).
A normal reduct would expose a head, contrary to
[hiddenNF](../formal/FrontierResearch/DuplicationGroups/Normal.lean).
This justifies the pending argument of §3 and finishes (7).
See [Wide.preserved](../formal/FrontierResearch/TheoryReturn/Wide.lean).

The first-list and second-list hypotheses are separate. Their
common failures at late zeros follow from §2, using the direct
first maps of the respective lists. See
[Consequences.joint](../formal/FrontierResearch/TheoryReturn/Consequences.lean).

## 6. Prescribing earlier targets

There is an obstruction to changing the two labels by an arbitrary
function. Write G for any function on closed terms such that

    G(x) ≡ G(y)   [x = y]     for every x,y.                       (8)

This implies compatibility with β by taking x = y in β, and
preservation of every closed applicative congruence by leastness.
Conversely preservation of all these congruences gives (8).
Application of a fixed closed term is one example. G need not be
computable or represented by a term.

Suppose S(x) fails and H is any closed map taking all closed
arguments into the labels. There are **no** terms y,r,s such that

    H r = α,      H s = β₁,
    y ≡ r  [x = α],      y ≡ s  [x = β₁].                          (9)

Indeed H y is some c(p). Applying H in the two theories gives
(2), a contradiction. Thus G as in (8) cannot meet H(G(α)) = α,
H(G(β₁)) = β₁, by taking y = G(x). This uses the all-input
assumption on H at the single y, possibly unsolvable.

**Consequence for any previously specified pairs.** Give a uniformly
computably enumerable list of pairs of disjoint β-closed enumerable
sets of closed terms, (Pⱼ,Qⱼ). Disjointness is required within
each pair. There is an exact C with both equations on data such
that, for each j,

* some closed Hⱼ sends Pⱼ to α, Qⱼ to β₁ and every term to a label,
* no G as in (8) can send α into Pⱼ and β₁ into Qⱼ.

Use the first A076 construction. Request the partial rule giving
a on Pⱼ and b on Qⱼ, compatible by disjointness, and extend
as in [A076 §2](suffix-return.md#2-delaying-the-assignment).
The extensions take every input to some pair, up to E. A pending
search yields closed syntax even on nontermination. The first
answer map for the row is Hⱼ. Take for x the first data reader
M applied to the mixed input of §4. By (4) and §2 this x fails
S. Now apply (9). The same x works for the entire list.

In particular, given two distinct closed β-classes, use their
enumerable conversion classes, and include both orders if desired.
There is a closed map from the given ordered pair to the new
ordered pair. There is **no** reverse map preserving all the
congruences. One can repeat this with all earlier pairs on any
finite initial list. If those pairs are labels from other exact
classifiers, their data and labels can both be included as targets.

This is an order of quantifiers restriction. The new pair is
constructed **after** the target list. The statement supplies no
way to include the new pair itself on that list. A list covering
every distinct ordered pair would contradict the identity function.
An earlier classifier satisfying both return laws would just
provide another possible pair of targets.

[Consequences.noBridge and noOld](../formal/FrontierResearch/TheoryReturn/Consequences.lean)
check the obstruction, with the latter taking a total row and
the incoming links explicitly. The existence and extension of
the prescribed lists here use the ordinary construction of A076.

## 7. Return laws and control counts

For arbitrary C suppose U,V satisfy

    ∀ X,  ∃ p,  U X = c(p)  and  V X = c(p*),
    ∀ p,  U Z(p) = c(p).

The first label gives (1), and thus (2) everywhere for exact C.
At Z(p) the joint witness q satisfies q E p by exactness, so
q* E p* and V Z(p) = c(p*). Therefore R X = T(U X,V X) has
range in D and fixes all of D. F X = L (R X) acts by reversal on
D, satisfies F³ X = F X for all X and fixes exactly A,B on all
closed inputs. Indeed its output is always in D. These are
[conditional claims](../formal/FrontierResearch/TheoryReturn/Consequences.lean).
No combination of the positive controls below supplies these
premises for one classifier and one pair of maps.

* Any first map on the data witnesses Hit at every datum.
  The second list passes every first-list mixed challenge by
  [Anchors.allMixed](../formal/FrontierResearch/TheoryReturn/Anchors.lean).
  It fails the two-anchor test of §5. The two tests are distinct.
* A constant classifier with its constant maps passes the laws
  but lacks the kernel. At an exact classifier, returning the
  same diagonal label in both directions everywhere passes the
  joint range law but misses the B instruction. See
  [constantTest and rangeOnly](../formal/FrontierResearch/ZeroReturn/Controls.lean).
* For both direct choices U = op 1 and V = op 2 of A076 the
  restricted count is two, and the unrestricted count is
  **countably infinite**, with infinitely many classes outside D.
  The first case uses [extraClasses](../formal/FrontierResearch/ZeroReturn/Controls.lean).
  For the second, [Count.wideCount](../formal/FrontierResearch/TheoryReturn/Count.lean)
  checks the extra argument of [A076 §8](suffix-return.md#8-a-different-classifier-passes-every-mixed-test)
  which previously had an ordinary proof. Both use the actual
  closed tagged fixed points of [A076 §7](suffix-return.md#7-counting-the-direct-proposal).
  Countability above follows from finite syntax.

For the last check, write Yᵢ for the fixed points and J for the
literal output abstraction. At a common reduct of Yᵢ with
T(c(p),z), for arbitrary z, a pending Yᵢ forces z = eᵢ by
its last argument. Unfolding Yᵢ and recovering both slots
instead gives z = J(⟨Yᵢ,e₁⟩), which cannot normalize to eᵢ.
Otherwise compare the first slots. Leaving the exposed tag
⟨Yᵢ,e₂⟩ requires a smaller join with an exposed second-return
tag. The raw tag has a different numeral and a pending program
is an application. Thus there is a strictly smaller join of Yᵢ
with some T(c(p′),z′), using literal J cells throughout. Descent
rules out every such join. For a join of Yᵢ with Yⱼ at i ≠ j,
two pending terms would have equal markers, and one pending
term would make an exposed second slot normalize to a marker.
If both are exposed, the first-slot comparison either requires
a smaller join of the same two terms or a join just excluded.
This proves separation and exclusion, including reductions under
binders. It uses no bound on reduction length.

The earlier code-only control in
[the tree test §5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/295b2fe53c3ddb426779335fd6f7362ca0ef7a31/notes/tree-return.md#5-a-total-algorithm-that-no-closed-map-matches-twice)
defeats one particular completion for each exact C. Here the
quantifier over assignments is universal at the two lists. Even
when a rule on codes has only two fixed classes, that count
requires a closed implementation to answer
[Q001](../research/questions/Q001.md).

## 8. Evidence and remaining question

The scoped [proof files](../formal/FrontierResearch/TheoryReturn/)
at [9c960f4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/9c960f406900fc67ddc6f81f42b682bf08af31a1)
were checked in a fresh local clone, detached at that commit.
All 15 modules built and passed individual kernel replay. Statement
and axiom readback matched the 157 source theorems. Of those, 30
use no axioms, 8 use only `propext`, 81 use `propext` and
`Quot.sound`, and 38 also use `Classical.choice`. No unchecked
proof was added. The first audit script accidentally included
newlines in two names that ended their declaration line. Reading
names up to whitespace gave exact agreement with the same log.
Lean 4.33.1 on arm64 macOS, one worker. From `formal/` run

```sh
set -e
export LEAN_NUM_THREADS=1
lake env lean --version
lake build +FrontierResearch.TheoryReturn.Count
for unit in Edge Transport Path Exact Read Weight Boundary Stops Separate Wide Anchors Search Scalar Consequences Count
do
  mod="FrontierResearch.TheoryReturn.$unit"
  lake env leanchecker "$mod"
  { printf 'import %s\n' "$mod"
    awk -v m="$mod" '/^theorem / {print "#check " m "." $2; print "#print axioms " m "." $2}' "FrontierResearch/TheoryReturn/$unit.lean"
  } | lake env lean --stdin
  printf 'Verified %s\n' "$unit"
done
```

* [Exact.paths](../formal/FrontierResearch/TheoryReturn/Exact.lean)
  is unconditional for any four closed cells and closed
  consequences. [Scalar.criterion](../formal/FrontierResearch/TheoryReturn/Scalar.lean)
  assumes an exact C, the two equations for M and a universal
  sequence. [Sequence.sequence](../formal/FrontierResearch/ZeroReturn/Sequence.lean)
  supplies the latter with classical choice. [Consequences.realized](../formal/FrontierResearch/TheoryReturn/Consequences.lean)
  takes both full laws as hypotheses.
* [Anchors.narrow and wide](../formal/FrontierResearch/TheoryReturn/Anchors.lean)
  concern specific list interfaces. The first requires `ListData`,
  `Numbers`, `Close`, `Requests` and `Covers`. The second
  obstruction uses `First.Schedule`. Its positive control needs
  `First.Wide`, and the count adds `Covers` to the schedule.
  Existence with those hypotheses is the ordinary argument of
  A076. We did not formalize its compiler or assume a generic
  classifier has such a schedule.
* The finite proofs in §2 have no imposed length bound. There
  is no conclusion here from search exhaustion. Any bounded
  failure is UNKNOWN. The scope excludes shared imports,
  shared audits, independent review and integration.

**Next question.** Can any exact C with the first map on data
satisfy (2) on every closed argument? Equivalently, can each
intersection Θ(x,α) ∩ Θ(x,β₁) put x in a class meeting the
label range? A negative answer would rule out C016 at n = 1.
A positive answer would still require coherent choices across
different x, the reversed labels and a single closed implementation
of the two maps. A failure of this retraction does not decide Q001.
