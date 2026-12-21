# Every composition using an auxiliary map can miss the entire periodic set

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7915037144) · [Problem](../research/problem.md) · [Tests](../experiments/route-c/halves.py)

**Ordinary argument in pure λβ.** Start with any closed F and its
[periodic print lift](route-c-rooted.md#three-closed-tests) H. This is
an injection with exactly the periodic action of F up to bijection.
Take words in H and the following computable family of closed injections
Vᵢⱼ, with levels i and columns j starting at zero. Composition puts
the outer letter first. Use H = λz.H°[z] with the pair and classifier
body literally inserted. The equations hold even with z free.

    V(i,j) z = H(V(i+1,j) (V(i+1,j) z)).                                    (1)

Call a word mixed if it uses at least one V, even if it uses no H.

* Every mixed word has a closed injection of **all** closed β-classes
  into points of each prescribed least positive period. Its entire
  image consists of nonperiodic H-points with computable H-histories.
* Intersections of the periodic sets of any two mixed words are
  decided by a word test independent of F. Even taking F constant
  or identity makes no difference to these counts and intersections.
* Under a hypothetical finite count above one, choose the family so
  that **every** closed program T distinguishing two fixed tuples by
  eventually fixed outputs misses even eventual fixedness throughout
  certain full products of these images. This applies to every mixed
  periodic solution, with no restriction to a particular generator.
  Without exhaustion [one success gives a new F-solution](#extracting-an-actual-new-answer).

This tests a transfer from (1) to the original fixed count. The
[stationary law](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/671e65a32937c37d4178fb4e53ba92e0bc41e52e/notes/universal-dec20.md#9-the-same-bound-at-every-input-depth-even-after-all-word-choices-agree)
V = H ∘ V² would make each V-fixed point H-fixed. Allowing even a
single sequence of changing levels loses that implication completely.
We do not construct a stationary V retaining two given solutions.

## Testing equality before building the maps

Write h for H. Expand any two words to a common level n at least
their largest index i, using (1) on letters below n. Write vⱼ for
the resulting level-n letters. Raising the common level once replaces
each vⱼ by h vⱼ vⱼ and leaves h alone.

Remove the common prefix. If both remainders contain some v, they
stay incomparable by prefix at every later level. Their first v's
either have different columns or have different numbers of preceding
h's. Raising the level adds one to both numbers and preserves both
columns. Otherwise one remainder is hᵏ, possibly empty, and after
at most k more expansions the results are prefix comparable. The
first version of this test rejected h versus v too early. In fact
v expands to h v v.

We force **disjoint images** in the persistent split case. Search at
stage n for a certified equality U x = W y on any two closed inputs
with such a split at level n. Test only bounded codes and levels below
n, increasing bounds fairly. On a hit make the level-n instruction in
every column return the operator

    Pⱼ z = ⟨z, Ω numeral(j)⟩,       Ω = (λx.x x)(λx.x x).

These injections have pairwise disjoint images, also disjoint from
im H since the second field of H is a classifier abstraction. The
normal numerals differ, and Ω only repeats itself. On a first hit
let U′,W′ be the expansions to n with P as the final letters in
place of the level-n ones. All three comparisons below are on
unchanged texts in the same β theory.

    U′ x = U x = W y = W′ y.

The middle proof is the certificate itself. The outside proofs follow
by congruence from (1) at earlier levels and the actual reductions
V(n,j) →* Pⱼ at this hit (up to β). Neither x nor y is edited, even
if it contains the same program, its index or the entire search.
Cancel the common prefix of H's and P's. The two next letters have
disjoint images, a contradiction.

With no hit, the test proves the assertion for every persistent split.
In particular hʳ vⱼ versus vⱼ for r > 0 excludes **every** periodic
output of Vᵢⱼ. Any outer H prefix preserves nonperiodicity by injection.
An H-predecessor of a mixed output is obtained by stripping one outer H,
first expanding the outer V if necessary. A mixed word remains, so
this works indefinitely. Conversely, in the comparable case the longer
word has image contained in the shorter one's image after expansion.

## Simultaneous assignments

We include one more test in the same search. Prescribe in advance
any computably enumerable list K of true finite Boolean conditions on
closed β-equations. Include β and the ground rules of an applicative
congruence. Each assignment of an H-fixed bⱼ to each column is possible
in a separate congruence extending K, with

    Vᵢⱼ = λx.bⱼ                 at all levels i.                       (2)

Search also for a finite propositional contradiction with (2) for
finitely many columns, using positive proofs of H-fixedness. At the
first hit return those constant operators at level n and use identity
in unmentioned columns. Require n above all levels in the assignment
premises used. Previous instructions imply (2) at those levels in β
since H bⱼ = bⱼ. This contradicts truth of the cited conditions.
Break ties deterministically. Compactness now gives the assertion.

One can also demand, in another congruence extending K, simultaneous
inverse action on all periodic inputs, H(Vᵢⱼ x) = x if Hʳ x = x,
r > 0. For a finite contradiction take m a common multiple of the
certified periods. Reply with λz.H^(m−1) z at level n. Working back,
the exponent e becomes 1+2e, still −1 modulo m. This realizes all
cited premises in β. These assignments alone never assert a β-return.

**Implementation of the search.** Use a numerical index e for the
proposed text generator of Vᵢⱼ. At stage n simulate boundedly all
relevant checks on those texts, including the computations of e,
with growing time and code bounds. Use the same first-hit rule at
every column. A continuing instruction selects the literal abstraction

    λz.H°[D D (succ i) j (D D (succ i) j z)],

where H°[u] is the literal pair ⟨F(π₁ u), J°(u)⟩ with the classifier
body inserted. D abstracts the self argument, i and j and runs the
numerical check, using its self argument in place of D inside the
branch. Use a selector evaluating the check before receiving z.
The syntax compiler writes D with e hardcoded, then prints D D i j
using i literal successor applications to zero and a fixed numeral
for j. It never runs the stage search to write these texts. Take e
by the numerical recursion theorem. Thus the chosen generator is
total. Bounded simulations are fair for every fixed certificate.
In particular weak head evaluation of Vᵢⱼ reaches exactly the
displayed abstraction before receiving an input. Branches may reduce
internally in other evaluations. Neither those reductions nor a
first-hit reply change any of the original texts. In constructing the
branch use fresh binders for every insertion. The hit programs are
computable from their codes by compiling to SK and evaluating the
finite tree, which yields β-equality even for divergent terms.

## Why no input can disappear

We use the [strict extraction for the literal classifier](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/671e65a32937c37d4178fb4e53ba92e0bc41e52e/notes/universal-dec20.md#91-the-literal-classifier-and-the-step-used-in-the-proof)
only on **closed** payloads. At a join of J°(u) and J°(v) the path
has vertices u,v and literal print ends. Apart from print links each
edge is a join strictly smaller than the given endpoint. All prints
are H-periodic. If u is nonperiodic it cannot even join a print.
Thus either the inputs coincide literally or there is a strictly
smaller join of u and v. We exclude literal coincidence separately.

For an application of an H or V letter to t, any application reduct
has last operand a reduct of t. Indeed the weak head binder has a pair
as body. By weak head factorization any binder reached by the operator
is a reduct of that binder. Its body remains an abstraction even under
internal reductions. Consuming t therefore exposes a binder for good.
For the binder case, write A(t) for t if the head letter is H and
for V(i+1,j)(V(i+1,j) t) if it is V(i,j). If a common reduct N of
two applications of that letter is an abstraction, weak head
factorization at the **whole applications** gives

    H°[A(t)] →* N ←* H°[A(u)].

These sources are the literal first exposed binders. The receiver
head stays a variable. Thus N = λp.p L R with J°(A(t)) →* R ←*
J°(A(u)). The closed fields remain closed under reduction. If the
two literal A inputs differ and the first is nonperiodic, extraction
gives A(t) →* Z ←* A(u) with |Z| < |R| < |N|, counting syntax nodes.
The argument needs the entire literal inputs only at the **start**
of the two paths. Inside the fields their reductions may copy or
erase data freely.

Suppose some mixed word U identifies x ≠ y. Minimize the number of
nodes of a common reduct of U x and U y over **all** such words and
inputs, with the letters written as applications. For an application
endpoint strip the last operands. The residual word either is mixed,
giving a smaller join, or is a pure H power, contradicting injectivity.
For a binder endpoint the right classifier inputs are the remaining
word applied to x,y after removing the leading H, or after replacing
the leading V by two next-level V's. This new word is mixed. Its
outputs are nonperiodic as proved before any V cancellation. The two
inputs cannot coincide literally since the term syntax still contains
x versus y as its last nested operand. Strict extraction gives a
smaller join. This proves injectivity even when the new word is longer.

## Exact periods and intersections

Fix a mixed U and m ≥ 1. Let R rotate a Church m-tuple one place to
the left. Use the closed half

    B = λr t.U°[r r (R t)],               Q(t) = B B t,

where U° opens just the leading letter to its pair body as above,
leaving the suffix as applications. Thus Q(t) = U(Q(R t)). In
particular every Q(t) is H-nonperiodic. For well-formed tuples t,u
with t ≠ u, rotations stay different by projection.

Minimize a join of W(Q(t)) and W(Q(u)) over **all** residual words W,
including the empty word, and all such tuple pairs. With a nonempty
word an application endpoint strips one letter. A binder endpoint
gives the same strict descent as above, even with no V left in W
since Q(t) is nonperiodic. With W empty the operator B B exposes
λt with pair body. An application endpoint therefore identifies t,u.
A binder endpoint exposes the classifier on the suffix of the opened
U applied to Q(R t), Q(R u), including the two new V's if applicable.
These inputs are nonperiodic, and syntactically distinct by their
literal operands. Strict extraction again decreases the endpoint.
No bound on copies of the tag is used.

Take tuples of m pairs ⟨numeral(i),x⟩ in order, 0 ≤ i < m. Rotation
has exact period m even for divergent x, and two different x's give
disjoint rotations. Hence Q on these tuples gives the asserted closed
injection. U moves backwards one place because Q(t) = U(Q(R t)).

Finally expand U,W to one level. For a common fixed x we have
(UW) x = x = (WU) x. Compare **UW against WU**, not U against W.
These strings have identical letter counts. If they differ, both
remainders after removing the common prefix must contain a v.
Otherwise equal counts force two identical pure h remainders.
A difference therefore gives a persistent split, contradicting
the displayed equality. Hence UW and WU are identical strings.
If |U| ≤ |W| write W = U D and cancel U to get U D = D U.
Repeating with the shorter pair gives powers of a common string.
For powers l,k of that string the common fixed set is
exactly its fixed set at exponent gcd(l,k), by the period of each
point. This also applies to comparing any positive powers of U,W.
In particular if powers commute then the original nonempty strings
commute, since repetition gives the same infinite string and its
prefix of length |U|+|W| reads both UW and WU. Thus periodic sets
of mixed words are either disjoint or identical.

## Consequence for finite exhaustion

Suppose S = Fix(H) is finite. Include its pairwise differences in K.
Choose inputs z₁,…,zₘ from images of mixed words whose **first V**
columns are all different. These can be arbitrary periodic points of
those words. In (2) the initial H's fix the assigned value, so the z's
can be assigned any tuple from Sᵐ. If a closed T takes two such fixed
tuples to different eventually fixed answers, T(z₁,…,zₘ) cannot
reach any fixed answer. Otherwise in each assignment apply H up to
the largest of the settlement times and use congruence. Its actual answer
would agree with both distinct answers, impossible. The same proof
works with F as output operator by protecting its fixed differences.

## Extracting an actual new answer

Fix any finite list D of distinct F-solutions including A and B.
Protect the differences within D in K. Take a,b the H-fixed lifts
of A,B. In any column j allow **any** input z from a mixed image
whose first V has column j. Allow a different closed T each time.
Require only these three positive certificates, with independent
iteration counts ≥ 0,

    Fᵘ(T a) = A,       Fᵛ(T b) = B,       Fʷ(T z) = Y and F Y = Y.

Then Y is outside D. In the assignment to a we have Y = A by
iterating up to max(u,w), and in the assignment to b we have Y = B.
No member of D can satisfy both. Results from distinct columns are
different, since we may assign one column to a and the other to b.
All certificates including image membership can be enumerated.
Infinitely many successful columns therefore give a computable
infinite sequence of genuine F-solutions. The two endpoint tests
are available even for T = π₁. The missing test is the third.

This rules out using richness of the mixed fixed sets, even together
with (1) and the inverse assignment, to justify settlement of any such
T. The missing global step is to force an actual return without that
transfer assumption. The script checks finite words, tuple rotations
and literal head openings with a simplified right field. A first
wrapper captured the recursive variable. The two-reducer check exposed
the error and the wrapper now has its own binder. No bounded check
establishes the unbounded joins or the fixed count.
