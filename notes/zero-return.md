# Testing the two return laws on zero arguments

14 December 2026 · [issue 114](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/114) · base `7ff180d2cb51da94d6b67aea2c4cd4f74d3ddd7d`

## Route before implementation

Seek [C016](../research/claims/C016.md) for n = 1 in the
[original calculus](../research/problem.md). Test whether the whole
question reduces to one family of passive inputs chosen before any
classifier or return map. Start with a term waiting for its own
acceptance. Force two distinct zero arguments if acceptance never
arrives. Check what happens if the wait terminates, if only one map
succeeds, and if there are several maps to choose from. Recover both
data equations and the count on every closed input by actual composition.

Try to use the [signed assignment test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/8e19367dbd097a75126565450ca31e2ef15b0484/notes/finite-return.md#9-a-criterion-for-assigning-answers-on-a-whole-system-of-recursive-inputs)
and the [two-label obstruction](raw-change.md). Check the quantifier
order on the classifier, the probe, the hits and the prescribed data.
In particular test any attempt to treat all nonterminating positions
as independent. Try to collapse the forced assignments to a single
input on which no map can answer, or build a single pair of maps
covering all the required tests. Use honest off-data controls,
including the [mixed inputs](../research/approaches/A077.md). Keep
ordinary arguments distinct from Lean implications and bounded
failures UNKNOWN. Excluding C016 alone does not decide Q001.

## 1. Result

**The general case of C016 at n = 1 remains open here.** There is
an equivalent test on just one sequence of proper two-cycles chosen
before any classifier. Given exactness and the first equation on
data, answers at **infinitely many** positions suffice. At each
such position one may pick either
orientation and any member of a fixed finite list of proposals. The
proposals can use different exact classifiers. For all sufficiently
late positions, both orientations are outside every data set on the
list. See §§3–4 for the ordinary proof and §5 for the limitation on
enumerating these positions.

Lean verifies the single-sequence equivalence in §4 with a
choice-based construction and a second version with a larger
test family. For each exact classifier it suffices to answer
**one way round every off-data cycle** in §2. The first equation on data is still required.
When a finite list covers those tests, a single member already works
on all slot inputs. The proof gives two new closed maps on all inputs.
The [two examples from A076](suffix-return.md) fail at the **same**
proper cycle even if we pick the first map after seeing the input and
only require two equations on data. This last test allows any closed
first map, beyond those in a given list.

All terms are finite, untyped and closed unless otherwise stated.
Use capture-free β-conversion up to renaming, denoted by =, without η.
Call a term a **zero** if it has no abstraction reduct. Such terms
are unsolvable. Use ordinary application, associating to the left. Put

    K = λx y.x,   K′ = λx y.y,   ⟨u,v⟩ = λs.s u v,   Ω = (λx.x x)(λx.x x),
    eⱼ = λx.x(x(…x)) with j+1 occurrences of x,   I = e₀,   δ = e₁,
    W = λu a b z.z (u u b a),    T(a,b) = W W a b,    L = λx z.z x.

Write p⁎ for (v,u) when p = (u,v). On pairs of closed β-classes E
makes all diagonals one block and joins (I,δ) to (δ,I). Every
remaining pair stays in its own block. For a closed C, write

    c(p) = C ⟨u,v⟩,     Z(p) = T(c(p),c(p⁎)),     D = { Z(p) | all p }.

D is a set of classes. Exactness means c(p) = c(q) iff p E q.
For a triple t = (C,U,V) put

    First(t)    iff    U Z(p) = c(p) for every p,
    Good(t,X)   iff    U X = c(q) and V X = c(q⁎) for some common q.

C016 asks for some exact C with First and Good at every closed X.
[Recovery](../formal/FrontierResearch/Slots.lean) gives T(a,b) = T(d,e)
iff a = d and b = e. Also L T(a,b) = T(b,a). In particular L
acts on D by reversal. E respects reversal. Both fixed data
A = Z(I,I) and B = Z(I,δ) are distinct by E and recovery.
Every other datum belongs to a proper two-cycle.

## 2. All zero arguments

Define

    X(w) = T(w K,w K′),      Pass(t,w) iff Good(t,X(w)) or Good(t,L X(w)).

For a zero w both slots are zeros. No reduct of w can take a further
argument by a root contraction. Thus a common reduct of w K and w K′
would identify the two distinct normal selectors. Hence X(w),L X(w)
are distinct and L swaps them. The test input itself has an
abstraction reduct.

**Theorem.** Take any finite list of triples, each with its own exact C
and satisfying First. Assume the following universal coverage condition.

    ∀ w, (w is a zero and ∀ t in the list, X(w) ∉ Dₜ) → ∃ t in the list, Pass(t,w).

Here Dₜ is the data range of the classifier in t. The passing member
may depend on w. Then **one** member t satisfies Good(t,T(a,b))
for **all** a,b. Conversely, such a member passes every test even
on the original orientation. Either condition gives the two full
return laws for a classifier in the list.

**Proof.** A positive test here is a computably enumerable predicate,
so a successful run has a finite certificate. The predicates
Good(t,X(w)), Good(t,L X(w)), and X(w) ∈ D are positive and invariant
under conversion of w. Search for the closed witnesses and β-proofs.
For the range test one may equivalently use a single term
P = λx.Z(x K,x K′) with the evident substitution for the two
arguments. The mixed input T(c(I,I),c(I,δ)) lies outside D. Otherwise
its first slot forces a diagonal and its second slot cannot have the
indicated value. Thus that range test misses the Church pair of
these two labels. If t fails at T(a,b), Good(t,X(w)) misses w = ⟨a,b⟩.
Independently Good(t,L X(w)) misses w = ⟨b,a⟩, since L T(b,a) = T(a,b).
These are two potentially different counterexamples. The next
argument produces a common one as in `failBoth`.

A finite family of such tests each missing a class misses a **common
zero**. Give each test a representative of its own missing class.
Use [totalization and program self-reference](../sources/README.md#simultaneous-labels-and-retraction)
to obtain w whose program looks for these successes on its own term
w. If some test succeeds, output its missing representative. In
parallel look for an abstraction reduct of w and on that success
output Ω. Take only the first success with a fixed tie rule. Either
outcome contradicts its certificate by conversion invariance or
confluence. So none occurs. This uses a finite choice of
representatives, with no algorithm needed to find them. Applying it
to all the tests above gives the claim by contradiction.

The [Lean proof of avoidance](../formal/FrontierResearch/ZeroReturn/Search.lean)
uses the internal syntax construction [Flexible.avoidPair](../formal/FrontierResearch/Flexible.lean)
instead of an external recursion theorem. `Avoid P` asks for a positive
relation on the syntax of x y, impossible for x = y, and accepting
some interpreted y whenever P x. This condition is closed under finite
unions. To handle an abstraction reduct of w the positive test is
w = J w with J = λx y.x y. If w reduces to λy.M, both sides reduce
to this abstraction by β alone. At Ω the test fails by confluence.
See [the probes](../formal/FrontierResearch/ZeroReturn/Probes.lean)
and [the covering and return theorems](../formal/FrontierResearch/ZeroReturn/Returns.lean).

**Recovering the laws.** For the successful member put

    R X = T(U X,V X),          U′ X = U (R X),       V′ X = V (R X).

Use λ-abstraction for these definitions. At Z(p) we have Good since
it is a slot input. First forces c(q) = c(p). Reversal gives
c(q⁎) = c(p⁎), hence V Z(p) = c(p⁎) and R Z(p) = Z(p). For every X,
R X is a slot input so U′,V′ give both labels of one pair in opposite
orders. They also have both required values on data. This uses no
claim about the old maps at arbitrary non-slot inputs.

Thus R² is a retraction and F X = L (R² X) exchanges the data.
F³ X = F X for every closed X. Each fixed class must belong to D
and there precisely A and B are fixed. This counts all closed inputs,
including unsolvables. The implication follows in Lean from `select`
at parameter 0, meaning `Realizes (0+1)`. The single-classifier
equivalence is `existsIff`. The library result
[Projection.unrestricted](../formal/FrontierResearch/Projection.lean)
supplies the count.

## 3. One sequence chosen before the maps

The rest of this section is an ordinary proof. Call a relation
on k-tuples **positive** when it is computably enumerable on closed
syntax and invariant under β in each coordinate. Here k ≥ 1 is finite.

**Theorem.** There is a sequence of zeros w₀,w₁,… with pairwise
disjoint proper cycles X(wᵢ),L X(wᵢ). For every positive relation P
on k-tuples of terms, one of the following holds.

* P holds everywhere.
* For some N, P(wᵢ₁,…,wᵢₖ) fails whenever the indices are pairwise
  distinct and all at least N.

One can take the wᵢ from a single computable list by retaining a
co-computably enumerable set of positions, with exactly one retained
entry of each rank i. That is, the discarded positions can be listed
by a program. No effective test for retention is assumed.

**Proof.** List all triples consisting of an arity k, a positive P and
a k-tuple y of closed terms. For P enumerate arbitrary programs and
close their enumerated tuples under coordinatewise conversion by
finite proof search. This lists every required relation, possibly
many times. Include every permutation of the argument places for
each of the first i triples at rank i, permuting the indicated tuple
accordingly. Write these reordered triples again as (k,P,y).

Construct a finite nonempty table of candidate terms for each rank.
All tables, including candidates which will never be used, are
computable in their entirety from the rank. At rank i form a finite
list of unary tests with proposed counterexamples. For each triple,
for j = 1,…,k and for every choice of candidates b₁,…,bⱼ₋₁ from
strictly increasing earlier ranks, include

    Q(x) = P(b₁,…,bⱼ₋₁,x,yⱼ₊₁,…,yₖ),       t = yⱼ.

There is no requirement that Q(t) be false. The list is finite
because each previous table is finite. Keep the occurrences indexed,
including any repetitions.

For each subset S of this list make one candidate. Let m be a fresh
natural number coding the rank and subset injectively. Write νₘ for
the normal Church numeral. The candidate is w = g νₘ where g is a
closed totalization of the following program on its own index.
As in §2 the program can form its own g and hence w as syntax. It
searches in parallel with deterministic tie breaking.

1. If Q(t) is certified for any occurrence outside S, output λz.I.
2. If Q(w) is certified for any occurrence outside S, output λz.t
   for that occurrence, with z fresh.
3. If g reaches an abstraction, output Ω.

This construction is effective with the earlier finite tables as
parameters. More explicitly, let h(e) be the closed syntax totalizing
the program e run on e. Compile the displayed program ignoring its
runtime input and using h(e) for g. The effective recursion theorem
with parameters supplies the index e. Building h(e) needs no result
of any search. The totalizer **g** represents the program's output.
The candidate w applies g to a numeral. If event 2 wins, we get

    g = λz.t,            w = g νₘ = (λz.t) νₘ →β t.

The last step uses freshness of z. Event 3 would give both an
abstraction reduct of g and g = Ω. Confluence rules this out since
Ω has only itself as a reduct and a reduct of an abstraction remains
an abstraction. Either other win makes g convertible to an abstraction,
hence able to reach one.

Enumerate a candidate into the list of positions only when **all**
tests Q(t) inside S have succeeded. Use dovetailing over ranks and
subsets, and issue each position once. The empty subset always
qualifies, so the stream is infinite. Discard an enumerated position
if g reaches an abstraction. This is a positive test. In the unique
subset consisting of precisely the true Q(t), event 1 is impossible.
Event 2 would imply w = t, hence Q(t), contrary to the choice of S.
So this candidate is retained and its g is a zero. Every other
enumerated subset omits a true Q(t). There event 1 or 2 eventually
wins, so it is discarded. The unique retained wᵢ is a zero and
misses every listed Q whose Q(t) is false. The retention test uses
g itself. At a discarded position g νₘ could still be a zero.

For distinct retained positions, equality of any two slots wᵢ K or
wᵢ K′ with a slot from the other position would first equate the
selectors, then the last numerals on g νₘ. Both cancellations follow
by confluence and absence of an abstraction reduct of g. The normal
numerals are distinct. Recovery proves the disjointness assertion.

Finally, if P(y) fails, take N large enough to include this triple.
Order the chosen distinct ranks increasingly, using the corresponding
permutation. Replace y₁ by the chosen w at the first rank, y₂ at
the next rank, and so on. At step j the appropriate test is present,
since all previous candidates are among the earlier tables. Its Q(t)
is false by the preceding step. Thus it still fails after replacement.
At the last step this is the desired failure. This proves the uniform
cutoff even when the indices are chosen after the sequence is known.
**Check against a test that names the construction.** For fixed n
let Qₙ enumerate the β-closure of all w candidates issued at ranks
above n, before discarding any. This is a positive unary test. Its
extension is **every** β-class. To see this directly, fix any t.
Some rank i above n includes Qₙ with proposed counterexample t.
If Qₙ(t) were false, the subset consisting of the true tests at
this rank would omit this occurrence. Its candidate is issued
because the tests inside that subset have finite certificates.
Thus Qₙ(w) holds by its very issuance. Event 1 is impossible there,
and event 3 cannot win. Event 2, for Qₙ or some other omitted test,
would convert w to that test's missing representative by the
calculation above. This contradiction proves Qₙ(t). In particular
there is no term outside the β-closure of the full tables either.
Ordering several candidates by distinct increasing ranks does not
give a counterexample, since each unfiltered tail already covers
all classes. The proof of §3 never evaluates Qₙ to build a table.
Only the running searches need positive evidence.

## 4. Infinitely many hits suffice

Fix the sequence of §3 once. For each finite list as in §2 the following
are equivalent.

1. For infinitely many i, some member passes at wᵢ.
2. One member satisfies Good at every slot input.
3. One member satisfies Good at both orientations at **every** wᵢ.

Indeed, failure at any T(a,b) gives a counterexample to each
orientation test, using the two Church pairs from §2. By §3 that
member misses both orientations at every sufficiently late i.
A maximum over a finite list proves 1 implies 2. The other implications
are immediate. Membership of X(wᵢ) in any of the data sets also fails
for all sufficiently late i by §2 and §3, as does membership of its
reverse by L-invariance. So any infinite subsequence gives the same
criterion. In particular, for one fixed exact C, the **existence** of
maps with First and infinitely many such hits is equivalent to
the existence of maps satisfying both laws on all closed inputs.
The fixed class count and the new maps are exactly those in §2.

Here is a different use of the same sequence. Fix p,q and C. Say
an input Y passes the local test if **some** closed H gets the first
labels at Z(p),Z(q) right and H Y is any label at all. This predicate
is positive. Therefore local success in either orientation infinitely
often is equivalent to local success at every T(a,b). The choices of
H may vary. The [Lean local theorem](../formal/FrontierResearch/ZeroReturn/Interpolation.lean)
checks the all-zero version, allowing the deletion of any further
set with the `Avoid` property. There is no inference from a different
H per input to a single H.

## 5. Why an effective list of known zeros is weaker

No program can enumerate an infinite subset of the retained positions
of §3. Otherwise the β-closure of the corresponding w's would be
a positive predicate missing I and true at infinitely many ranks,
contrary to §3. Even listing representatives up to conversion for
any infinite subset of the sequence is impossible by the same proof.

More concretely, prescribe **any** computably enumerable list of
zeros before choosing C. One can satisfy the exact kernel, both
equations on data and Good at both orientations for every listed
zero, yet have no return on all inputs for that C. Here is an ordinary
construction using the [extra links of A071](literal-return.md#6-more-links-even-for-infinitely-many-inputs).
The proof depends on the ordinary comparison argument for extra
endpoints in that section. The enumeration is independent of C.
We repeat each link in both directions. For the exact kernel, equal
extra arguments of the same kind must receive E-related assignments.
Below we use constant assignments within each kind, extra arguments
outside all data and assignments outside both probe classes.

Start from its literal J, with c(p) = J(D₀(p)), U Y = J(A₁(Y)),
V Y = J(A₂(Y)). The tags are respectively Church pairs with
payloads ⟨u,v⟩, Y, Y and final components e₀,e₁,e₂. Keep all four
original link families. For each listed zero w take both X(w) and
L X(w) as Y. Link A₁(Y) to D₀(r) and A₂(Y) to D₀(r⁎) with
r = (I,e₄). Use bounded stages of the supplied enumeration inside
the numeral dispatcher, repeating each link in both orders. On a
blank use X(Ω) as an extra input. As in A071 decode only inside the
tag, retaining the distinct final numerals at unfinished stops.

The slots of every extra Y are zeros up to conversion, whereas each
literal J reaches a binder. By recovery there is no overlap with any
datum. Each kind of extra tag has just one assigned weight in the
[A071 comparison](literal-return.md#3-the-kernel-and-the-test-for-all-return-maps)
for each E-class indicator. The ordinary equality comparison at
two extra tags therefore preserves the weight. A comparison with
an old tag of that kind would give the excluded overlap. This gives
the exact kernel. The data links give both data equations and the
new links give the announced answers. Neither r nor r⁎ belongs
to the probe classes (I,e₂),(I,e₃). Thus the two exclusions in A071
§6 hold and its adaptive test rules out **every** replacement of the
return maps. This application uses the actual literal tag expressions
and the classes of their decoded arguments.

For the displayed candidate F = L ∘ T(U,V) there are two fixed data.
There are countably infinitely many fixed classes overall. Indeed the
[fixed inputs of A071 §5](literal-return.md#5-every-closed-input-and-the-fixed-classes)
satisfy Yᵢ = T(J(A₂(Yᵢ)),J(A₁(Yᵢ))). Both slots reach a binder.
The new comparison case in that proof would require Yᵢ to be an
extra argument, impossible by the zero slots. The same minimum
common reduct argument gives pairwise distinction and exclusion
from D. Countable syntax gives the upper bound. Thus no effectively
listed family consisting only of certified zero arguments can
replace §3, even with both orientations required and no omissions.

## 6. Two late positions and the raw coordinates

The sequence also gives an obstruction to extracting the pair behind
the answer. The proofs here are ordinary. Fix any exact C for which
**some** map has First. Let ≡ be the least congruence over β equating
all T terms. [A074 §3](raw-change.md#3-a-congruence-that-forgets-the-slots)
proves that the eⱼ remain distinct modulo ≡. They also stay distinct
under any smaller congruence containing β. All labels become equivalent
under ≡ by applying the map with First to equivalent data.

**Claim.** For all sufficiently late distinct i,j the following holds.
Write s = wᵢ and t = wⱼ. Take any two maps M,N getting the first
labels right on at least (e₂,e₄) and (e₃,e₄), respectively. Suppose

    M X(s) = c(u,v),      N X(t) = c(u′,v′).

In the least congruence extending ≡ by s = t and v = v′ we still
have u different from u′. In particular no closed H has even

    H s v ≡ u,            H t v′ ≡ u′.

Allowing H the unencoded input s or t as well as the second raw
coordinate matters. It can build the entire test input and apply
any fixed maps to it. All three maps, including the proposed H, may
be chosen **after** the positions. The claim with first and second
coordinates exchanged uses (e₄,e₂) and (e₄,e₃).

**Proof.** Failure is positive in s,t. Enumerate the maps, witnesses,
conversion certificates and a finite proof of u = u′ in the generated
congruence. The generator equations change only up to conversion
when s,t are replaced by convertible terms. To refute universality
use s = ⟨c(p),c(p⁎)⟩ and t = ⟨c(q),c(q⁎)⟩ at the two prescribed
pairs p,q. Then X(s) = Z(p), X(t) = Z(q). Exactness forces the
coordinates individually, since these E-classes are singletons.
The extra equations already hold modulo ≡. The first follows from
the equivalence of all labels, the second from v = e₄ = v′. Yet
u = e₂ and u′ = e₃. Apply §3 at arity two. The other coordinate
uses the same proof. For either reversed input swap the components
of the corresponding Church pair in the counterexample.

Under both laws this applies with M = N = U. Search on syntax
can still find raw pairs at each given input by enumerating
β-proofs. The obstruction concerns a single closed term computing
a raw coordinate on two such inputs. It goes in the other direction
from the [failure to recover the waiting inputs from the returned
labels](raw-change.md#7-a-consequence-in-β-about-two-inputs).

## 7. Following every returned argument, at unbounded depth

One can iterate the obstruction without choosing a new cutoff for
each depth. This is an ordinary result. For fixed exact C start at
a term x. A step from x to two children a,b means

    M X(x) = c(a,b)

for some M with First for C. The map may vary between steps.
A finite path records its choices of child 0 or 1, starting
at the empty word. A finite diagram is a finite prefix-closed
binary tree in which each expanded vertex has both children, a term
at each vertex, and one such step at each expanded vertex. Use
finite diagrams also for observations about infinite trees.

**Theorem.** For every sufficiently late root wᵢ, in every such diagram

* every vertex is a zero,
* distinct addresses give different terms even modulo ≡ of §6.

In addition, for each fixed positive k-ary test P which misses some
tuple, there is a cutoff after which **no** diagram has a tuple
passing P at k pairwise incomparable addresses. Neither cutoff
depends on depth. Addresses are incomparable if neither is a prefix
of the other.

If the laws hold, use M = U throughout. Search for witnesses to
build the tree as far as desired from the syntax of an individual
late root. Every vertex has children by Good. All sibling pairs
belong to singleton E-classes since they are distinct zeros.
Thus the whole infinite tree is unique up to pointwise conversion
for this U. At every vertex V returns the label of the reversed
children. In particular the response at **every depth** belongs
to a proper two-cycle.

### Assigning the terms on a finite diagram

First, any positive P missing a tuple also misses a tuple of k
distinct zeros. Choose a term g as in §2 which, on a certificate
of P(g ν₁,…,g νₖ), returns a function on these k numerals with
the missing entries as its respective values. This is a finite
case distinction on Church numerals. Add the abstraction test
on g with return Ω. Neither can win. The k applications are
distinct zeros by the last-argument check of §3. For the fixed
test P keep one such tuple as constants.

A useful parent with children a,b and numerical marker m is

    Bₘ(a,b) = λs.s (λz.c(a,b)) (λz.c(b,a)) eₘ.

With z fresh the two selectors give exactly the two labels, so
X(Bₘ(a,b)) = Z(a,b). Applying Bₘ to λu v.I gives eₘ. Thus
parents with different markers stay distinct modulo ≡. No parent
equals I or δ, since on that same argument I and δ give terms
with three and two initial binders respectively, in normal form.
A parent also differs from any zero.

For an observation about k incomparable addresses truncate the
tree below those addresses. Leave all other vertices needed to
connect them, including siblings. Put the chosen k zeros at the
observed vertices. At every other leaf put Bₘ(I,I). At each
internal vertex put Bₘ of its prescribed children, working upwards
and using fresh distinct m throughout. Every internal sibling pair
belongs to a singleton E-class. For a test of equality modulo ≡
at **any** two different addresses, use Bₘ everywhere, even at
the observed vertices, with the same rule for leaves. The two
observed terms then stay different by the marker calculation.

### Why a single cutoff works

The condition First on an arbitrary map is not a positive test.
Replace it, in a search for a bad finite diagram, by just one
certificate per internal vertex. For its prescribed children a,b
from the construction above, require M Z(a,b) = c(a,b) of that
vertex's map. Search for the actual diagram, its step certificates,
those particular data certificates and the unwanted observation.
The unwanted observation can be P at the chosen addresses, or
a proof of ≡ at two different addresses. For the first bullet
of the theorem take P to be existence of an abstraction reduct,
with k = 1. For each kind of observation this defines a positive
unary predicate of the actual root. All addresses and all finite
depths are admitted in the same search. The diagram can use
any convertible representative at the root.

This predicate misses a class. Use §2's totalization on a term x
that searches for the above certificates at its own syntax.
On the first success, return the prescribed root of the finite
tree for that successful search. No abstraction test on x is
needed here. If this happened the actual and prescribed roots
would agree. Wherever the two agree, the step certificate and
the data certificate equate the labels of the actual and prescribed
child pairs. Exactness and the singleton property force agreement
of both coordinates. Induction down the finite tree gives the
prescribed values at the tested addresses, contradicting the
observation. Hence the predicate fails at x. Apply the unary
part of §3. Every map with First supplies all particular data
certificates required of it. This proves the theorem.

### Two checks on the inference

**Algorithms on syntax.** For any fixed exact C, the
[preimage calculation of A017](../research/approaches/A017.md#the-code-calculation)
gives an effective pair q(Y) on closed syntax, invariant up to E,
with q(Z(p)) E p. To recall the construction, enumerate all inputs
and for each totalize a search for a hit of a datum or an earlier
equivalent input. On a hit use the raw pair, on an earlier input
use its already available term for the pair. Outside the data all
pointers end at the same least name. On the data induction gives
the right E-class. Constructing the term for a pair never requires
deciding whether the search terminates.

Now take steps by q(X(x)) E (a,b). This step is positive and stable
under conversion. The proof of §7 works unchanged, dropping the
search for M and its data certificate and using the stated preimage
property. Thus even these infinite trees of zero terms are possible
for answers calculated on syntax. Producing the labels by two
closed maps acting on Y remains a separate requirement.

**Actual closed maps on a prescribed tree.** In §5 take
wₙ′ = Ω νₙ for n ≥ 0. At X(wₙ′) prescribe the pair
(w′₂ₙ₊₁,w′₂ₙ₊₂), and at L X(wₙ′) prescribe its reverse. These are
effective lists of inputs and answers. Each wₙ′ is zero, with a
different final numeral. Recovery and two last-argument checks
give disjoint cycles. No extra argument is a datum. Equal extra
arguments therefore have the same assigned pair, and the equality
comparison of §5 still proves exactness. No assigned pair in
either order is E-related to (I,e₂) or (I,e₃). The same A071
exclusion and the same count of infinitely many fixed classes
outside the data apply. Yet now the full binary tree above w₀′
does get both answers at every vertex. The mere existence of one
such tree cannot replace success on the sequence of §3.

## 8. What remains and how to check it

The [A080 signed assignment criterion](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/8e19367dbd097a75126565450ca31e2ef15b0484/notes/finite-return.md#9-a-criterion-for-assigning-answers-on-a-whole-system-of-recursive-inputs)
does not give a contradiction from these edges alone. A child
is a raw coordinate of a response. That step specifies no equality
or reversal between the **two response pairs** at the parent and
the child. In §7 the answers on syntax even meet the data
constraints with all the indicated separations. Conversely the
unfiltered candidate rows of §3 include every class up to
conversion. Treating them all as independent inactive inputs
would already assign answers to actual data. Waiting for proof
that a row stays inactive is unavailable by §5.

The precise remaining problem is whether any exact C and fixed
U,V with First can pass at unboundedly many retained positions.
In particular, can one prove that the use of a single closed U
forces some positive relation on the raw terms at incomparable
addresses that fails for a concrete tuple? Section 7 would then
rule out a full return. The syntax-only control shows why this
would have to use more than computable choice of preimages. Even
a general negative result for this retraction would leave
[Q001](../research/questions/Q001.md) open.

### Checked evidence

The [seven modules](../formal/FrontierResearch/ZeroReturn/) at
[a7e63ef](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/a7e63ef5d627581e7fa3866f9a542227068afe91)
passed a clean single-worker build, individual kernel replay,
statement readback and axiom checks with Lean 4.33.1. Of 69 theorems,
11 use no axioms, two use only `propext`, 34 use `propext` and
`Quot.sound`, and 22 also use `Classical.choice`. No new axiom
or unchecked proof was used.

* [Sequence.sequence](../formal/FrontierResearch/ZeroReturn/Sequence.lean)
  gives a single sequence of zeros with disjoint probe cycles.
  It eventually misses each `Histories.Search` predicate missing
  a whole β-class. `compiled` places every such search in a numbered
  family using `Data.buildSound` and the interpretation of finite
  trees. At rank n avoid the eligible tests through n, applied to
  the new zero with eₙ appended. If a test misses y, its version
  with eₙ appended misses λz.y. The appended eₙ distinguishes
  ranks. `eventual`, `offData`, `oftenIff` and `criterion` prove
  the single-sequence test for the global laws in §4. This Lean
  argument uses classical choice on ranks, with no program
  enumeration of retained terms.
* [Controls.joint](../formal/FrontierResearch/ZeroReturn/Controls.lean)
  checks a common zero witness against the two A076 constructions.
  Require the first output at (I,e₂) and (I,e₃). The first list's
  mixed input and the second list's T(I,I) give separate failures.
  Use the local search from §4 in both directions for each list
  and exclude both data sets. This proves the common failure
  even with different maps at each trial. `wideWorks` checks the
  second list's success at genuine first labels, `extraClasses`
  checks the first list's restricted two and unrestricted
  infinitude. The schedule, coverage and other list hypotheses
  remain explicit. `constantTest` and `rangeOnly` check the two
  ways of omitting a requirement.
* [Coordinates.adverse](../formal/FrontierResearch/ZeroReturn/Coordinates.lean)
  checks the forward counterexample to universality in §6, with
  `noMap` giving the implication to extraction failure. The effective
  filtering and full finite-arity argument in §3, uses of those
  stronger statements in §§4–6, the enlarged link lists and §7
  are ordinary proofs. There is no claim to have derived an
  exact classifier with both laws in Lean.

From the root of a clean checkout use

```sh
cd formal
set -e
export LEAN_NUM_THREADS=1
lake env lean --version
lake build +FrontierResearch.ZeroReturn.Controls +FrontierResearch.ZeroReturn.Coordinates
for unit in Search Probes Returns Interpolation Controls Sequence Coordinates
do
  mod="FrontierResearch.ZeroReturn.$unit"
  lake env leanchecker "$mod"
  { printf 'import %s\n' "$mod"
    awk -v m="$mod" '/^theorem / {print "#check " m "." $2; print "#print axioms " m "." $2}' "FrontierResearch/ZeroReturn/$unit.lean"
  } | lake env lean --stdin
  printf 'Verified %s\n' "$unit"
done
```

The [issue handoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/114)
records the final revision and repository checks. The released branch left these declarations outside the shared audit.
The [integrated review](../reviews/A083.md) covers the combined inventory. No inference uses a bounded
failure. All such failures remain UNKNOWN.
