# Which partial tables of projections can one retract realize?

24 December 2026. Issue #150, draft base e6ceb55. All terms are
finite and untyped. Equality is pure beta. The promises below
concern **closed** arguments, including arbitrary divergent terms.

## Question and test

Can one closed retract support both of these operations?

* A majority operation returns x on (x,x,y), (x,y,x) and (y,x,x).
* A conditional returns x on (a,x,y), y on (b,x,y) and x on
  (t,x,x), with a and b distinct members of the retract.

More generally, can it select different coordinates for any given
disjoint computably enumerable promises, including tests at its
own labels? The point for the finite count is to have actual
outputs that can be used again by the **same** operations. This is
stronger than just separating a finite list by giving the members
different new labels. It still needs a proof about all unpromised
inputs to bound a fixed count.

Start from the word construction of [Common retraction §3](common-retraction.md#3-words-and-a-boundary).
Use a separate instruction for each projection with all wildcards
filled. Try to make two different answers agree by choosing
different fillings, including a filling that is a program for the
retraction itself. Then check early stops, before the next field
has been prepared, and circularity at literal occurrences of the
retraction. Test the induction combining these comparisons in
temporary Lean. Finally test coverage on the unary function given
by the conditional with the two intended answers.

## 1. Statement

There is such a retract. It even admits both operations together
with an infinite list of pairwise distinct labelled points. One
can take every value of the retraction to have **no abstraction
reduct**. We give an exact extension test and then count solutions
of finite systems in the constructed operations.

Use operation numbers j. Each number has a fixed positive arity
and one extra parameter e (an arbitrary closed term). Keep the
arity computable on the numbers in use, or include it in j.
Use disjoint tags for different operations. A rule for j has
a specified e and a row of the appropriate length. Its entries
are as follows.

* X, the value to be returned, at least once.
* A natural number i prescribing a label aᵢ.
* A blank, accepting an independent arbitrary value.

The table of all such rules, including syntax for the closed e's,
is computably enumerable. Parameter matches are by beta. A whole
tuple of external parameters can be packed in e.

**Consistency.** Take any two rules with the same tag and equal
parameters. Give each X a number, possibly different between the
two rules. Include the literal numbers in their respective places.
If the two resulting rows agree wherever both have an entry, the
two numbers given to X must be equal. We do not need a decision
procedure for this test on a c.e. table. It says precisely that
no one tuple of numbers gets two different answers.

**Theorem.** Consistency is necessary and sufficient for all the
rules to hold simultaneously on an infinite closed retract M with
distinct labels aᵢ. The retraction P and the operations are closed
programs. The operations take values in M. The labels are given
by a single program on numerals and extend to a beta-injection of
**all closed classes**. Each operation works with all its internal
arguments in M, including the blanks. Precomposing on these
arguments with P gives operations on all closed inputs. There is
no restriction to a family of fixed-point choices or normal terms.

Necessity follows just by using the labels. For sufficiency, notice
that the test then works on *any* set of values with distinct names
for the numbers. A hypothetical failure uses only finitely many
labels and two answers. Preserve the indicated numbers and give
the remaining distinct values different fresh numbers.

### Examples on a single M

In displays use a = a₀ and b = a₁. Suppress a fixed external
parameter I. Use separate tags.

    majority       (X,X,_), (X,_,X), (_,X,X)
    condition      (0,X,_), (1,_,X), (_,X,X)
    median         (X,X,_), (X,_,X), (_,X,X),
                   (0,X,1), (X,0,1), (1,X,0), (X,1,0),
                   (0,1,X), (1,0,X).

For majority the supports meet. In the conditional the only
disjoint supports have incompatible pins. For the last table,
a repeated value wins. Among rules placing 0 and 1, any actual
tuple gives the value remaining after removing one 0 and one 1.
Thus this table passes too. In particular with m the last operation,

    x ∧ y = m(x,y,a),           x ∨ y = m(x,y,b)

are idempotent and have both unit laws and both absorption-by-a-
constant laws. For ∧ the unit is b and the absorber is a. For ∨
they are interchanged. No commutativity, lattice identities or
associativity are asserted.

One can use a separate conditional for **every** ordered pair
of different labels. Also one can branch on arbitrary disjoint
c.e. promises. For example let Aₙ be a uniformly c.e. sequence
of disjoint beta-saturated sets of closed terms. At tag k give
the binary rule (X,_) when e is enumerated in Aₖ, (_,X) when
enumerated in some other Aⱼ. Call the resulting operation Dₖ.
By ordinary recursion use

    V(k,e,H) = Dₖ(e, P(H k), V(k+1,e,H)).

Here k in term position is the Church numeral. Use the same
uniform construction with e replaced by an internal label in
a third slot and the two rules conditioned on its number being
k or different from k. Then

    V(0,e,H) = P(H j)               when e belongs to Aⱼ,
    V'(0,aⱼ,H) = P(H j)             for every j.

Only j+1 reductions by the table laws are needed. H is **any**
closed program. All calls to V have values in M by their defining
equation. The operator tag and parameters below are computable
uniformly, so the use of unbounded k poses no problem. For an
unclassified e there is no specified answer. One P suffices for
any prescribed uniform collection of these tables.

### Allowing repeated blanks

For just two labels a,b the same test is exact even if a rule
requires some blanks to have equal values. Ignore **all** such
requirements when testing consistency. More generally this works
for any number of labels when requiring the retract also to admit
a conditional for each ordered pair. Sufficiency follows by filling
even independent blanks. Here is why the extra necessity holds.

For any distinct labels u,v take a symmetric reflexive relation T
on the closed classes compatible with application and a term p with

    u T p T v,                  not u T v.

We use [Symmetric paths §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/symmetric-pins.md#1-one-program-that-exchanges-its-inputs).
Compatibility and reflexivity let us use every closed program on
T-related arguments, including P. In the two-label case P p is
adjacent to both. In the general case use the conditional for u,v
to form a finite binary decision tree with all labels appearing
in the two rules under test, and u,v, among its leaves. There is
one common neighbour in M of **all** those leaves. Put P p at
every switch, then compare with a choice of u,v switches leading
to each given leaf.

A failure of consistency after dropping the repeated-blank tests
can be witnessed with different **labelled** answers u,v. Indeed
the visible positions can only force an answer to be one specified
label, force the two answers equal or be inconsistent. An unforced
answer can use either of two labels different as necessary.
Fill every blank on both sides with the common neighbour just
constructed. Now each repeated-blank test holds. At every coordinate
we have equal values or T-neighbours. The two outputs u,v would
be T-related. This contradiction proves necessity. For instance
the two patterns (X,Y,Y), (Y,Y,X) cannot be realized on any
nontrivial retract. The majority patterns can.

## 2. Making the retraction

Write Z for Ω = (λx.x x)(λx.x x). At a free **last** argument use
composition of unary programs in the next equations. Use the
[literal recursive implementation](composition-links.md#2-a-programmable-equation-for-unary-compositions)
with empty right insertions,

    Cᵢ = Lᵢ Rᵢ,        Lᵢ = Cᵢ₊₁ Qᵢ Lᵢ,        Rᵢ = Rᵢ Cᵢ₊₁,
    C = C₀,            D = C C,                Q₀ = C.

It gives C C = C Qᵢ C, C³ = C², D Qᵢ D = D. Set P = Z D Z.
Select Q₁ = Z Z and the further instructions Z H Z. Thus

    P P = P,          P H P = P,                                       (1)

even at a free last argument. From here on use ordinary application.
In literal expressions write

    s(u) = Z (λr.u),        A(u) = Z (C (C (Z s(u)))),      aᵢ = A(i)

with r fresh. A(u) is P s(u). We have to prove that A is injective.

An operation at tag j and external parameter e returns

    P T(j,e,w₁,…,wₖ).

T is a literal tuple λh.h j e l with numeral j and a list l of the
k arguments. Use cells λc.c v t with tail t, ending with I. Tags,
parameters and fields in an exposed tuple can be read separately
at **any** common reduct by opening the binders. Bound names
are fresh throughout.

Enumerate each rule with **every filling of its blanks by closed
terms**. There is no need to test membership in M. At the associated
instruction H, the term H z gives T with these fields, z in
the X slots and the indicated A(i) in the numbered slots. Hence
if the actual answer is z = P x, equation (1) gives z back. This
proves every rule, subject only to distinctness of the names.
The enumeration may dovetail by finite trials with identity as
default. All repeated blanks in this construction are independent.

### Literal programming convention

We give details about the syntax used in proving distinctness.
In the recursion of Links use d d o c for C, where d is the formal
recursion variable, o Church zero and c the first of the three
projections. After supplying d with the recursive generator W
this is **exactly** W W o c. Use that expression twice in each
A(i) above, even inside the instruction templates. There is no
appeal to an interpreter reproducing a literal copy of its own
beta reduct. Interpreted closed syntax is needed only for e and
the blank fillings, with no restrictions on how it reduces.

Select each instruction before consuming the last operand v.
For the identity case issue λv.Z (Z v). For a real rule issue

    λv.Z (λh.h j e (Build data v)),

where data contains d, the trial index and the current position.
The j and e programs, left unevaluated, give the specified values
up to beta. In this spelling the observation *inside* the final
Z is already a literal tuple. Build emits a cell

    λc.c (Field data v) (Build next v)

or the terminator, again deciding before consuming v. Field selects
one of

    λv.Z v,            λv.Z (C (C (Z s(i)))),        λv.blank.

Here i can be a program convertible to its numeral. In the middle
alternative C expands as above. The raw d is threaded directly
as an argument and never recovered by projection from computed
data. The same applies to the operand v. Thus at a numbered output
the word on s(i) is literal, even if its numeral computation has
not started.

For each dispatch compute the finite selector on its data by
ordinary numeral representation. Apply it first to fresh *variables*.
Since the result is convertible to the chosen bare variable, weak
head factorization of its reduction to that variable reaches the
variable itself with no pending arguments. Before that moment
no variable branch was used on the head path. Replay this prefix
substituting the literal alternatives, with the final v outside.
It leaves the chosen alternative untouched. The recursive call of
Build is made by self-application, with its very last argument v.
Thus before a cell or a specified field is exposed, every earlier
stop has form m v where m can reach a binder. This also covers
unbounded list lengths without generating new program syntax.

## 3. Reading a common reduct

For base terms s take words beginning with Z s and prefixed by any
finite sequence of Cᵢ,Lᵢ,Rᵢ,Qᵢ, using the literal applied letters.
As in [Common retraction §3](common-retraction.md#3-words-and-a-boundary),
at **every** weak head stop of a word on s there is one of

1. m w with m having an abstraction reduct and w a word on s,
2. Z s,
3. Z B where B is Z w or an instruction tuple on w, with w a
   word on s.

Indeed while a letter prepares to consume the last input, its
operator can reach the corresponding binder. Consuming it gives
the stated word expansion, or Z with the indicated argument.
The first form covers the prefixes before completing a letter.
At Z the only head step stutters. In particular no word has an
abstraction reduct. This reasoning does not constrain reduction
inside the programs at all.

Give each base a value, called its colour below, in a set containing
distinct colours for the numbered labels. The base s(i), even with
an unevaluated expression giving i, must have colour i. We use
induction on the number of nodes at a **particular** common reduct
of two words. The target conclusion is that their base colours
agree. Factor both paths to this very reduct by
[weak head factorization](../../formal/FrontierResearch/WeakHead.lean).
After the stops, operators and last operands reduce separately.

A first stop can meet only a first stop since Z cannot get a binder.
Use induction on the common last operand. In comparing two third
stops, Z w can meet only the same shape by the binder of a tuple,
and induction applies inside the Z. For two tuples we have the
same tag and equal external parameters. Read their lists together.

* Two exposed cells give comparisons of the two fields and of
  the two tails. A cell still pending cannot meet an exposed
  cell. Two pending computations give a smaller join of w and w'
  by the last operand. This already proves equality of the colours.
* At any position specified on both sides, a pending Field can
  only meet another pending Field, for the operator can reach a
  binder and a delivered specified value starts with Z. Again
  two pending computations give the conclusion. If both have
  delivered, comparison gives a strictly smaller join of the words
  **inside** the Z's. By induction the two colours there agree.
  They are precisely the answer colours at X and the named colours
  at numbered positions. No comparison at a blank is needed.

Consequently, unless we have already concluded, the two rows with
their respective colours agree wherever both have an entry. Use
consistency to conclude. This part of the proof permits a change
of base to a label and back. Just knowing beta equality of two
filled tuples, without locating the proper subjoins, would not
justify this step.

### Bases for labels and for operations

Take all s(u) with colour the beta-class of u, using numerals for
the distinguished colours. Such a base cannot meet B of case 3.
It does not reach a binder, and Z (λr.u) cannot meet Z w since
w cannot reach one either. Two case 2 stops give equal colours
by reading u. This proves the induction and hence injectivity of A.

Call a tuple **unmatched** when no rule at its tag and parameter
applies to its actual fields. Here we use internal arguments in M
and the actual labels just proved distinct. Extend the base set
by **all** unmatched operation tuples, with their beta-classes in
a disjoint summand of the colours. A tuple cannot meet an s(u).
Nor can an unmatched tuple meet an instruction tuple. It would
have all required labels, and its X fields would be equal to
one another by comparison with the same Z w. Since at least
one X is present and the actual fields are in M, this is a match
even if w was an arbitrary word. A beta comparison between
dynamic list cells and ordinary cells here uses just the defining
equations of Build and Field. This finishes the cases with stop 2.
Read inside the outer Z of P at a common reduct to apply the
word result. We have proved the following exact alternatives.

* A matching tuple returns the prescribed argument.
* An unmatched tuple returns a value different from **all** A(u).
  Two unmatched tuples return the same value exactly for the
  same tag, equal parameters and equal corresponding arguments.

These statements are about all closed classes in M, not only
iterations on the labels.

## 4. Equations and arbitrary solution terms

What happens to feedback, for example to the operator
x ↦ condition(P x,a,b)? It has a and b as fixed points. In this
implementation it also has a closed injection of every closed
class among its other fixed points.

More generally take any finite system with one defining expression
per unknown. Expressions use variables in M, the named constants
and the operations with **fixed** parameters. Count assignments
in M. Equivalently, for a system on all closed inputs, project
variables on the right by P and require the actual values on the
left. There is either one solution or a closed beta-injection
into the solutions. The statement includes rules with infinitely
many possible pins. It is a mathematical dichotomy, without a
decision claim for arbitrary c.e. tables.

### Simplifying the finite graph

Use a vertex for each variable and each application in the
expressions, pointing to its arguments. Include the named constants
in use. Variable assignments are initially aliases to right sides.
Keep at most one defining item per vertex, a constant or an
application. Do the following until stable.

* Eliminate aliases, including cycles of aliases. Such a cycle
  leaves one unrestricted vertex.
* Merge identical constants or identical applications (same tag,
  equal parameter and the very same list of argument vertices).
* If an application matches a rule *by the vertex names*, replace
  its definition by an alias to the answer vertex. Require literally
  the same vertex at each X and the indicated constant vertices
  at every prescribed pin. A resulting self alias is dropped,
  leaving no definition there.

These steps preserve assignments bijectively. They retain the
other constraints, and no merge has to reconcile two different
definitions. Each step removes a definition, alias or vertex.
A c.e. list may make detecting the final stage ineffective. The
argument uses a terminal graph, not a purported negative search.

If every vertex is defined and there is no cycle, evaluation gives
exactly one assignment. If there is a free vertex, assign it
A(u) and solve the remaining finite system by simultaneous ordinary
recursion with parameter u. Give any further free vertices fixed
values in M. The recursion returns elements of M since applications
take values there. We can recover the free vertex from the original
unknowns, by evaluating its old expression if necessary. Thus this
gives the claimed injection. It remains to justify the cyclic case
without any assumption that two unrollings are unequal.

### Separating a finite graph with cycles

Use the following slightly stronger construction for any graph
of distinct named vertices and application vertices with

* no syntactic rule match at an application,
* no duplicate application description.

A syntactic rule match uses the same vertex test as above and
equality of the external parameters. Each application vertex i
has a base rᵢ(u). It opens to its **literal** tuple, with fields

    A(n)                               for a named child n,
    Z (C (C (Z rⱼ(u'))))              for an application child j,

where u' = u up to beta. Write Yᵢ(u) for Z (C (C (Z rᵢ(u)))).
Thus Y solves the simultaneous equations.

Here is syntax with the needed behaviour before opening. Number
the application vertices 1 through h. Let cᵢ(u) = λk.k i u and use

    rᵢ(u) = Bᵢ B₁ … Bₕ cᵢ(u).

The closed Bᵢ = λd₁ … dₕ p.bodyᵢ has for body the exposed tuple
just described. At each recursive base use
dⱼ d₁ … dₕ cⱼ(p K') where K' = λx y.y. The last contraction
delivers the tuple directly, and cᵢ(u) K' = u. Earlier head stops
have a last argument cᵢ(u) and an operator admitting a binder.
No code analysis of u is involved.

Mark each vertex from which a directed cycle can be reached.
Use the word induction of §3 again. Keep the bases s(v) with
their old colours. Include rᵢ(u) with a fresh colour recording i,
and also the beta-class of u **if i is marked**. In the proof we
can regard the base relation as indexed by these descriptions.
No assumption that different colours have different beta-classes
is made. The argument for two third stops is unchanged.

At two second stops compare the bases. A new base cannot meet
an old base by the binder. For two new bases factor again. Before
exposure on both sides, the last argument gives i and u. Only
two exposed tuples can meet after exposure. Compare their tags
and parameters, then their corresponding fields. Each comparison
gives a smaller join of words inside Z, so the child colours agree.
This gives the same vertex i by the no-duplicate condition. If
marked, it has at least one marked child, recovering equality of
the parameters u too. All proper comparisons use nodes of the
given common endpoint, also under fresh binders.

Finally compare a second and a third stop. For a new base the
only possibility is exposure against an instruction tuple. A cell
still in preparation cannot meet a literal cell. At any prescribed
position, a pending Field cannot meet an actual field starting
with Z. On delivery use induction at the smaller word join.
The required child colours agree with one another at the X
positions and are the indicated labels at the pins. Distinct
vertices have distinct colours, so this is a syntactic match,
excluded by hypothesis. This finishes the induction.

Hence different vertices give different values and each marked
one carries a closed beta-injection. This proves the remaining
case. For the conditional example the sole equation at the
vertex is the unmatched tuple with children that vertex, a and b.
The generated solutions avoid all labels. In particular adding
all the *other* operations in §1 need not change this count.

### Additional equalities or exclusions

For finite tables and a finite list of operations with given
applicable rules, one can also count the assignments to any
Boolean combination of equations. As in the
[earlier finite graph test on gates](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/selector-feedback.md#7-counting-a-finite-system),
enumerate partitions of all subexpressions, variables and all
relevant named constants, including those in the applicable tests.
Assume known the equalities of the finitely many external keys.
Require the formula and distinct named labels. Check each matching
application has its prescribed output vertex. For the other
applications require outputs outside the named vertices and
identical outputs **if and only if** the complete descriptions
agree. Necessity follows from §3.

Each passing partition now has the graph form above, possibly
with free vertices. Give those vertices fresh different labels
outside all the tests. The graph still satisfies both requirements.
One free vertex gives infinitely many assignments by varying its
fresh label. With no free vertex, a cycle gives infinitely many
by the preceding construction and the acyclic case gives exactly
one. Different partitions give disjoint assignments, because
the original variables determine every subexpression. Sum the
counts. Unlike a single defining equation, a disjunction can of
course specify any finite list.

## 5. Checks and limits

The selector at the two named labels does not imply a binary
operation that reads the first input whenever the second is some
arbitrary t, and the second whenever the first is t. The
[obstruction to two readings](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/tree-presentation.md#1-two-readings-at-one-argument)
still applies. Nor can one conclude that the projected version
of an arbitrary operator reproduces its original fixed points.
The new feature compared with
[interpolation at named labels](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/pin-interpolation.md)
is the return of a whole arbitrary **member of the retract**,
even on rows such as (X,X,_) containing no prescribed labels.

Tests on e6ceb55, Lean 4.33.1, from formal via
`lake env lean --stdin < "$file"` with external files. PASS.

* ProjectPins.lean, SHA-256
  5b68d6a0a9afa4c5cf48b77a037b335a9b6a196621cbac0c5d0fd329c7472242.
  ProjectionTable.leaf checks the two kinds of field stop on
  lambda terms. ProjectionTable.observe assembles the common
  assignment to entries at a row comparison. ProjectionTable.pins
  checks the simultaneous induction including changes of base.
* GraphPins.lean, SHA-256
  f98fc32677aeafbfa8b326fe5404e04eea578516332a0fdf37750421d0d171a2.
  GrowTable.graph replaces advance separation of base cases by
  two local tests that can themselves use the smaller word joins.
  This is important in the cyclic version.

The first lemma uses propext and Quot.sound, the others also
Classical.choice. The formal tests assume the word stop description,
the descent to corresponding positions and the terminal tests.
The compilation, proof of those hypotheses, use of the symmetric
path theorem and counting arguments above are ordinary proofs.

What remains open for [TLCA 25](../../research/problem.md) is
an unrestricted count. The graph test uses a particular realization
of the operations and requires fixed external parameters. Can one
use the parameter **itself** as the feedback variable and separate
two of its possible values without creating more solutions?
