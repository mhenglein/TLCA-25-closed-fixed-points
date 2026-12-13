# Direct links between a pair and its encoded input

13 December 2026 · [issue 101](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/101) · base `b94b602770e1a0a99e622b57e4bf9c70ebaae293`

## Route before implementation

Work in [pure closed untyped β](../research/problem.md) on
[C016](../research/claims/C016.md) at n = 1. Test whether the two
[open families](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/84f194bcceac42da25e420c15594185ad1db269c/notes/open-labels.md)
force incompatible answers. Use [A017](../research/approaches/A017.md)'s
three kinds of tags, initially linking only data and the return tags for
their exact encodings. Generate the literal links by self-application,
keeping the original number last as in [A025](../research/approaches/A025.md).
Use the kernel comparison of [C021](../research/claims/C021.md) inside a
strict induction on endpoint size. Test every stop before the tag, both
slot orders, nonnormal coordinates and pending binders. Build open terms
by selecting individual links at distinct levels. Test whether another
return map can cover inputs outside the data. Count all closed fixed
classes of the proposed extension using delayed terms if necessary.

Try extending the list towards the full range law. Record precisely which
parts depend on the explicit classifier. Check any Lean claims against
their assumptions, scope and controls. Separate ordinary proofs, bounded
tests and replay. [Q001](../research/questions/Q001.md) has no retraction
hypothesis.

## 1. What is being tested

Work up to bound renaming with finite terms. Write = for β-conversion
and →* for finite β-reduction. There is no η-rule or inference from all
closed substitutions to equality of open terms. Put

    ⟨x,y⟩ = λs.s x y,     eⱼ = λx.x(x(…x)) with j+1 copies of x,
    I = e₀,   δ = e₁,     W = λu a b z.z (u u b a),
    T(a,b) = W W a b,     L = λx z.z x,      p* = (v,u) for p = (u,v).

Let E identify all diagonal pairs, identify (I,δ) with (δ,I), and
otherwise use equality of the two coordinates. The diagonal and the
transposition are separate. Closed terms C,U,V are required to satisfy

    c(p) = C ⟨u,v⟩,       Z(p) = T(c(p),c(p*)),
    c(p) = c(q)  iff  p E q,
    U Z(p) = c(p),
    for every X there is q with U X = c(q) and V X = c(q*).

Here p,q range over all closed pairs and X over all closed terms. The
last line implies V Z(p) = c(p*) given the preceding lines.

**Result of this test.** The kernel and both data equations can hold
together with both families of open equations from issue 95.
This answers the finite open-diagram compatibility test for this
classifier in [A062](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/4595fc7d607adf03aaa7402d338b57180c827ef6/research/approaches/A062.md). In fact
one can vary an entire input in place of its two slots. For the C below,
even changing both maps cannot give the last line. For the specified
U,V the last line holds at X exactly when X is a datum. The corresponding
map F has countably infinitely many fixed classes. The obstruction for
this C uses a restriction on its list that a general C need not meet.

## 2. One closed classifier

Use the [stage template](../formal/FrontierResearch/Stages.lean) with
one closed enumerator E₀. For clarity J(X) denotes the literal abstraction
λa.item₀(X) after contracting the classifier application, with a fresh.
Recall the syntax and [two expansions](../formal/FrontierResearch/Links.lean).

    t₀ = Church zero,    tₖ₊₁ = s tₖ,     s adds two,    d adds one,
    Pₖ = E₀ tₖ,          Qₖ = E₀ (d tₖ),
    gₖ = G tₖ,           Hₖ(X,r) = F₀ tₖ (a X) r,
    itemₖ(X) = Hₖ(X,gₖ),
    itemₖ(X) →* Hₖ(Pₖ,itemₖ₊₁(X) gₖ),
    gₖ →* itemₖ₊₁(Qₖ) gₖ.

F₀,G stand for the two literal stage auxiliaries including a,E₀,s,d as
in the template. In the second expansion a is still free. The same
reductions work in the presence of new free variables. In particular
J(Pₖ) = J(Qₖ) by expanding gₖ on the Pₖ side, advancing on the Qₖ side,
then lifting through the earlier levels.

Use the following tags and abbreviate the chosen β-representatives as
shown. The final component of each tag is a distinct normal form.

    D(p) = ⟨⟨u,v⟩,e₀⟩,    A(X) = ⟨X,e₁⟩,    B(X) = ⟨X,e₂⟩,
    c(p) = J(D(p)),        U X = J(A(X)),      V X = J(B(X)).

These are closed operations by abstracting the payload in each tag.
For C abstract the entire inner pair. Use the literal J and T in Z.
List the following links in both orders with unbounded repetition of
each instance up to coordinatewise equality.

1. D((u,u)) and D((I,I)), for every closed u.
2. D((I,δ)) and D((δ,I)).
3. A(Z(p)) and D(p), for every closed p.
4. B(Z(p*)) and D(p), for every closed p.

The notation D((u,v)) simply supplies a pair of coordinates. Each
endpoint has an associated pair p, including p on the B side of line 4.
The two associated pairs of a link are E-related.

### Why the list has the required literal reductions

For a Church input numbered i, use the quotient k by two to select the
link, then use the parity of i to select the side. Write k modulo
eight as 2l+r with l from zero through three and r a bit. Use
line l+1 above and reverse it exactly when r is one. Choose a pair
(u,v) by an enumeration on the quotient of k by eight. For example take the first projection of a primitive recursive
pairing of two naturals to repeat each code infinitely often. Enumerate
pairs of closed bracketed S,K,I expressions, using I at malformed
codes. Decode the [normal application trees](../formal/FrontierResearch/Generator.lean)
as in [A028 §2](../research/approaches/A028.md). This covers every
closed pair up to coordinatewise conversion. The two payload expressions
are fixed λ-programs applied to the original numerical expression t.
They need never be run to obtain the tag. Use the same expression twice
on a diagonal. For the particular transposition and the fixed diagonal
endpoint use the constants directly.

For precision use Θ = H H with H = λr y.y (r r y) and set

    E₀ = Θ (λe t. (select t) B₀ … B₁₅ t).

There are sixteen endpoint templates determined by i modulo sixteen.
Each Bⱼ is λz.tagⱼ(e,t) ignoring z, with the specified tag written
literally. Insert e at each occurrence of the enumerator in its J's.
Use a fresh binder for each J. The selector computes a numeral residue
and returns the corresponding projection. For fresh b₀,…,b₁₅,
(select t) b₀ … b₁₅ converts to bⱼ for t = tₖ or d tₖ.
By confluence and [weak head factorization](../formal/FrontierResearch/WeakHead.lean)
it reaches that variable by head steps. A restricted suffix could not
change an application, an abstraction or another variable into bⱼ.
Substitution of the templates preserves that prefix. Θ unfolds with
the literal E₀ in place of e.

Thus every weak head stop before the final contraction is an application
with original last argument t. Afterwards the result is the **literal**
tag with its chosen payload expressions, an abstraction. Factor any
reduction to its very endpoint. The restricted suffix either leaves a
last argument convertible to the original numeral or is a reduction
of this tag. In particular the last arguments at two unfinished stops
can be compared even if they have been reduced differently. Different
addresses (k,side) have different normal numerals, and all numerals
have two initial binders so differ from I. This is the use of
[A025 §1](../research/approaches/A025.md). A program merely convertible
to the right tag would not establish the stop property.

### The same program supplies both hypotheses

Here are the assignments for [Dispatch.Table](../formal/FrontierResearch/LiteralReturn/Dispatch.lean).
Take s = λn f x.f (f (n f x)) and d = λn f x.f (n f x). At (k,side)
use the normal Church numeral for i = 2k + side as marker. Induction
on k using the two definitions gives the number conversion. The normal
forms distinguish both k and side. As selector one may use t σ r₀
where r₀,…,r₁₅ are the sixteen projections and
σ = λw.w r₁ … r₁₅ r₀. Thus the open selector applied to sixteen
variables equals variable i modulo sixteen. After unrolling Θ and
substituting t the body is literally that selector application with the
sixteen B terms in place of the variables, applied to t. The chosen B
is the constant abstraction on the indicated tag. These are precisely
the conditions of `Builds`. The checked `stops` proof allows all
reductions, including reductions in unchosen branches and under their
binders before selection.

At each address take `fst,snd` from the following table, where u(t),v(t)
are the two coordinate expressions for that precise t. A and B
denote kinds of tags. The row entries give the associated raw pairs.

| Line | First endpoint before reversing | Second endpoint before reversing |
| --- | --- | --- |
| 1 | D at (u(t),u(t)) | D at (I,I) |
| 2 | D at (I,δ) | D at (δ,I) |
| 3 | A at (u(t),v(t)) | D at (u(t),v(t)) |
| 4 | B at (u(t),v(t)) | D at (u(t),v(t)) |

An A at p uses Z(p), a B at p uses Z(p*). In the last two rows
the two numerical expressions t differ, but the quotient used for
decoding is the same. Hence both coordinates convert across a link.
In the other rows E follows by its definition. This gives the
`literal` and `pair` fields. For any requested u,v choose the pair
code first and then the desired residue. At both addresses the
coordinate expressions convert to those u,v, so congruence under
all the literal templates gives `Has` for each requested link.
[Dispatch](../formal/FrontierResearch/LiteralReturn/Dispatch.lean)
derives `Script` and `Covers` from these conditions on the same list.
The arithmetic, enumeration and instantiation of the finite templates
are ordinary mathematics.

### Exact witnesses for the dispatch assumptions

Here is the substitution check for [Builds](../formal/FrontierResearch/LiteralReturn/Dispatch.lean#L40).
Use exactly [Stages.D and Stages.Y](../formal/FrontierResearch/Stages.lean#L111).
The first is λr y.y (r r y), so the second is literally H H in the
notation above. Choose the syntax of select t to be t σ r₀. Take b to
be the body

    (t σ r₀) B₀(e,t) … B₁₅(e,t) t

under the two binders e,t, using the literal tags of the table.
In each tag expand the template for J **with e as enumerator**.
This is finite syntax. It uses the free variable e, with no occurrence
of the term being defined at this step. Set c.e to Stages.Y applied
to λe t.b, and c.s,c.d,c.t to s,d and the normal Church zero.
This gives the first equality of Builds by definition, before any
β-step.

For address (k,side) put w = last c (k,side), i = 2k + side and
j = i modulo 16. Use g = (w σ r₀) b₀ … b₁₅ with sixteen fresh
variables, and substitute Bₕ(c.e,w) for each bₕ. This is the
substitution called s in Builds. Substituting first for e under
the t binder and then for t in b gives exactly this instance of g
applied to w. In particular the copies of w in the two coordinate
expressions have not been normalized. The claim holds under the
fresh binders too, since c.e and w are closed and the template
insertions shift indices. As σ sends each projection to its cyclic
successor, g converts to bⱼ. At j the substituted branch is λz.Z
with the unused z fresh and Z precisely the table tag at this address.
These give the other three conditions of Builds.

Finally, write k = 8q + 2l + r, where r selects reversal. For the
four [coverage obligations](../formal/FrontierResearch/LiteralReturn/Dispatch.lean#L117)
take r = 0. With l = 0 choose q decoding (u,u) for the diagonal.
With l = 1 take q = 0 for the fixed transposition. With l = 2 and
l = 3 choose q decoding (u,v) for the requested ordered pair.
Both endpoints decode q since their numbers are 2k and 2k+1.
The l = 3 tag uses the reversed data slots and the unreversed raw
pair. Coordinatewise conversion now supplies the two β-equalities
in Has in each case. Taking r = 1 supplies the reversed links in
§4. The repetitions in the enumeration allow every new index to
be above any finite list of earlier choices. These witnesses
instantiate the hypotheses on paper. The Lean statements still
take the table and link conditions as inputs.

## 3. The kernel and the test for all return maps

A [match](../formal/FrontierResearch/PairedReturn/Marks.lean) compares
variables with themselves and respects application and abstraction.
It can also relate two complete [slot shapes](../formal/FrontierResearch/Slots.lean)
at a mark when at least one has both slots I. The other can have any
slots. A meet means that there are matched reducts. This relation is
symmetric and respects conversion of either source by the marked
reduction theorem and confluence. We do not compose meets transitively.

Assign an integer f(u,v) constant on E. Use either of two tests on a
pair of reducts P,Q.

* For the equality test require P and Q to be the same term.
* For the marked test require a match. Also require f to be unchanged
  when each of the two coordinates has a meet with its replacement.

**Comparison lemma.** If the test succeeds on reducts of c(p),c(q),
then f(p) = f(q).

Here are the details of the descent. Give D(p) weight f(p) and every
literal list program the weight of its associated pair. This is
well-defined on source syntax. Programs are applications with distinct
last numerals at different addresses. The D's are abstractions and
their components can be projected. The two ends of each link have
the same weight.

We use the [C021](../research/claims/C021.md) comparison of λa.item₀
outputs in the following form. At a successful test with left endpoint
P it suffices to know that successful tests of source payloads with
left endpoint of size strictly less than |P| preserve weights. The
payloads are the original inputs and literal list ends only. This is
[Links.read](../formal/FrontierResearch/Links.lean) for equality.
For the marked test [Compare](../formal/FrontierResearch/LiteralReturn/Compare.lean)
proves the same statement. To see why, give the empty tail weight zero
and an item at level k+1 in the tail at k its payload weight minus
the weight of Pₖ. Sum the tail and current weights. Both expansions
in §2 preserve the sum. At a stage, after advancing complete blocks,
the application cannot reach an abstraction. It cannot be a whole
mark, since a shape can reach a wrapper. Its two children therefore
match separately. A visible current payload under a is read by
matching the last arguments, using the bare head a and the fact that
a whole shape with slots I,I cannot have that last argument. A pending
operator is an abstraction whose opened body reduces from a stage
and cannot have the bare head a with one argument. Thus it is clear
of a mark at its root. Compare two such bodies recursively, with
the same weight offset on both sides. The visible and pending cases
cannot meet. A nonempty tail has a first operator with no abstraction
reduct, so it cannot match an empty tail ending in a variable or an
application whose operator can still reach an abstraction. For the
latter case, follow that reduction through the match. The other
operator would have an abstraction reduct or be a marked shape,
both impossible. Thus the nonempty cases compare recursively at
the two children. Opening a binder keeps its body size, strictly
below that of the abstraction. All these comparisons charge the
left side only. This explains why the argument still works for
different sizes and different numbers of complete blocks.

Now induct on |P|. In a smaller comparison of source payloads an
unfinished list program cannot meet an exposed tag. A Church pair
is an abstraction and never a whole shape. If both stops are
unfinished, ordinary matching of applications compares last arguments.
They normalize, so a match of their reducts forces the same numeral.
Indeed follow one reduction to normal form, then use the fact that
a normal term can match only itself. A whole mark at an application
would put I last on one side by the shape rows, which is impossible.
Thus the addresses agree.

Two exposed tags compare only at the same tag number, by the same
normal form argument. For D the coordinate comparisons suffice. For
A and B the two slots are recovered in order, still at a successful
test. In the marked case use
[alignment](../formal/FrontierResearch/PairedReturn/Read.lean). Its
exception is an entire pair of I slots on one side. No literal label
can reduce to I, since its body always has an application root.
Read the first slot in A and the **second** in B. These are reducts of
c at the associated pairs. The left slot is strictly smaller than the
payload endpoint, so induction applies. This proves the lemma.

Take the equality test with f the indicator of any one E-class.
The lemma reflects E. The diagonal and transposition links and
congruence prove preservation. Lines 3 and 4 give both data equations.
In particular two L-fixed data classes occur, represented by Z(I,I)
and Z(I,δ), by [C016](../research/claims/C016.md).

For j = 2,3 take the marked test and the indicator of the class of
pⱼ = (I,eⱼ). This class is a singleton on β-classes and both terms are
normal, so the coordinate condition on f holds. For **any** closed M,
the terms M Z(pⱼ) and M T(I,I) have a meet by marking the entire input.
If M returns c(pⱼ) on both data and returns c(q) at T(I,I), the lemma
forces q E p₂ and q E p₃. This contradicts the two distinct normal
forms. This proof excludes any simultaneous M,N for this classifier
even without assuming a value for N.

## 4. All finite open diagrams

For U let R(X) = A(X) and d(p) = D(p). For V take R(X) = B(X) and
d(p) = D(p*). In both cases put r(p) = Z(p). Given any finite list
p₁,…,pₘ, choose strictly increasing levels kᵢ with

    Pₖᵢ = R(r(pᵢ)),     Qₖᵢ = d(pᵢ).

Here = requires only conversion. Repetition of the list accounts
for repeated pairs. Let h be above all chosen levels. For distinct
free variables Xᵢ define the following finite term from the bottom up.

    Sₕ = itemₕ(d(x,y)),
    Sₖ = Hₖ(Yₖ, Sₖ₊₁ gₖ),
    Yₖ = R(Xᵢ) at k = kᵢ and Pₖ elsewhere.

At all defaults Xᵢ = r(pᵢ), advancing backwards through the equations
of §2 gives λa.S₀ = J(d(x,y)), open in x,y. At (x,y) = pᵢ vary only
Xᵢ, leaving it free. Then Sₖᵢ₊₁ = itemₖᵢ₊₁(Qₖᵢ), so the g expansion
gives Sₖᵢ = itemₖᵢ(R(Xᵢ)). Every earlier level transports this answer
back to level zero by the item expansion. Hence λa.S₀ is U Xᵢ or
V Xᵢ, respectively, as an open equality.

For the converse diagram choose new increasing levels with
Pₖᵢ = d(pᵢ) and Qₖᵢ = R(r(pᵢ)). Start at Sₕ = itemₕ(R(X)), and
use Yₖᵢ = d(xᵢ,yᵢ). At all defaults
(xᵢ,yᵢ) = pᵢ the term is U X or V X. At X = r(pᵢ) varying just
(xᵢ,yᵢ) gives J(d(xᵢ,yᵢ)). Substituting disjoint raw T blocks for
the input variables proves precisely the families of issue 95.
No simultaneous variation of several groups was assumed. Thus
adding those necessary equations to the data equations and kernel
does not imply a contradiction or the range law.

## 5. Every closed input and the fixed classes

For a closed X, U X = c(p) implies X = Z(p). To see this, use the
[C021 path description](../research/claims/C021.md) on A(X) and D(p).
On syntax, A(X) is an abstraction while every list program is an
application. Thus the first step to a different vertex must be a join.
It cannot join D(p). A join to a list program cannot be pending, by
the application root in that case. It must expose kind A, since pairs
project and tag numbers differ. Projecting this join gives X = Z(q)
for the actual associated pair q. The data equation and exact kernel give q E p.
Since reversal preserves E, Z(q) = Z(p). Conversely X = Z(p) gives
both answers by the data equations. The same path argument also
shows U is injective. If A(X) and A(Y) start and end a path with
no nontrivial link, X = Y by projection. Otherwise both arguments
are data and the kernel and reversal again suffice.

Consider F X = L (T(U X,V X)) = T(V X,U X). Its square on data is
the identity, by the data equations. On data it has exactly the two
fixed classes in §3. For arbitrary X its fixed equation is

    X = T(J(B(X)),J(A(X))).

For every closed X the right side reduces to a wrapper λz.z t, a
head normal form. Hence unsolvable terms cannot be fixed. This does
not require the slots or any raw coordinates to have a head normal
form. Define literal terms with the J templates expanded under fresh
binders.

    K = λd z.T(J(B(d d z)),J(A(d d z))),
    Xᵢ = K K eᵢ,    i ≥ 0.

These are the terms `escape c i` in Lean. In the notation of
[Head](../formal/FrontierResearch/Head.lean), `payload c` is the open
T body with a single free argument. `Head.insert` replaces that argument
by the variable expression d d z under the two binders. Thus
`Head.loop (payload c)` is K up to bound renaming, and `Head.tagged`
applies it first to itself and then to eᵢ. Both head steps exhibit
the fixed equation. [Escapes](../formal/FrontierResearch/LiteralReturn/Escapes.lean) checks
these stops and the descent that follows. We show that no Xᵢ is
a datum, and that distinct indices give distinct classes. Suppose
otherwise and take a smallest common reduct among comparisons
Xᵢ with Z(p) and Xᵢ with Xⱼ for i ≠ j. Factor reductions from Xᵢ or Xⱼ.
Before the second head step a stop has the last normal argument eᵢ
or eⱼ. After it the stop reduces from the displayed T. A slot shape
is either an abstraction or an application with the second slot last.
No reduct of J on any argument can be a normal eₖ. To see this, strip
the binder. The stage body remains an application, and its operator
is either an abstraction or an application by the stage views, so
it cannot have the required variable operator. Thus the two sides
of the minimal comparison must both come from T. Recover their first
slots at a strictly smaller common endpoint by
[encSmaller](../formal/FrontierResearch/TwoClasses/Return.lean). They compare J(B(Xᵢ))
with J(D(p)) or J(B(Xⱼ)).

Apply [Links.extract](../formal/FrontierResearch/Links.lean) to the
literal abstractions at this endpoint. Its vertices are the two
payloads and the literal list programs, and its nontrivial edges are
list links or joins at strictly smaller common reducts. If the two
payloads coincide literally in the second comparison, Xᵢ and Xⱼ have
identical last arguments, already impossible. Otherwise a path must
leave B(Xᵢ) by a join since it is a literal abstraction and all list
programs are applications. It cannot join D(p) or an unfinished program.
A join to B(Xⱼ) projects a smaller common reduct of Xᵢ and Xⱼ. A join
to a list program must expose a B tag. The tag reduction gives a
smaller common reduct of Xᵢ and Z(q) for its actual pair q in that
orientation. Either conclusion contradicts minimality.

There are therefore countably infinitely many fixed classes outside
the data and in total, since finite syntax gives the upper bound.
This computation does not claim that the Xᵢ exhaust the extra classes.
It counts every solution, irrespective of how its representative was
built.

## 6. More links, even for infinitely many inputs

This section is an ordinary proof. It uses a different anchor from §3.
It allows the program to attach arbitrary inputs, subject to the
following two exclusions. As before the listed programs must stop with
a unique number last or at a reduct of the indicated literal tag.
Assign a pair to each endpoint so that the two assigned pairs at a
level are E-related. Keep the three old types of endpoints with their
old assignments. Also allow a computably enumerable collection of
extra endpoints A(X), B(X), assigned a pair t. Write j = 2,3.
Assume for **each** extra endpoint that

* t is outside both E-classes of pⱼ,
* in kind A, X differs from Z(pⱼ) for both j, and in kind B, X
  differs from Z(pⱼ*) for both j.

The second bullet permits many other data. The exclusions are
hypotheses about the finished terms, with no assumed effective
inequality test. A sufficient way to verify them is to attach inputs
known to be outside the data to a fixed pair away from the two probes.

**Conclusion.** Again no M can take the required values at the two
probes and always land among the labels, even if M need only do so
on slot inputs. The test input can depend on the enlarged program. The extra
endpoints are listed with their kind, argument and assigned pair. For their
exposures use the actual argument expression inside each tag.

Use the [two adaptive matches](general-return.md#choosing-the-two-hidden-arguments).
For a closed waiting term w write b = w (λx y.x), b′ = w (λx y.y) and
Y = T(b,b′). For each j allow a mark on two entire shapes with closed
slot pairs as follows. Put f = c(pⱼ), g = c(pⱼ*). Use only these
rows or their column exchanges, testing positions up to β.

    (b,b′)   (f,g)
    (b′,b)   (g,f)

Reversing just one column is forbidden. Write ≈ⱼ
for existence of such matched reducts. These tests are computably
enumerable. They respect conversion on either side. For instance a
wrapper consumed by an application can be exposed on the other side,
then both inner shapes use the reversed row.

**Effect of activation.** If Y = Z(pⱼ), slot recovery gives b = f
and b′ = g. Thus in **both** rows the columns agree componentwise.
Each shape converts to T on its indicated slots. Indeed finish the
pending binders, following the slots, then remove wrappers by
unrolling T in the opposite direction and swapping the order at
each wrapper. Hence the terms at a mark convert. By congruence
for every pair of closed terms M,N we have M ≈ⱼ N only if M = N
after this activation. This also applies when N is Z(pⱼ*).

Use the same totalizer and program recursion theorem as in the linked
construction to make w search using its own finite code. Search for
either kind of event, with a fixed order for ties.

1. For an extra endpoint of kind A find X ≈ⱼ Z(pⱼ). For kind B use
   X ≈ⱼ Z(pⱼ*). On either success return the Church pair of the two
   slots of Z(pⱼ), in **forward** order.
2. Find an abstraction reduct of w. On success return Ω = δ δ.

A win in 1 gives Y = Z(pⱼ). By activation the kind A test would
then give X = Z(pⱼ), and the kind B test would give X = Z(pⱼ*).
Each contradicts its own exclusion. Returning reversed slots in
the kind B test would spoil the componentwise agreement above.
The second would give w = Ω, impossible by confluence. Hence neither
wins. In particular b,b′ have no abstraction reduct. They cannot
equal any label, all of which reach an abstraction.

Now use the §3 induction separately for each j with the indicator of
pⱼ and match ≈ⱼ. Normal terms and tags have the same comparison rules.
At a whole mark on two pending programs the last arguments would
include a term convertible to b or b′. Neither can equal a numeral.
For two original exposures of the same kind A or B, a whole mark
in the slot comparison is likewise impossible. An internal mark on
pending open slots cannot have both positions closed. The stage and
tail proof still applies. In particular at a visible operator a last
argument headed by the free a cannot be a closed position. Two extra
exposures have weight zero. An extra exposure and an original exposure
of the same kind could differ in weight only if the original has
assigned pair E-related to pⱼ. In that event its coordinate classes
are precisely the two probe coordinates. Projecting the tag gives
exactly the excluded event 1. Thus every comparison preserves this
indicator. Since M Y ≈ⱼ M Z(pⱼ) for both j, any label returned at Y
would have to belong to both probe classes. This is impossible.

### A version with different answers on the extra inputs

Alternatively suppose all extra arguments are outside **all** data,
and within each kind equal extra arguments have E-related assigned
pairs. For example this consistency follows from the exact kernel
when each extra is linked to its assigned D. Allow every pair as a
possible answer. Suppose only that on the enumerated extra endpoints
the two indicator values are computable. Then the same conclusion
holds. In event 1 search for X ≈ⱼ Z(q) for **any** q. Also search
for two extra endpoints of the same kind with different j-indicators
and X ≈ⱼ X′. In both searches return the forward slots of Z(pⱼ).
A win would give an extra argument in the data or equal extra
arguments with unequal indicators. In the remaining induction there
can be no extra versus original exposure in A or B, and two extras
of the same kind that match have equal j-indicators. No decision
about the indicators of unrestricted closed pairs is needed.

### A concrete enlarged test

Let S consist of all terms equal to one of the following.

* A closed β-normal form or Ω.
* T(a,b) with either slot having a head normal form, having a reduct
  with two initial binders, or being equal to Ω.

Add A(X) linked to D(r) and B(X) linked to D(r*) for X in S,
where r = (I,e₄). The set is computably enumerable. One may enumerate
finite certificates on codes with fallback I if a bounded check fails.
Give each code infinitely many trials with unbounded bounds. Decode
the resulting X only inside its tag, so the last-number proof in §2
still applies, with four more ordered links in the residue schedule. The new
selector has twenty-four projections.
Neither the kernel nor the term doing this decoding is needed by the
certificate test.

No T has a normal form, by the four slot shapes, and each reaches a
wrapper. Further, every J value reaches exactly one leading binder
with a body having no head normal form, by the
[stage calculation](../research/approaches/A024.md). Hence S misses
all data by slot recovery. For the equality proof of §3, two extra
exposures of the same kind have equal weight. One extra and one
original exposure of that kind cannot meet by ordinary conversion.
This verifies the exact kernel, and §4 still applies. The range law
now holds at every datum and every member of S, including T(I,I).
In fact these are all successes by the path argument of §5, since
all incident A tags have argument in those two sets. The map sends
T(I,I) to the proper cycle indexed by r and r*. Thus exchange on all
inputs need not commute with the proposed retraction.

The same Xᵢ of §5, using the enlarged J, still give infinitely many
distinct fixed classes outside the data. Each Xᵢ is a T with literal
J values in both positions, so it cannot be in S. A join to a new B
tag would force that membership, and all the other cases of the
minimality proof are unchanged. The adaptive test above excludes
**every** replacement of the two return maps for this enlarged C.

The exclusions matter. For example, adding the link from A(Z(p₂))
to D(r) would contradict the required kernel by the original data
equation. More generally an arbitrary-input assignment as in
[A017](../research/approaches/A017.md) includes inputs equal to
the probes. It cannot be put under the extra-endpoint hypotheses
merely by treating it as a list of syntactically different terms.
An arbitrary application may compute a probe and have other pending
stops that do not satisfy §2. The induction does not permit replacing
such an application by any convenient convertible representative.

## 7. Evidence and remaining question

The eight [scoped modules](../formal/FrontierResearch/LiteralReturn/)
at [323328c](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/323328cf2e30a056ebb6fdbc4e718623621bbeb5)
passed a fresh single-worker build, individual kernel replay and
statement and axiom checks with Lean 4.33.1. Of 77 theorems, four
use no axioms, three use only `propext`, 41 use `propext` and
`Quot.sound`, and 29 also use `Classical.choice`. There are 30
definitions, four structures and one inductive predicate.

* [Dispatch](../formal/FrontierResearch/LiteralReturn/Dispatch.lean)
  proves the stop and coverage implications for a table with the
  stated arithmetic, selector syntax and tag entries. Constructing
  that table is the ordinary proof in §2. Lean does not assert
  existence of a table.
* [Compare](../formal/FrontierResearch/LiteralReturn/Compare.lean),
  [Program](../formal/FrontierResearch/LiteralReturn/Program.lean) and
  [Descent](../formal/FrontierResearch/LiteralReturn/Descent.lean)
  check the marked and equality comparisons. In
  [Kernel](../formal/FrontierResearch/LiteralReturn/Kernel.lean)
  `reflects` uses `Script` and `preserves` uses `Covers`. Both are
  needed by `kernel`. The positive control `dataEquations` only
  needs `Covers`. In
  [Failure](../formal/FrontierResearch/LiteralReturn/Failure.lean)
  `noThird`, `noLaws` and `noRetraction` need only `Script`.
* [Range](../formal/FrontierResearch/LiteralReturn/Range.lean)
  proves the first-edge assertion, the exact success set and
  injectivity of U. In
  [Escapes](../formal/FrontierResearch/LiteralReturn/Escapes.lean),
  `dataCount` uses both hypotheses. `fixedEscape` needs neither.
  `outside` and `distinctEscapes` use only `Script`. Countability
  follows from finite syntax as in the
  [base development](../formal/FrontierResearch.lean).
* The open diagrams in §4 and **all of §6** are ordinary proofs.
  The enlarged program does not meet the original `Script` restriction.
  No conclusion here uses failure of a bounded search.

To repeat the scoped checks from a clean checkout, in `formal/` run

```sh
set -e
export LEAN_NUM_THREADS=1
lake env lean --version
lake build +FrontierResearch.LiteralReturn.Dispatch
for unit in Compare Program Descent Kernel Failure Range Escapes Dispatch
do
  mod="FrontierResearch.LiteralReturn.$unit"
  lake env leanchecker "$mod"
  {
    printf 'import %s\n' "$mod"
    awk '
      /^namespace FrontierResearch/ {ns=$2; subns=""}
      /^namespace Script$/ {subns="Script."}
      /^end Script$/ {subns=""}
      /^theorem / {
        name=ns "." subns $2
        print "#check " name
        print "#print axioms " name
      }
    ' "FrontierResearch/LiteralReturn/$unit.lean"
  } | lake env lean --stdin
  printf 'Verified %s\n' "$unit"
done
```

The [handoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/101)
records the clean-source checks. The shared audit and import list
are outside this branch.

**What remains.** In a direct list construction, an arbitrary raw
input can compute a datum very late. A pair chosen by a waiting
program can also become a probe after that computation. The tests
of §6 do not classify such an input. The missing step is an
argument for all such assignments, or an independent way to realize
the range law while preserving E. The result leaves C016 at n = 1
open for general C and leaves [Q001](../research/questions/Q001.md)
open.
