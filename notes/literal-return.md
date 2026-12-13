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
together with both families of open equations from issue 95. In fact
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
link, then its parity to select the side. Use k modulo eight for kind
and order. Choose a pair (u,v) by an enumeration on the quotient by
eight. For example take the first projection of a primitive recursive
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

For the converse diagram take the links in the opposite order,
start at Sₕ = itemₕ(R(X)), and use Yₖᵢ = d(xᵢ,yᵢ). At all defaults
(xᵢ,yᵢ) = pᵢ the term is U X or V X. At X = r(pᵢ) varying just
(xᵢ,yᵢ) gives J(d(xᵢ,yᵢ)). Substituting disjoint raw T blocks for
the input variables proves precisely the families of issue 95.
No simultaneous variation of several groups was assumed. Thus
adding those necessary equations to the data equations and kernel
does not imply a contradiction or the range law.

## 5. Every closed input and the fixed classes

For a closed X, U X = c(p) implies X = Z(p). To see this, use the
[C021 path description](../research/claims/C021.md) on A(X) and D(p).
Work on β-classes. Every nontrivial link incident with an A-tag has
an argument Z(q). Distinct tag kinds are disjoint, so leaving A(X)
requires X = Z(q). The data equation and exact kernel give q E p.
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
not require the slots or any raw coordinates to have a head normal form. Define literal
terms with the J templates expanded under fresh binders.

    K = λd z.T(J(B(d d z)),J(A(d d z))),
    Xᵢ = K K eᵢ,    i ≥ 0.

Both head steps exhibit the fixed equation. We show that no Xᵢ is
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
slots at a strictly smaller common endpoint. They compare J(B(Xᵢ))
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
