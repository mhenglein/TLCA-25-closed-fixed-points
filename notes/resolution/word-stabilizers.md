# A single input bounds the words, and an obstruction to conjugation

24 December 2026. [Stabilizers](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8031112047)
and [dynamics](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8031547477).
Draft base 480cc44. Ordinary arguments for review, with two Lean tests.
Use finite terms modulo beta. Take products of unary terms by
composition applied to a fresh last argument, abstracting the result.
Use actual abstractions for members of a monoid. No eta rule.

## Question and route

[The unit construction](invertible-words.md) realizes any finite
group G at a projection P. Write U(g) for the corresponding units
of M = {P H P | H closed}, with identity P. In addition to the units
there are single tagged letters, indexed by arbitrary closed terms.
Some have been assigned group values by a c.e. table. The other
letters survive as independent symbols.

Consider the following route to **all positive finite counts**.
Take cyclic G of any size at least two. Find a closed retraction
whose image D in M contains the units, consists of finite products
of units and tagged letters, and is closed under conjugation by
U(a) for one nonidentity a. Then retract and conjugate. On the
image only the units can be fixed, by §2 below. Conversely they
are all fixed, and the output always lies in D. This would count
**all** closed solutions. The word length need not be bounded
in the proposed construction.

**Result.** For the implementation in §1 **no such retraction
exists**. In fact no closed program with image among these products
can have a nonsingleton image closed under this conjugation. We
can replace cyclic G by any finite G and conjugation by several
other changes. Even one visit of a specified test input to a raw
word forces a bound on the entire image of that iterate.

The risks are unbounded computations inside letters, input symbols
copied into their residual code, and previously visible symbols
that have since been assigned. First try to expose any such code
after a common reduct. Then test the effect of deleting an arbitrary
subset of assigned letters in a presentation of maximal length.

## 1. Normal generators

Use the construction of [§§2–4](invertible-words.md#2-letters-and-instructions)
with the following spelling convention. We specify a new installation.
No change to an already installed program is inferred. G has effective
names covering it, with the lists of names of product 1 c.e. An
assignment is any c.e. list of pairs (X,n) of closed terms and names.
Read X up to beta and require equal inputs to have equal assigned
group values. For finite G we use its ordinary effective table.

Use the letters Cᵢ,Lᵢ,Rᵢ of weight 1 with C = C₀, and the rigid letters

    Aₙ = Ω (pair 0 n),                W_X = Ω (pair 1 X),

where Ω = (λx.x x)(λx.x x), numbers are Church numerals and
pair u v is inlined as λk.k u v. Aₙ has weight the group element
named by n. An assigned W_X has its assigned weight. The unassigned
ones are separate symbols. Install every finite word of group
weight 1, using only assigned keys. In this list one may use Cᵢ,
Lᵢ,Rᵢ as well. Use bounded trials on certificates, with the empty
list as default. Put P = λb.C(C b) and

    Cᵢ = Lᵢ Rᵢ,        Lᵢ = Cᵢ₊₁ Qᵢ Lᵢ,        Rᵢ = Rᵢ Cᵢ₊₁,

with Q₀ the one-letter word C, the other Qᵢ from the list. Use
the loader calls of [§3](invertible-words.md#3-keeping-the-weight-visible-until-the-binder).
The loader emits the first letter with a loader of the suffix,
or returns its state for an empty list. A list and its certificates
are data, coded by a numeral. A descriptor d specifies a recursive
letter and index, or a load with such data. The tag t codes a list
of names for its weight, including for every pending suffix.

Make each call

    D D I d t,       I = λx.x,

where D is **closed normal**. Here are details ensuring that the
spelling is possible.

* D starts λp i d. Its body selects one of finitely many literal
  alternatives λdummy v.B(v). The selector S(i,d) is applied to
  the alternatives. It is normal at free i,d with variable head
  there. At i = I on any valid d it selects the correct variable
  on a fresh variable list. Use a selector computing on numerals,
  written under the guard i, replacing applications a b recursively
  by i a′ b′. One may add a leading i to the selector.
* In B(v) the state v occurs at the end of the indicated word.
  Keep the actual word applications. Write recursive operators as
  p p I d′ t′. Guard the computations of new data by i as above.
  The data need only convert to the right numerals. Write the head
  Ω of a rigid letter as i δ δ where δ = λx.x x. Use literal pair
  binders. Any computed label inside such a pair can likewise be
  guarded. A closed term specified by a numerical code can be
  supplied up to conversion by an evaluator on syntax. There is
  no guard around B(v) that has to run after v is supplied. Every
  active head in the description before substitution is a variable.
* Consequently before consuming t the weak head selection
  reaches λdummy v.B(v) with p,i,d supplied. Indeed selection
  reaches the indicated variable on fresh alternatives by weak
  head factorization, so the same path accepts the literal
  alternatives untouched. Supplying t now gives λv.B(v) with
  the displayed word body, possibly with data still to compute.
  This includes the case B(v) = v. The extra I is before the
  descriptor and the final tag. At every application stop of
  the operator before consuming t, t is still its last operand.

Thus the original weight proof applies also with this convention.
For clarity, include the computed forms of the rigid heads and
data among intermediate letters. The computed head I δ δ is a
zero convertible to Ω. At a weak head stop of a word on free b
there is either b, a rigid operator applied to a remaining word,
or a pending operator with its operand still a word. Going past
its state binder preserves total weight and takes a positive
number of steps. By weak head factorization to **the specified
endpoint**, every reduct has the corresponding split up to
reductions of the two children. In comparing two words induct
on the size of their common reduct. At an application, compare
the operands by induction. A rigid operator cannot meet a pending
one, which reaches a binder. Two rigid operators read the same
kind and label. Two pending operators meeting at an application
have matching final tags by head factorization on the operators.
If they meet at a binder, compare their word bodies by induction
at its fresh variable. Each such common body is strictly smaller.
This checks the tag test even when the join leaves an unfinished
computation or opens a binder internally.

[The composition identities](invertible-words.md#2-letters-and-instructions)
give P² = P and P V P = P for every installed word V. If words
V,W on group letters have equal weight, using a single letter R
of inverse weight gives

    (P V P)(P R P) = P = (P R P)(P W P).

So P V P = P W P. In particular P Aₙ P represents U(g(n)).
The argument for [all one-sided inverses](invertible-words.md#5-counting-all-one-sided-inverses)
is unchanged. It uses precisely the chain of right operands at
a common reduct and the absence of a binder reduct of C applied
to a state. The latter follows since the leading recursive
letters keep exposing further leading recursive letters.
A raw word below is an abstraction λb.V(b) for an ordinary
word V of recursive and rigid letters, with closed data. Loaders
can be expanded into their finite lists by conversion. We allow
the empty word. Raw words need not lie in M.

## 2. Reading the gaps between unassigned keys

Use the **free product** of G with the free monoid of unassigned
symbols as the weight, instead of the coarser direct product.
Concretely the weight is a finite list

    g₀, [x₁], g₁, …, [xₖ], gₖ.                                        (1)

Here xᵢ are unassigned classes. Retain every group gap, even if
its value is 1. Multiply by concatenating, multiplying the two
meeting group elements in order. This is associative by the group
law, also when the middle factor has no symbols. Each rule in
§1 preserves these weights. The exact same induction proves that
(1) is independent of the raw spelling. In particular the *order*
of the gaps matters. Write ℓ for k.

In the submonoid generated by the units and B(x) = P W_x P,
(1) is complete. Delete all assigned keys by their unit equations
and multiply neighboring units. The resulting product with a
unit in every gap recovers the element. There is no claim of
completeness on arbitrary raw words.

Left multiplication by U(a) and right multiplication by U(d)
take (1), for k positive, to

    a g₀, [x₁], g₁, …, [xₖ], gₖ d.                                    (2)

The two changes are independent. If the element is unchanged
then a = d = 1. At length zero for an element in M we get
exactly the usual group test a g₀ d = g₀, since sandwiching the
raw word by P gives U(g₀). This proves the claimed fixed point
test on D. It also recovers the assignment predicate on arbitrary
closed inputs by a single commutation test on B(x) for abelian
G and any nonidentity a. It does not decide the predicate.

## 3. Testing one input

Put θ = Ω I. For **any** closed program R, if R(θ) is a raw
word up to beta, there is a *single* finite raw word at free y
representing R(y), in which the only dependence on y is inside
the labels of W. Thus there are finitely many closed unary
programs f₁,…,fₘ, possibly none, giving all its W labels as
fⱼ(y) in order. In particular ℓ is bounded by m on the entire
closed image. This is also true for an infinite G.

Here is the point of the spelling convention. A finished form
is a literal abstraction on b with the word written out by
application, using D D I d t with **normal** numerical d,t,
and rigid letters with literal Ω and normal numerical tags.
Allow a loader call. The payload X in W_X is any closed term.
There is no bound on its redexes. A raw word is convertible
to a finished form.

Write Δ for full parallel development. The Δ of a finished
form has a further reduction to a finished form. In the chain
of operators there is no redex crossing into the operand. A
call operator has just D D to contract, since D and the data
are normal. Continue it through selection, application to the
remaining state, normalization of the new numerical data and
conversion of I δ δ to Ω. Use the actual templates of §1.
For an empty loader this just passes the state. In a rigid
letter the Ω step stutters and an arbitrary payload simply
advances. Working inside first therefore completes the whole
finite word. This step does not require full normalization of
a closed program computed as a payload.

Consequently **every** reduct of a finished form extends to a
finished form. For a path of k positive parallel rounds use
the triangle from its first round to Δ of the source, then
the completion just described. Project the remaining k−1
rounds across this entire continuation by a rectangle. Apply
induction on k to the new finished source and the projected
path. The case k = 0 is immediate. Empty rounds are harmless.

Join R(θ) to the indicated finished form, then continue the
common reduct to another finished form. Mark only the displayed
input θ on the R side and follow its residuals. Every step
inside it stutters and it never supplies a binder. Restore a
variable y at the surviving marks. This gives a reduct of R(y)
by the same exterior steps. At a finished endpoint **every**
literal θ lies inside a payload X of W_X. Indeed D and all
numerals are normal, D is not δ, and the argument of a displayed
Ω is a pair, not I. A larger application on the word spine
cannot be Ω I either. In the inlined pairs all other applications
outside the payload have variable head. The variable y thus
appears only inside the indicated closed labels. Remaining
loader data are untouched and expansion to ordinary words is
independent of y. This proves the claim. In particular a
universal evaluator appearing in the dispatcher cannot be treated
as a finite bound on the possible payloads. We bound their
**number in one presentation**, using the further reduction.

## 4. A common pattern for every input

Take finite G in the rest of the main argument. Use the following
finite-cover fact. If finitely many c.e. beta-saturated predicates
cover all closed terms, one holds everywhere. Otherwise choose a
counterexample to each. Have a closed program search for any of
the predicates on its own text and return the associated
counterexample. The search must succeed, contradicting saturation.
Numerical self-reference here can use a template supplied with
its own code, computing the code of the literal application.
No term computes the code of an arbitrary argument. See also
[zero avoidance](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/zero-return.md#2-all-zero-arguments).

Let k be the maximum of ℓ on the image of R in §3. It exists
and is attained. In the m displayed key positions leave k spaces
and prescribe group values in all other positions. Ask only for
positive proofs of those assignments at fⱼ(y), with no demand
on the k spaces. These finitely many c.e. saturated tests cover
every closed y, since at most k letters are unassigned. One
test works everywhere. Multiplying the fixed group terms gives
a single pattern of weights

    a₀, W_{d₁(y)}, a₁, …, W_{dₖ(y)}, aₖ,                                (3)

with fixed aᵢ and closed unary programs dᵢ. Evaluate (3) by
deleting a key when assigned, multiplying its value into the
surrounding group product. This is a weight formula only. The
raw expression in §3 need not simplify in beta before sandwiching.

Two consequences will be useful.

* At **every** argument with ℓ = k all k spaces survive, so
  all the group entries in (1) are exactly the same aᵢ.
  No test for nonassignment has been made.
* A c.e. beta-saturated predicate true at **all** maximum
  arguments holds at **every** argument. Indeed the condition
  ℓ < k is c.e., by getting an assignment in any one space in
  (3), and fails somewhere. Apply the finite-cover fact again.

For example, if R is a retraction then dᵢ(R(y)) = dᵢ(y) for
all closed y. At a maximum argument this follows by equal weights,
since R(R(y)) = R(y). Now use the second consequence. Thus in
this case even slots later deleted have their values recovered
by closed programs from the retracted output.

## 5. What follows for a single fixed point equation

**Image test.** Let R have image D in M consisting of raw words.
If one nontrivial left translation by U(a), accompanied by
arbitrary right translations by units, sends every element back
into D, the image is a singleton. The same holds with the sides
reversed. In fact at positive maximum length, no member of D of
that length can be sent into D by **any** two-sided translation
with a nonidentity factor. Otherwise (2) would have to preserve
both a₀ and aₖ, impossible by group cancellation. At maximum zero
the image lies in the finite set of units, hence is a singleton
by the finite-cover fact on the equality predicates. This refutes
the proposed retraction, including for unbounded proposed lengths.

**Dynamics test.** Take any closed F and suppose for some n ≥ 0
that Fⁿ(θ) is a raw word. Suppose also that on the image of Fⁿ
the following holds, with products as in §1:

    F(Y) = U(a) Y U(d)       for some a,d in G depending on Y.           (4)

There is no effectiveness requirement on the choices. It suffices
to know (4) at the outputs of maximal length. In particular (4)
on all raw words suffices. Then

    Fⁿ⁺²(x) = Fⁿ⁺¹(x)             for every closed x.                     (5)

So the entire periodic set is its fixed set, the image of Fⁿ⁺¹,
and the count is **one or countably infinite**.

Indeed set R = Fⁿ. By §3 all its outputs are raw words. If k = 0
then F(R(y)) is a unit at every y by sandwiching the raw word.
Thus Fⁿ⁺¹ is constant on closed inputs, which implies (5) since
Fⁿ⁺²(y) = Fⁿ⁺¹(F y). If k is positive, any maximum output Y is
sent by (4) to another output of R with the same length. Hence
a = d = 1 by the two end entries. In particular

    F(R(y)) = P R(y) P

at every maximum argument y. This is a c.e. saturated predicate
of y, so it holds everywhere by §4. Applying it also to F(y)
gives (5) by P² = P. This proof includes raw words outside M.
Equation (5) gives the assertion about the image by iterating
around any period, and finite nonempty range of a closed program
is singleton by the same finite-cover argument. There is no
restriction on how a closed solution proves its fixedness.

The test does not require a fixed length for all outputs,
a single choice of a,d, a known time n, or a separately given
retraction. The single visit condition would follow from eventual
entry on every closed input, even without a uniform entry time.

## 6. The visit is equivalent to coverage of all fixed points

In fact the visit condition need not be checked separately when
testing a proposed exhaustion. Use a closed normal Q with Q I
reducing to F and, for any closed normal tag t,

    E = λd q a v w b.q I,      N = λx.x E Q t (x x),
    J(t) = N N.

The following are equivalent for arbitrary closed F. No translation
hypothesis or finite count is needed here.

1. At least one J(t) is a raw word up to beta.
2. Some Fⁿ(z), at a **free** z, is a single word as in §3 with
   z confined to finitely many key labels.
3. Some Fⁿ(θ) is a raw word.
4. Every class in the intersection of the images of all powers
   of F is a raw word.
5. Every closed fixed point of F is a raw word.

For 1 to 2, join J(t) to a finished form and advance to a finished
form again. Track the whole J(t) with successor the last J(t) in

    J(t) → (N E Q t) J(t),             N E Q t →* F.

This is [the call calculation](call-histories.md#2-pieces-and-reversible-proofs).
The root is the only redex of the call. On this finite path choose
n above every generation and read each marked call of generation
s by F^(n−s)(z), starting at zero. At a marked step the two
readings agree by the displayed computation. Other steps just
carry the marks by substitution, including erasure. In a finished
form the only possible occurrences of J(t) are inside W payloads,
by the same inspection as for θ. In particular N has one leading
binder with a variable-headed body, whereas D has at least three
leading binders, and N differs from δ. Thus the reading gives
exactly 2, even if all the marks were erased. Now 2 implies 3,
and 3 gives 2 directly by §3. Property 2 gives 4 by using an
n-step predecessor, 4 gives 5 and 5 gives 1 as J(t) is fixed.

In particular **if all closed fixed points are raw words and
(4) holds on all raw words, the total count is one or countably
infinite**. The hypothesis on (4) cannot simply be restricted to
the fixed points, where it could say only that they belong to M.
The equivalence by itself does not imply (4).

## 7. Failed approach, checks and scope

A first idea was to prove that even for arbitrary inputs the
subgroup fixing an input must be cyclic. Following right operands
gives a well-defined **total** weight for a completed word on
a free b. It gives no preferred first group factor at arbitrary
depths. Already P = U(g) U(g⁻¹) gives every g in a prefix of
a presentation of one and the same element. Nor is peeling an
operator that merely *converts* to a good letter a literal rule
at every reduct. For example (λx.(λu.x) (x x)) v converts to
the empty word on v, but one contraction gives (λu.v) (v v)
with an extra copy in the operator, and the argument is not v.
A comparison of two arbitrary returns to a common reduct need
not supply a common sequence of literal first readings. Freeze
that attempted classification without another invariant.

There really are elements of M not covered by the fixed-word
test. For g different from 1 take any ordinary closed fixed c
of U(g). Then P(c) = c and λb.c belongs to M and is fixed by
left multiplication by U(g). Every raw word needs b, by the
right-operand calculation of §1, so λb.c is not raw. Even a
nonconstant element of M fixed by the same multiplication exists
by [the one-test criterion](centralizer.md#3-one-test), since
each power at free b needs b. It cannot be raw by (2) and
group cancellation. The hypothesis of §6 is substantive.

Temporary Lean 4.33.1 tests from formal/ at the base revision
via `lake env lean --stdin`:

* WordForms.lean, SHA-256
  `cbfc3b9903875cee09a4cd1007f1b37338f41c05e8c8ce02adb2c338f1e3a341`.
  WordForms.test takes any predicate on actual lambda terms
  restored by further reduction after full development. At
  a term convertible to one satisfying it, with marked θ inputs,
  it proves that the variable reading reduces to a filling
  skeleton of a term satisfying the predicate. This checks the
  cofinality argument and lifting through arbitrary parallel
  substitutions. PASS with propext and Quot.sound.
* WordCorners.lean, SHA-256
  `ba7d45f61f3b87e4c24453386b8afbaaf04e91f6917b0ea60e249a22f057114d`.
  WordCorners.noStep checks deletion at arbitrary subsets,
  the maximum-length inference and the contradiction with a
  change to the leading entry. PASS with propext,
  Classical.choice and Quot.sound.

The grammar and its expansion, the free product comparison, the
finite-cover application and the inference about all solutions
are ordinary arguments. The unresolved step for a finite
example by word dynamics is how to change the key labels
themselves, so that the action at maximum length can escape
(4) without introducing extra closed solutions. The general
[fixed count](../../research/problem.md) is open.
