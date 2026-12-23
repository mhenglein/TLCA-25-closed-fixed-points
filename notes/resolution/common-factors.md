# A shared result gives comparable arguments

23 December 2026. [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150)
and [#149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149).
Base c819395. All terms are finite untyped lambda terms modulo beta.

## Question and test

[State products](state-products.md) rules out a monoid with finitely
many idempotents above one for particular programs that keep a
designated argument at the end of applications. Can we remove the
path test, bounds on copying and the assumed program shape? For
functions composing at an actual free input, an absorber gives a
common result. Try to compare two right factors of this result
directly. A first objection is a meeting in which different copies
have opposite nesting orders. Check whether a **single** meeting
still yields a complete replacement of one factor. Test the crossing
case for open zero fillings and the comparison of the two sets of
copies in temporary Lean. Then try a constant absorber, an identity
that can return a binder and multiplications with only closed laws.
The last case would not automatically give composition equations
at free inputs.

## 1. The conclusion

Consider a closed program R on terms, whose image on closed beta
classes is a monoid of abstractions under actual composition

    f ∘ g = λb.f (g b).

Use a free b. A zero in the reduction sense is a term with no
abstraction reduct. An absorber in a monoid is denoted by z.
These notions are different.

**Theorem.** If even one image member m has m b a zero, and R
is a retraction, the monoid has either one idempotent or
infinitely many. This requires neither commutativity nor a
bound on the number of copies of an argument. An equivalent test
is that the identity e of the monoid has e b a zero, since
e (m b) = m b. In particular any proposed example with a finite
number of idempotents above one under composition has **every**
member reaching at least two binders. The identity can be a
proper retraction of the states.

The key new point concerns a **nonconstant** absorber. Even without
a return R(R t) = R t, an image as above with one zero result at b
and a nonconstant absorber must be a singleton. The proof uses
a more general comparison of open terms that needs no program
for the image.

## 2. Right factors of an open expression

Write P ≤ Q for expressions in b alone if Q = L P at the free b
for some closed L. Equivalently Q is a one-variable expression
with P substituted for its variable. This includes the identity
context and permits copying or discarding. Use ordinary beta for
all equalities. There is no assumption of a closed realizer
uniform in the data.

**Comparison.** Suppose P,Q are zeros and

    A P = E = B Q

at free b with closed A,B, where E needs b, i.e. no reduct omits
it. Then P ≤ Q or Q ≤ P. In fact if the two factors are
incomparable, every common result loses b.

Take a common reduct of all three expressions. In the first history
mark the supplied P as a whole. Each reduct is built of local
variables, applications, binders and disjoint marked reducts of P.
There are no other occurrences of b. A step inside a mark advances
that copy. No mark can supply an abstraction, so an external step
just transports marks, possibly dropping or copying them. Binders
created around a mark cannot bind into it. Make the same argument
for Q in the other history.

Take any occurrence of b. There must be one, and it lies in marks
from both histories. They are nested, allowing equality. Suppose
the P mark contains the Q mark. Then **all** occurrences of b
within that P mark are covered by Q marks lying inside it. In
fact a Q mark strictly enclosing it would overlap the already
chosen Q mark in its own history. Replace all those internal
Q marks by a single new variable, using it at each site. This
gives a context recovering P from Q, since none of the marks had
other free variables and all remaining b were covered. If the
other mark contains the first one, reverse the roles. Mixed
nesting across different copies does not obstruct the proof.
A detached copy of P or Q has no free local variables even when
the full meeting is under binders.

Two immediate extensions are useful.

* If the result loses b the constant context is a common result
  for every pair. If a factor can supply an abstraction, take
  P = λk.k b I and Q = λk.k b K for distinct normal I,K with
  the first projection recovering b. These particular terms
  are mutually recoverable. For actual **incomparability** use
  P = λk.k (Ω b) (Ω I b) and Q = λk.k (Ω b) (Ω K b)
  with I = λx.x and K = λx y.x. They share the nonconstant
  result Ω b. Any context recovering Ω K b from P would, in a
  join, have to cover b by a reduct of Ω b or Ω I b. Their
  occurrences as subterms of Ω K b are impossible by inspection
  of the rigid syntax. The same argument applies in reverse.
  In particular one cannot always compare fields by choosing a
  single common observation of them.
* Every family of zero right factors of a result needing b is
  totally preordered by ≤. For a finite family a greatest one is
  itself a common result needing b, since each factor can be used
  to compute it. No such claim for arbitrary infinite chains is
  needed.

## 3. From arbitrary right factors to an image

Let R be any closed program. Suppose that for each pair of closed
inputs i,j there exist closed L,M and an expression needing b with

    L (R i b) = M (R j b) = E(b).

L,M,E may all depend on the pair. Assume R t b is a zero for
some closed t. Then for **every** i,j one has

    R i b ≤ R j b.                                                       (1)

Here both directions follow by symmetry of the quantification.
First, R x b is a zero at free x by substituting t. Consequently
R i b is a zero for any closed zero i. Substituting it for x
creates no contraction at the boundary, so a binder on the filled
side would imply one on the open side. Section 2 proves the
disjunction of the two orderings at any two closed zeros.

For completeness here is the quantifier change. If (1) fails
choose a counterexample u,v. Two closed waiting programs i,j
jointly search for a proof of either ordering at their actual
texts. These searches enumerate finite contexts and beta proofs
with b free. On a first proof of the displayed direction let i,j
return u,v respectively. On a first proof of the reverse let
them return v,u. Break ties identically. Either event contradicts
the chosen failure, by substitution of equals. If the search
never succeeds, both waits are zeros. The disjunction just proved
makes this impossible too. This is the ordinary
[finite choice construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/closed-associativity.md#2-two-ways-of-choosing-comparisons)
with two indices. One can implement the waits by a numerical
fixed point for the pair of codes, running the same deterministic
search with a separate final projection. On nontermination the
head search never supplies a binder. No decision procedure for
being a zero is used.

If the image is a monoid of abstractions with a nonconstant
absorber z, then z b needs b and we can use L = M = z.
By (1) write e b = H (z b). Substitute z b for b. Then

    z b = e (z b) = H (z (z b)) = H (z b) = e b.

Abstraction gives z = e, since both have abstraction reducts.
Every member is then the same. In fact only a **left** absorber
is needed here. If e = z is a left absorber and a left identity,
the image is a singleton.

For a **commutative** image there is an alternative comparison.
At any two closed zeros i,j either the product of R i and R j
loses its argument, or §2 applies using that product. Each of the
three alternatives is computably enumerable. The same finite
choice proof gives one alternative at all pairs. The first is
impossible if e b needs b, by the pair e,e. Thus (1) holds even
without a specified absorber. Any idempotent h then satisfies
e b = H (h b), giving h b = e b on substitution as above, this
time using only h² = h. If e b loses b, the whole image is a
singleton by the left identity law. Thus in this commutative
case the conclusion is a **unique** idempotent, regardless of
the original count and without a retraction hypothesis.

## 4. Constant absorber

Now let R be a retraction and suppose there are finitely many
idempotents above one. There is an absorber z by
[State products §1](state-products.md#1-two-preliminary-obstructions).
The closed program

    G t = R(t ∘ t)

has exactly those idempotents as its fixed classes. This uses
closure under composition and only the closed retraction law.
Assume m b is a zero for some m in the image. Then e b is a
zero. By §3, z must be a constant abstraction, say λb.c. Since
e and z are fixed by G, [C004](../../research/claims/C004.md)
implies c is a zero. Otherwise z would show two leading binders
and e would not.

Apply [When a finite fixed set must forget arguments §§1,6](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/erasing-arguments.md)
to G with the single template T(x) = λb.x omitting the input.
Here is the hypothesis check. G(T(c)) = T(c) with c a closed
zero. Reducing to a join, track c on the input side. It cannot
provide the outer binder. Restoring a fresh name at its residuals
in the body cannot introduce b since the target body omits b.
Thus G(T(x)) = T(H(x)) openly, as required. The argument erasure
test says that either the fixed count is infinite or a power of
G on a fresh variable already has a reduct of that template.
The latter would put every fixed class, in particular e, in the
constant abstractions. A constant left identity forces every
member to equal that identity. Both outcomes contradict the
assumption. This proves §1.

## 5. Status and limits

From formal/ at base c819395, Lean 4.33.1, lake env lean --stdin,
external input Comparable.lean, SHA-256
2b00209c1356edb840b933d185fe3ce5fb74e0f02cc88f57ce20c3475d944b6f.
ComparableCuts.comparable proves §2 for the project's lambda
terms with Unit as the set of free names. Factor P E is existence
of a one-variable context giving E on P by beta. Clear says the
indicated free name is absent. Span allows arbitrary application,
binders and marked reducts of a lifted expression, with no free
occurrences of the name elsewhere. The check includes preservation
of Span by arbitrary reduction for zero inputs, composition under
binders and the conversion from a detached cover to a context.
Axioms reported were propext, choice and Quot.sound. Sections 3
and 4 and the examples are ordinary arguments, without independent
review. The retraction argument uses the earlier ordinary
argument erasure theorem.

This rules out a finite count above one from any such monoid
acting by composition with even one member having no second
binder. The comparison does not automatically apply to a monoid
given by a binary program associative on closed terms. Its regular
action at a free operand would require a further law. Nor does
an arbitrary family of fixed points supply a retraction. Can a
nontrivial example escape through the extra binders of all the
state functions, in particular by choosing between several
arguments to recover the same nonconstant result?
