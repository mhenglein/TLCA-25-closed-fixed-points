# Links between compositions

23 December 2026. [#149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149).
Base e47b38e. All terms are finite untyped lambda terms, all equalities beta.

## Question and test

Can one actually make the [collision test](aligned-calls.md) succeed
at a single shift for **all** the tags simultaneously, preserving
the free input through every positive shift, with a fixed solution
losing it? Can every ordinary fixed-point choice also give the same
class? This would remove a possible general argument by separating
ordinary recursive calls on the ground that their operands have
to be genuine iterates. For a finite example one would still have
to control solutions outside those families.

Try a programmable sequence of left and right compositions with a
common operation C. Use F y a = C (y (C a)). First try to defeat
the equations at an index beyond the first one, or erase the open
input during an unfinished computation of an instruction. Test the
arbitrary-index equations and the invariant for all reduction orders
in temporary Lean. If the identifications hold, check for extra
solutions, including constant abstractions and solutions dependent
on the input through a divergent subterm.

## 1. Result

There are closed U and F with the following simultaneous properties.
Use I = λx.x and Ω = (λx.x x)(λx.x x). Let b be free. Put

    B = λa z.U z               F = λy a.B a (y (U a))
    D = λr d a.B a (r r d (U a))         V(t) = D D t.

* U (U b) = U b, and F (F y) = F y at a free y. Every U b reduct
  ends in b on following the right child at applications. There
  is no abstraction reduct, even for U w with w arbitrary.
* For **every** closed t, V(t) = U. Every closed Y with Y w
  periodic under w at **both** w = Ω and w = Ω Ω gives Y F = U.
  These include all fixed-point combinators, even when the law is
  known only at closed arguments. The return times at the two
  tests need not agree. There is no restriction on the spelling of Y.
* In a reduct of U b the operator V(t) really occurs up to forward
  reduction, applied to a reduct of U b. Replacing just that
  application by a closed term removes all b. This holds for
  **each** tag, and likewise for each Y F above.
* All closed solutions are F y for closed y. There are disjoint
  copies of the entire closed beta quotient among the solutions
  independent of their argument and among those needing it, both
  disjoint from the common class U. The maps of the quotient into
  these families are themselves closed programs. The body of every
  solution after its first binder has no abstraction reduct.

This answers the question at the end of [Aligned calls](aligned-calls.md)
positively, for its second family. The count here is infinite.

## 2. A programmable equation for unary compositions

Composition notation in this section abbreviates application at an
arbitrary **free** last argument. For instance C P C = C Q C means
C (P (C b)) = C (Q (C b)). The letters can be lambda terms. This
notation makes no inference from agreement at closed arguments.

For a sequence of instructions Pᵢ,Qᵢ, use

    Cᵢ = Lᵢ Rᵢ          Lᵢ = Cᵢ₊₁ Qᵢ Lᵢ          Rᵢ = Rᵢ Pᵢ Cᵢ₊₁.

Take C = C₀. These give Cᵢ = Cᵢ Pᵢ Cᵢ₊₁ = Cᵢ₊₁ Qᵢ Cᵢ. In fact

    C = C Pᵢ Cᵢ₊₁ = Cᵢ₊₁ Qᵢ C                                        (1)

for every i. To get the step, write C ending in Cᵢ using the
preceding right expansion, then expand that Cᵢ on the right.
For the other direction start with C beginning in Cᵢ and expand
it on the left. Consequently

    C Pᵢ C = C Pᵢ Cᵢ₊₁ Qᵢ C = C Qᵢ C.                                 (2)

The expansion of Lᵢ need not cancel a prefix on Rᵢ or conversely.
On the left copy of C one can make all the right expansions
without touching the right copy, and conversely. This is useful
even for sequences defined using C itself.

Here use all Pᵢ = I and omit them literally from Rᵢ. Include C
among the Qᵢ. Thus C³ = C², where exponents mean composition.
Returning to ordinary application notation, put U = λz.C (C z).
We have

    U (U z) = U z,       U (Qᵢ (U z)) = U z.                             (3)

For the second identity first use (2) inside the outermost C and
then C³ = C² twice. In particular with a fresh a,

    F Qᵢ = λa.U (Qᵢ (U a)) = λa.U a = U.                               (4)

The last step uses the literal abstraction defining U. No eta is
needed. The two applications of U in F give F (F y) = F y by (3).

## 3. Finite implementation

Call Y eligible if it passes the two periodicity tests of §1. Let
A enumerate eligible Y with repetition and E enumerate all closed
terms, using Church numerals. Such terms exist by enumerating
finite syntax and finite conversion proofs, with a default ordinary
fixed-point combinator for failed checks, and interpreting the
resulting closed syntax. See also the
[earlier enumerators](all-shift-choices.md#an-infinite-sequence-inside-a-shift).
A term convertible to an eligible Y is eligible.

At the index i let m compute its quotient by three. According to
the remainder 0,1,2 select one of

    C,              D D (E m),              (A m) F.                     (5)

Here and below the notation m in (5) denotes the program for the
quotient applied to i. Use a selector that performs this choice
by weak head steps leaving the selected expression unchanged.
For i = sⁿ o with o,s the usual Church zero and successor, apply

    i (λh x y z.h y z x) (λx y z.x)

to the three alternatives. The head steps make n rotations. No
property of the weak head evaluation of E or A is required.

Here is the simultaneous recursion explicitly. Use three distinct
ternary projections c,l,r in that order. Write Q(d,i) for the
selector in (5), expanding all the templates for F,B,U,D there with
d d o c in place of C. Use fresh binders throughout. Put

    W = λd i j.j (λv.d d i l (d d i r v))
                 (λv.d d (s i) c (Q(d,i) (d d i l v)))
                 (λv.d d i r (d d (s i) c v)).

Then Cₙ,Lₙ,Rₙ are W W (sⁿ o) applied to c,l,r respectively,
Qₙ is Q(W,sⁿ o), and C really is W W o c. Each applied letter
takes finitely many weak head steps, leaving its operand last,
then consumes that operand to give its defining word of §2 on the
same input. In particular (1) on the left of the word can be
implemented by forward steps. The identity C = Cᵢ₊₁ Qᵢ C means
conversion. A precise forward assertion is given in §5.

## 4. All the indicated choices agree

The D D t terms unfold to the first binder of F (V(t)), so are
fixed. They all occur up to conversion in (5). By (4) they give U.

For the other terms, allow an expression p with just f available
free. Require p[w/f] periodic under w for the same two tests.
The [peeling result](../../formal/FrontierResearch/ClosedChoices/Peel.lean)
says that p reaches f p' by weak head steps with p' satisfying
the same requirement. In particular the initial expression Y f
has this property for every eligible Y. The result uses periodicity
separately at each input. A head path remains a head path after
substitution for f. Thus

    p[F/f] →* F (p'[F/f]).

The closed term λf.p' is eligible and occurs in A up to conversion.
So p'[F/f] occurs in (5), and (4) gives p[F/f] = U. In particular
Y F = U. Applying (4) just to Y F itself would not suffice, since
we did not assume Y F fixed.

## 5. Forward sites

Start from U b and expose the outer C in C (C b). At level i
expand the leading Cᵢ to Lᵢ Rᵢ and then Lᵢ to its word. The new
leading Cᵢ₊₁ has operand

    Qᵢ (Lᵢ (Rᵢ w))

where w was the operand of the leading Cᵢ. The subterm Lᵢ (Rᵢ w)
is itself a reduct of U b, by the very same path up to the last
expansion of Lᵢ. Continue at the new leading letter to reach any
desired index. Use confluence to advance Qᵢ to a common reduct with
the specified V(t) or Y F. The operand is untouched and all b
are inside this one application. Replacing it by a closed term
leaves a closed expression, with no further shifts required.

## 6. Every possible reduction order

For any expression w, follow the right child of applications in
**any** reduct of U w. One reaches a reduct of w in finitely many
such steps. Moreover U w cannot reduce to an abstraction.

Here are the details. Start with finite words of the following
letters applied to w, including the empty word w.

* Cᵢ,Lᵢ,Rᵢ, Qᵢ and U.
* D D t for any closed t.
* p[F/f] for every p satisfying the two tests in §4.

At a nonempty word there is a deterministic finite sequence of
weak head steps to another nonempty word. At all stops before the
end of that sequence the whole term is an application with a word
on w as last operand. In particular no reduction of w is part of
these weak head steps. To check the assertion for a last operand u,

* The first three letters have the paths in §3. For U u the
  contractum is C (C u). For Qᵢ u first select the instruction.
  (A m) F is an allowed last kind of letter by eligibility of A m.
* D D t u goes to B u (D D t (U u)). The new last operand is a
  word. Applying B to the first argument and then the second
  yields U (D D t (U u)).
* For the last kind of letter first use §4 on the operator. During
  these steps the operand u is still last. Then F (p'[F/f]) u
  goes to B u (p'[F/f] (U u)), and the same check applies.

Each block has positive length. So every finite weak head prefix
from a nonempty word ends with a word as last operand. Now
[factor](../../formal/FrontierResearch/WeakHead.lean#L284)
a reduction to its **specified** endpoint into weak head steps
and internal reductions. The endpoint must be an application,
whose right child is a reduct of a word on w. Apply induction
on the size of the endpoint to that strictly smaller term.
For the empty word there is nothing to show. This proves both
assertions, also when w itself has no weak head normal form.

In particular U is injective on abstraction classes. In any join
of U w and U v with both inputs literal abstractions, the first
nonapplication on the right path is a reduct of both inputs.
Likewise every reduct of U b has b at the end of this path and
every positive iterate needs b by (3). These statements make no
claim of injectivity on unrestricted inputs.

## 7. Exact count and limits

Idempotence of F gives both inclusions for its range description.
For any closed t put

    X(t) = λa.U (λv.t),                Z(t) = λa.U (λv.v t (U a)).

Substitution into F and (3) show fixedness. Comparing after a free
argument and using injectivity on abstractions recovers t in both
families, by comparing the bodies at the rigid head v for Z. The
first family loses the argument, the second needs it by §6. Both
differ from U, whose corresponding right path ends in a free
variable, whereas these paths end in abstractions. Thus these are
two disjoint closed injections as asserted. All solutions have an
abstraction representative whose body cannot reach an abstraction
by §6. A second such binder at any other representative would
persist to a common reduct. In particular the extra solutions
require no difference in the number of observable leading binders.

This also gives the other hypotheses of the collision test.
Take X = X(I), with closed body U (λv.I). No positive F power
on a variable can have a closed reduct, since otherwise all fixed
solutions would agree. The simultaneous identifications, including
the actual forward sites, leave infinitely many fixed solutions.
This example cannot give a finite count greater than one.

## Checks and next question

From formal/ at base e47b38e, Lean 4.33.1, lake env lean --stdin,
external input Composition.lean, SHA-256
5f4f3a968c433f6380242a3df82769537bf4cce93617967fb6ba778ce7f12516.
Words.read checks (3) for endomaps satisfying the two absorption
equations at Pᵢ = I. One may take endomaps of classes of open
terms. Words.preserve proves the right path result for any family
satisfying the specified weak head prefix condition, using exact
factorization for the project's beta reduction. The first uses no
axioms and the second uses propext and Quot.sound. For §4 see the
[earlier test](all-shift-choices.md) of EligibleShift.first. The
implementation, verification of the prefix hypotheses and count
are ordinary arguments, without independent review.

Can (2) impose a multiplication on a closed retract with only two
idempotents? With ordinary composition on the whole image of F this
fails already at X(t), which gives infinitely many idempotents. A
smaller domain would need its own proof that it is a retract and
that every element is covered. The
[unrestricted question](../../research/problem.md) stays open.
