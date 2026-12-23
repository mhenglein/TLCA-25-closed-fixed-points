# A shared left inverse for all maps fixing two points

23 December 2026. #149. Base 2216d6a. All equations use pure beta on
finite untyped terms. A zero is a term with no abstraction reduct.

## Target and test

Given distinct closed beta classes a and b, can we find a single closed
idempotent P that keeps a and b distinct, such that **every** closed
program H fixing both has P H P = P? Composition acts on the last
argument, even when it is a free name. This tests whether the
[simultaneous equations](simultaneous-idempotents.md) can retain an
infinite range of closed values for this entire collection. The
earlier construction was allowed to collapse all closed inputs.

First require cancellation inside the particular common reduct of
two observed programs in [Binder return §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/binder-return.md#1-separating-two-classes).
Then use different guards on the two sides of the inserted program
in [Links](composition-links.md). Check for a premature meeting of a
partially applied recursive call with a guard and for a meeting at
the last operand, including divergent inputs. Use temporary Lean
on the descent at an arbitrary common reduct. If successful, test
whether an actual fixed point can be forced into the common image.
For a dichotomy it will not suffice to recover an input after applying
any positive number of copies of F.

## 1. Statement

In fact let A be any **finite** set of at least two distinct closed
classes. Let M consist of all closed programs fixing **at least two**
members of A, possibly different ones from program to program.
Let F fix all of A. There are closed abstractions Pᵢ for all integer
times i, given by a computable sequence after finite choices, and
a single closed tag program J, with these properties.

1. For all i,j and H in M, at a **free** last argument z,

       F (Pᵢ z) = Pᵢ₊₁ z,          Pᵢ (H (Pⱼ z)) = Pᵢ z.                (1)

   In particular Pᵢ is an idempotent. Every H after Pⱼ is an
   idempotent as an operation. Any two of the operations so
   obtained compose to the first, with the outer operation first.
   Indeed the middle Pᵢ H Pⱼ can be contracted by (1).

2. Each Pᵢ is injective on the tagged disjoint union of A and **all**
   closed beta classes. Use the actual representatives of A for
   the first part and J u for the second. In particular Pᵢ(J u)
   and Pⱼ(J v) can agree after any two observations H,G in M only
   if u = v. The two observations need not fix a common member.
   This last assertion follows by applying P₀ and using (1) twice.
3. No H(Pᵢ x) belongs to A, even with x an arbitrary closed input.
   If some closed d never repeats under F, we can in addition
   require that Pᵢ x and Pⱼ y never agree for distinct times,
   for **any** closed x and y.

The assertions also work with negative times arbitrarily far back.
For example F maps the image of Pᵢ bijectively to the image of
Pᵢ₊₁ and Pᵢ is its inverse there. The same Pᵢ also reads the value
back at any other time, even after any observation in M. The
availability of inverse programs here concerns these images, not
arbitrary closed inputs of F.

## 2. A strict reading at a wait

Use the [waiting syntax and response](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/binder-return.md#1-separating-two-classes)
for A. Here is the part needed. At a waiting term t search for
open certificates in two fresh variables y,z,

    B y t = L(y u),                  B t z = R(z v),                  (2)

with L a = a, R b = b for different members of A, in a specified
orientation for each unordered pair. The other data are arbitrary
closed terms. There is no inequality test on u and v. There is
a possible reply on obtaining any such proof which would contradict
a ≠ b. Thus **if** this search is in force with that reply, it
cannot succeed. We recall the reason.

Write K x = λr.x with r fresh, I for identity, point for the usual
literal self-application fixed-point combinator and
μ(P,R,Q) = point(λw.P(R(Q w))). Choose the orientation and a
procedure which given R and a proof of R b = b produces P,Q fixing
a with μ(P,R,Q) different from a. Start in either order. If for
every such R there is Q fixing a and giving μ(I,R,Q) = b, use
search and P = I. Otherwise retain a single counterexample R₀ and
reverse the orientation. For S fixing the original a, use
μ(R₀,S,I) = μ(I,R₀,S) different from the original b. This requires
only finitely many nonuniform decisions and constants. In (2)
the impossible reply is

    t = K(Q w),          w = point(λx.P(B (K a) (K(Q x)))).

Unfolding w and using the first equation gives w = a. Now t = K a.
Substitute in the first position of B **under** the binder defining
w and use the second equation openly to get w = μ(P,R,Q).

Suppose therefore the search is in force and t waits permanently.
For **any given common reduct V** of L(t u), R(t v), with L,R
as above in either order, a strict subterm of V is a common reduct
of u,v, up to lifting closed syntax under binders. This is stronger
than just cancellation when u and v are known different.

Indeed mark only the two displayed occurrences of t and follow
their two histories separately. Every surviving mark is a reduct
of a closed zero in operator position with a whole operand reduced
from u or v. This application cannot contract. If two marks coincide
at V we are done. Otherwise advance the outermost marks in V to
a common late stage, using cofinality of the waiting path. No new
coincidence can occur. An inner mark inside an outer mark would
have to retain its parent application too, **even if this parent
were the whole outer mark**. Thus it could never itself rise to
the root of the outer mark. A surviving strictly inner mark is also
impossible since no proper subterm of a stage is a closed zero.
Disjoint outer positions stay disjoint. The remaining two groups
now give (2) by replacing one group by y and one by z, replaying
each side with the other group's stages restored from t. This
contradiction proves the strict reading. In particular if L is
in M, then L(t u) cannot be any a in A. Take as the other observer
the constant at a, fixing a, and give it an arbitrary operand v
different from u. On the first side choose a fixed member other
than a. The same reading proves injectivity for two observers in
M, by choosing different fixed members.

## 3. Words and a boundary

Let Z = Ω = (λx.x x)(λx.x x). Use the equations of
[Links §§2-3](composition-links.md#2-a-programmable-equation-for-unary-compositions)
at the free last argument, with all right insertions empty:

    Cᵢ = Lᵢ Rᵢ        Lᵢ = Cᵢ₊₁ Qᵢ Lᵢ        Rᵢ = Rᵢ Cᵢ₊₁.

Here and only in these products juxtaposition means composition.
Use Q₀ = C₀, and put C = C₀, D = C C. As there,

    C C = C Qᵢ C,        C³ = C²,        D Qᵢ D = D.                    (3)

Indeed C = C Cᵢ₊₁ = Cᵢ₊₁ Qᵢ C by successively expanding at the
right and at the left. Thus C C = C Cᵢ₊₁ Qᵢ C = C Qᵢ C.
The self instruction gives the second identity and then the third
by composing on both sides. All this is independent of the other
instructions.

For a first construction, take the t of §2 on its single permanent
wait and use a computable list H₀,H₁,… covering M, with identity as
default for a failed proof. M is c.e. by finite proofs for pairs
from A. Give Qᵢ₊₁ the form

    λv.Z (Hᵢ (t v)).                                                    (4)

The program for Hᵢ can stay unevaluated. In actual syntax select
the alternative **before** acting on v, as in Links. By (3) the
single operation P = t D Z satisfies P H P = P for every H in M.
In fact

    P H P = t D (Z H t) D Z = t D Z.

Here t can be a zero. The two guards in (4) have different jobs.
We prove the separation argument also for the finite prefixes
used below. Allow a stream of instructions whose active portion is
a finite prefix of (4), with any observers from M. Inactive
selectors will not reach a binder and will not be beta-equal to Z.

For arbitrary closed s, take words on s obtained by starting with
Z s, then prefixing any finite number of Cᵢ,Lᵢ,Rᵢ,Qᵢ. Use the
literal programs in the recursive equations. At **every weak
head stop** of a word there is an application of one of three forms:

* m w with m not beta-equal to Z and w another word on s,
* Z s,
* Z (H (t w)) with H in M and w a word on s.

For the first form, the operator of a letter before it acts on
its last input has a binder reduct, except for a stuck selector.
After it acts, the three program equations give another word, or
an active instruction gives the third form. A stuck selector also
satisfies the first condition, as will be checked in §4. Every
nonempty block of head supply takes a positive number of steps.
At the two Z forms further head steps leave the term unchanged.
In particular no word has an abstraction reduct.

Call s safe here if it cannot equal H(t w) for any H in M and
any such word, even on a different input. Members of A are safe
by §2. All L(t u) for L in M and u a literal abstraction are also
safe. Otherwise §2 would identify u with a word, which cannot
reach an abstraction.

A common reduct of words on safe s and s′ implies s = s′. Use
induction on its number of nodes. Factor both paths to **this**
endpoint by [weak head factorization](../../formal/FrontierResearch/WeakHead.lean).
The first type of stop can only meet the first, by comparison of
the operators. Then use induction on the last operand. The second
against the second already gives the result. The second against
the third contradicts safety. For two thirds apply the strict
reading of §2 at their common last operand, giving a strictly
smaller common reduct of words on the two inputs. Use induction.
This explains the need for the strict version.

Thus P keeps a and b distinct, indeed preserves all of A and a
disjoint copy of the closed quotient in the sense of §1(2).
Use J u = t (λr.u), r fresh. Cancel the outer t by §2, apply the
word result to D (Z s) and use §2 again on the labels. Nothing
here forces a member of A into the image of P.

## 4. A single projection across all times

Use a computable sequence of waiting programs t₀,t₁,… . At index k
the ordinary return will be

    tₖ = λx.F (tₖ₊₁ x).                                                   (5)

Fix a computable sequence of pairs (Hᵢ,kᵢ) covering M times the
natural numbers, with kᵢ ≤ i. Use a stream for the positive
instructions, starting at i = 0. Supply its next cell i only
after the first i slots (indices strictly below i) have all
made the ordinary return. The cell contains

    λv.Z (Hᵢ (tₖᵢ v))

and the remaining stream. Thus in the event of a **first** permanent
wait at j, the cells through j inclusive are available and no
later ones are. This order of presentation will be important.

Here are implementation details to remove a potential circularity.
Use the waiting construction of §2 on numerical indices of two kinds,
for (5) and for the stream cells. A successful cell program returns
the **text** of the Church pair of its instruction and the next
cell program. The finite text of every waiting term at every
numerical index is obtained without executing the program there.
Waiting to see i ordinary returns is an effective partial operation
on their numerical simulations. Use program recursion with the
one simulator producing the terms at its own index, as in Binder
return. The tests below can build the actual text of the operator
and every input to the declared comparison. They check finite
proofs, without needing prior knowledge of the answers at the slots.

In the W of Links §3 take the zeroth instruction to be d d o c,
where o is the initial counter and d the self argument. For a
positive counter selecting instruction i+1, the selector takes
the head after i tails of the stream. Church pairs act on the two
binary projections. Use Church counters with zero test and
predecessor, or the syntactic successor with a case distinction.
For specificity, the counter at i may be the Scott numeral
o = λa b.a, s(n) = λa b.b n. A self-application computing the
selector on stream U and index i uses

    E = λe n u.n (u K) (λl.e e l (u K′)),      K = λx y.x,   K′ = λx y.y.

At counter n in W use n (d d o c) (λl.E E l U) as Q(d,n).
This keeps the last operand in place until selection.

At a first permanent wait j replace the stream in the **finite
text** of W, by beta equality, by its literal first j+1 cells and
the waiting cell for j+1. In each active body replace tₖᵢ v by
F^(j−kᵢ)(tⱼ v), using (5) for earlier slots **under the binder**.
Consequently the finite prefix has the exact shape of (4) with
t = tⱼ and observers Hᵢ following F^(j−kᵢ), still in M. This
replacement is before any word comparisons. One must not assume
that a late evaluation of a supplied program can be treated as
a literal application inside a given common reduct.

Every inactive selector is convertible to the waiting cell at
j+1 applied to zero or more copies of K′ and finally K. This
term has no abstraction reduct, and cannot equal Z since its
final application persists with a zero operator, whereas Z has
only itself as reduct and its operator is an abstraction. Every
head prefix at such a selector is therefore different from Z.
This proves the remaining condition on weak head stops in §3.

Define D from this one stream as in (3). For i ≥ 0 take

    P₋ᵢ = λz.tᵢ (D (Z z)),         J = λu.t₀ (λr.u).

Use Pᵢ = λz.Fⁱ(P₀ z) for positive i. Until we prove (5)
everywhere these are just definitions of finite syntax.

### The trials

Use a schedule covering these tests of actual finite proofs. Place
a test on tᵢ or P₋ᵢ at an index j ≥ i, with both inequalities in
the case of two indices. There is no bound required on the syntax
inside the arbitrary closed terms occurring in a trial.

* Test H(tᵢ x) = a with H in M and a in A.
* Test P₀ s = P₀ s′ for labels in §1(2). For two different
  supplied members of A or one member and one J label, this
  would be a collision. For J u and J v it only counts as a
  collision if u and v are different. Do not decide this.
* If d as in §1 is given, also test Fʳ(t₀ x) = Fˢ(t₀ y) for
  distinct nonnegative r,s with any closed x,y.

On an invalid proof give the ordinary return (5). For a valid
proof in the first two tests run the search (2) at tⱼ with its
impossible reply, in parallel, in the two-J case only, with a
search for a proof u = v giving the ordinary return. The search
(2) is over all its data. It need not use the syntax of the
tested proof. For a valid third test return K d.

Suppose j is the first slot not making the ordinary return.
It cannot be the third test, since then t₀ maps every input to
Fʲ d by the earlier returns. The test would give a repetition of
d. The impossible reply is ruled out by §2. Hence this is a
permanent wait, with (2) excluded at tⱼ. For the first test use
H following F^(j−i) and the last paragraph of §2. For the second,
t₀ x = Fʲ(tⱼ x) holds even at a free x. Replace the finite stream
prefix in W as above. Cancel the outer observer Fʲ at tⱼ by §2.
For the remaining words D (Z s) and D (Z s′) apply §3, using as
J labels their equivalent spellings Fʲ(tⱼ (λr.u)). All are safe,
and members of A are disjoint from all the J labels by §2. Two
equal J labels give u = v by §2 and binder cancellation. The
ordinary reply would then have been made. This exhausts the tests.

Consequently all slots give (5). Every cell is eventually supplied.
The first equality of (1) follows immediately. For j ≤ 0,
H after t₋ⱼ occurs with the two guards as an instruction. For j
positive use H after Fʲ with t₀. In either case apply (3) as in
§3 to get the second equality of (1), with the outer time
arbitrary. The tests prove the required separation at P₀ and
avoidance at all times. Apply P₀ to compare any two observed
outputs. A meeting of outputs at distinct times advances to
one covered by the third test, after adding enough copies of F
to move both times to nonnegative indices. This proves §1.

## 5. Checks and limit

From formal/ on 2216d6a, Lean 4.33.1, lake env lean --stdin with
external HistoryR.lean, SHA-256
1b4558e93d662ef1b9b8357efeb35147267028b2822e37c839aedfb009496c45.
SharedR.small and SharedR.safeLabel verify the descent and the
abstraction case of safety on closed lambda syntax, given the
weak head stop condition and the strict reading. Both report
propext and Quot.sound. The first test used an operator reaching
an abstraction in the first kind of stop. The checked version
requires only disequality with Z, to allow inactive selectors.
The strict reading, program construction, weak head conditions
and identities are ordinary arguments without independent review.

If A exhausts the fixed classes of F, **all** these images avoid
fixed points, even after any observation in M. In particular
one cannot infer F(Pᵢ z) = Pᵢ z from Pᵢ(F(Pᵢ z)) = Pᵢ z.
The advantage over the complete histories alone is having one
closed projection back onto a single time, simultaneously for
all choices of time, all the observations and all closed inputs.
Can the projection be used to force even one return in the
absence of an assumption that all trajectories eventually repeat?
The unrestricted count remains open.
