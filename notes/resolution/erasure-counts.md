# Exact counts when testing loss of a free name

23 December 2026. #149 and #150. Draft base 8d03726.

## Question and test

For two closed terms, compare whether they can lose a designated
free name in **every** term context, allowing binders and arbitrary
divergent arguments. How many different answers can occur among
all the genuine beta fixed points of a single operator? Does the
test become faithful in the presence of the leastness results
from [Several tests](multiple-arrows.md) and agreement of all
ordinary fixed-point choices? This is a test of a proposed method
of counting. The [full question](../../research/problem.md) uses
beta itself.

First check a free web on one recursive token. An incorrect
assignment of truth at a binder could make this test fail already
on a term that just returns its argument. Check the realization
argument in temporary Lean. Then try the
[simultaneous construction](simultaneous-idempotents.md) on the
square equation below an idempotent. Verify the total count for
the test on arbitrary solutions, exhibit actual beta solutions
and look for a failure in webs with additional cycles.

## 1. Result

Use X ≃ Y for agreement in all the tests above. Explicitly for
every expression C with a hole for a closed term, and every name
b, C[X] has a reduct without free b exactly when C[Y] does.
Allow any other free names in C. By confluence the test respects
beta. Context composition shows that ≃ is a congruence on closed
terms. Several holes can be treated one at a time.

For every positive m there is an operator with **exactly m**
classes of beta fixed points modulo ≃. Even if asking instead for
closed X with F X ≃ X, one gets exactly those classes. For m > 1
the actual beta count in these examples is countably infinite.
The identity realizes countably many classes also for ≃, by
testing distinct Church selectors on arguments including a fresh
variable. This exhausts the possibilities for this test by
countability and ordinary self-application.

For m = 2 there is one operator G for which, in addition,

* all beta fixed points agree by **beta** at every closed argument,
  with the same result even at different arguments,
* all ordinary fixed-point choices on G return one and the same
  beta class, even under the two weaker periodicity tests below,
* all beta solutions agree as elements of the stable models
  specified below,
* in every multiple-arrow model of [Several tests §2](multiple-arrows.md#2-models)
  there are a least and a greatest closed fixed interpretation,
  given by the same two terms throughout. In the free models of §2
  these exhaust the closed fixed interpretations.

There are infinitely many closed fixed interpretations in a
**single** graph model with other cycles, as shown
[separately](erasure-cycle.md). The previous point makes no
finiteness assertion in these models.

## 2. A truth token

Use the semantics of Several tests. First use a core consisting
of one or more distinct tokens θᵢ with exactly one clause each,

    θᵢ = [{θᵢ}]θᵢ.

All sets are legal. One may add atoms. Complete freely by clauses
over earlier tokens, including a single-clause token for each
finite domain and result. Also allow any finite nonempty bundles
of clauses over earlier tokens. In the ordinary graph version
omit bundles and keep a unique code for each pair. The truth
tokens form a set T. For every closed M one has T ⊆ ⟦M⟧. In fact
if every free variable is assigned a set containing θᵢ, membership
of θᵢ holds by induction, including in an abstraction whose new
variable is assigned {θᵢ}.

There is also a converse. When b is assigned a set of truth
tokens omitting θᵢ, and every other free name just {θᵢ},

    θᵢ ∈ ⟦M⟧    iff    M has a reduct without free b.                     (4)

The reverse implication follows immediately. For the forward one
give θᵢ the predicate of losing b. Give every other truth token
and all atoms the predicate true. For each later code t put

    Rₜ(X) iff for every clause (D,q) at t and term V,
              all Rᵤ(V) for u in D imply R_q(X V).

The predicates respect beta. Use arbitrary terms with free names
as realizers. Substituting for the variables of a typed term
realizers of all tokens assigned to each variable gives a
realizer of each token in the interpretation. Indeed application
uses the clause directly, and at θᵢ an application of two terms
losing b loses b. At a later abstraction token, supply any
realizer of its domain and use the body induction followed by
beta. For θᵢ at an abstraction, supply a **fresh variable** as
realizer of {θᵢ}. Loss of b from the body at that variable gives
loss under the binder. This proves the substitution assertion.
Use the variables themselves to conclude (4).

The intersection Σ of closed interpretations equals T. To see
the upper bound use Ω = δ δ with δ = λx.x x. Any result s there
comes from a clause (D,s) at a token of δ with D ⊆ ⟦δ⟧. Thus
s ∈ D · D, so there is another such clause with operator token
in D. Until a truth token is reached the ranks strictly decrease.
Consequently s is a truth token. This shows also why a different
kind of cycle could affect the test.

In particular, equality of closed interpretations in the free
one-truth model implies ≃ by compositionality and (4). Using only
the one open argument b is also sufficient to **separate** the
two answers in the example below. No general implication from
agreement at one argument to ≃ is assumed.

## 3. Building one operator

We use [Simultaneous idempotents §2](simultaneous-idempotents.md#2-passing-through-arbitrary-operands)
with two modifications. Write W for the
[common least term](common-output.md), a closed zero denoting Σ
in all the multiple-arrow models. Use it in place of Ω as
guard throughout that construction. Every weak head prefix of W
applied to an operand leaves that operand last. This is all the
weak head proof needs, and W applied to anything is a zero
whose reducts retain the operand up to reduction.

With the same C, D and instructions as there (and this guard),
write A for the resulting abstraction λv.W (D (W v)). Thus at a
free operand, using composition of letters,

    A Bᵢ A = A             for each instruction Bᵢ.

Include I, the closed-input constant list J of that proof, W and
S = Sᵢ(I) with i = I from the
[stable calculation §§3,6](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/stable-recursion.md).
S is a zero by the reduction-closed grammar in the identity test
of §6 there. It denotes bottom in every
stable model of §1 there. These four instructions all need their
operand.

In ordinary application notation define

    G = λy b.A (y (y (A b)))                k = A I
    H = λr t b.A (r r t (r r t (A b))).

Include also all H H t on closed t and all Y G with Y eligible.
Here eligible means that Y w is periodic under w at each of
w = Ω and w = Ω Ω, with arbitrary positive periods. Use exactly
the closed enumerators and rotation selector of
[Links §§3-4](composition-links.md#3-finite-implementation),
adding the finite literal choices to the rotation. At the positive
counters pick Bᵢ by selecting the entire corresponding instruction
λv.W (Bᵢ (W v)) before it consumes v. All occurrences of A, H
and G in the finite program use the expression for C in terms of
the self-application parameter as there. This uses no prior
assumption about the outputs on those inputs.

Here is the check of dependence in this simultaneous definition.
Enlarge the words of the previous proof by H H t for every closed
t and by p[G/f], for p open only in f satisfying the same two
tests on substitution for f. The case Y f includes the unevaluated
enumerator output acting on f. H H t applied to a word w takes
weak head steps to A (H H t (H H t (A w))). For the other new
letters the [peeling lemma](../../formal/FrontierResearch/ClosedChoices/Peel.lean)
gives p →* f p' by weak head steps with the same tests at p'.
Writing q = p'[G/f], the steps on w hence go to A (q (q (A w))).
In both paths the original w stays last until the final contraction
and then the result is a word again. For a selected instruction
using a new letter Bᵢ the last operand Bᵢ (W w) is itself a word.
The four old instructions use the guard lemma just as before.
Thus the two kinds of stops of WordGuard.needed still suffice.
Consequently A b needs b and A preserves need at arbitrary inputs.

By construction A is idempotent and all A v at closed v equal k.
Every H H t is fixed by G. Every eligible p[G/f] has the form
G q up to beta. Every output of G has A as left and right unit
under composition. Thus both H H t and Y G already lie between
two copies of A without changing their beta classes. The
instruction equalities make them all A. Ordinary pointwise
fixed-point combinators are among the eligible Y.

## 4. Every solution of the square equation

The [calculation below a unit](simultaneous-idempotents.md#4-consequences-and-limits)
gives the exact beta fixed classes of G. They are the idempotent
abstractions X with A X = X = X A under composition. Consequently
all X v at closed v equal k. The constant abstraction Z = λb.k
is fixed, since A k = k, and is the only one losing its argument.
A itself is fixed and needs b. By the simultaneous theorem there
is a closed injection of all closed beta classes into the
nonconstant solutions, even excluding A. For any solution X the
result X b is a zero, by the guard in A.

In a multiple-arrow model W denotes Σ and its application to
any argument V lies in Σ, by comparison with every constant
abstraction. Consequently A · V ⊆ Σ and k denotes Σ by closure.
Since A W A = A and every closed y is above W, A y A lies
between A and Z in the inclusion order on interpretations of
abstractions. This uses the free argument in the beta equalities
and the monotonicity of the abstraction interpretation. In the
stable models A S A = A gives a constant operation for A since
S denotes bottom and bottom applied to anything gives bottom
as in the stable calculation. All fixed X are abstractions
equal to A X, so have that same interpretation.

In the free models of §2, W · V = T ∩ V. Therefore A · V also
equals T ∩ V. Its output is in T, it preserves each θᵢ present
in the input by closedness, and by the inner W it suffices to
test inputs contained in T. For these use (4) and the need of b
in A b. For an arbitrary closed y, the operation

    V ↦ A · (y · (A · V))

is now either the same operation as A or constant T, according
as y b needs or loses b, again by (4). This counts the entire
range of closed abstractions A y A in composition notation,
including all closed outputs of G. Equality of the indicated
operations gives equality of the abstractions by their clause
semantics. Thus there are exactly two answers modulo ≃. Both
are realized by actual beta fixed terms A and Z.

## 5. All finite counts for this test

Count one is immediate from a constant operator. For m ≥ 2
take d = m−1. Use the tuple λh.h x₁ … x_d and the d projections
by application to Church selectors. From an arbitrary input y
take y₁,…,y_d by projection and put y₀ = A. Return the tuple with
entries given by these composition products,

    A yᵢ yᵢ₋₁ yᵢ A          (1 ≤ i ≤ d).

The definition uses no assumption on the input. Every entry
has the form A t A for closed t and hence agrees under ≃ with
A or Z by §4. If y agrees under ≃ with the output then y agrees
with the tuple of the resulting choices and each yᵢ agrees with
its corresponding choice. This uses congruence and the projection
equations. At A,Z the product has A as identity and Z as absorber.
Consequently whenever the previous choice is Z the next must
also be Z. There are at most d+1 answers. Every initial run of A
followed by Z's gives a beta fixed point directly. Distinct runs
are separated by a projection followed by application to b and
testing loss of b. This proves both counts asserted for ≃.
For the beta count one may take any solution of G as first
entry and all later entries Z. The first equation follows from
idempotence and the two unit laws. The later ones use that Z is
constant and A k = k. Projection recovers the first entry.

## 6. Status and limits

From formal/ at base 8d03726, Lean 4.33.1, lake env lean --stdin,
external input Truth.lean, SHA-256
ecf70ba695b6cbe45f33c514477c37eefbffc97650ee26871cc0442480b27016.
Truth.reflect checks the forward implication of (4) for a
countable family of singleton truth tokens and freely generated
finite bundles of clauses with ordered domains. Its instance
assigns the empty set to b. The general substitution result
Truth.fundamental also permits other truth tokens at b and
arbitrary assignments with the specified realizers. Realization
of higher clauses quantifies over extensions of the free names.
Truth.reflect reports propext and Quot.sound. The interpretation
facts for general completions, program construction and counts
are ordinary reasoning without independent review.

This is an obstruction to counting by the stated observations.
The unrestricted beta count remains open. In particular testing
all contexts for the loss of a name misses beta distinctions even
in the kernel of agreement at all closed arguments. The
[additional-cycle test](erasure-cycle.md) explains why allowing
all graph models makes a difference here.
