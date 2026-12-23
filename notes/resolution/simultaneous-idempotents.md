# Simultaneously absorbing a list of programs

23 December 2026. #150 and #149, draft base 86a704a.
Use pure beta on untyped terms. A zero has no abstraction reduct.
A term needs b if no reduct omits free b.

## Question and test

For the proposed use of [composition](composition-links.md) to
isolate a few idempotents, can extra equations P T P = P at a
computable sequence of closed T's cut the number down to a finite
count above one? These are equations at a free final argument.
A positive construction would still need to realize their solution
set by a single closed operator and count all its fixed points.

First test the obvious obstruction. If some T b loses b, then
every such P b loses b. In the converse direction allow T to have
any number of binders and to compute on the argument. Put a zero
on either side of T and test preservation of dependence in all
reductions of the recursive words. Check the step through binders
and the termination measure in temporary Lean. If a single
nonconstant P is possible, try a variable instruction and look
for infinitely many actual idempotents even after requiring the
same result on all closed inputs. Check what follows for a
retraction with a nonconstant unit and what still requires closure
of its image.

## 1. An exact criterion

Use concatenation in displayed products for **composition**, acting
on a free input from the right. All equalities are beta. Letters in
products can be arbitrary closed programs. Use abstractions for
the unknown P and for identities between programs without a final
argument, so that abstracting an equation at a fresh name is
legitimate. Say P is constant if P b loses b. Agreement of P on all
closed inputs does not suffice.

Let Tᵢ be a computably enumerable list of closed programs, possibly
empty. There exists a nonconstant P with

    P P = P,          P Tᵢ P = P          for every i                       (1)

**if and only if** every Tᵢ b needs b. In that case there are
infinitely many such P, given by a closed beta-injection of all
closed classes. They can all be required to give the **same one
value** at every closed input, even across the family. One can
also avoid any prescribed c.e. list of nonconstant abstractions.
All these claims concern joint satisfaction of the entire list.

More generally fix any idempotent abstraction E and require also

    E P = P = P E.                                                        (2)

The criterion is now that E b and every E Tᵢ E b need b. Here E
may return any number of binders. Necessity follows by inserting
(2) in (1). For example P E Tᵢ E P = P, so if the middle three
letters lose their argument P must be constant. The unrestricted
case uses E = I, the identity.

We prove sufficiency in three steps. First implement one idempotent.
Next put it below E, where below means (2). Finally vary an extra
instruction while staying below this new idempotent.

## 2. Passing through arbitrary operands

Switch to ordinary application notation except for products
explicitly indicated. Let Ω = (λx.x x)(λx.x x).

**Guard lemma.** Suppose M(b) needs b. If a zero Z is substituted
for b, any reduct of M(Z) contains a reduct of Z, lifted under
local binders if necessary. Indeed track whole copies. They cannot
start a contraction across the boundary, even under a binder.
Steps inside copies reduce them. Other steps replay on M(b),
keeping b in place of each surviving copy. There must be a survivor.
In particular if M(Z) reduces to a term of size k omitting a name
free in Z, then Z has such a reduct of size at most k. Size counts
nodes. The occurrences inside Z are not captured by local binders.

Write Bᵢ for a list of programs with Bᵢ b needing b. Include I.
Pad the enumeration to a total computable sequence with I. On
numerals a single program B can supply these entries up to beta
by evaluating a bounded enumeration and then closed syntax, as
in [A least term §1](common-output.md#1-a-single-term). No reduction
strategy for the supplied programs is assumed. The construction
can also use finitely many literal extra entries with parameters
later specialized to closed terms.

Use C = C₀ of [Links between compositions §§2-3](composition-links.md#2-a-programmable-equation-for-unary-compositions).
Its rules, in application notation, are

    Cᵢ w →* Lᵢ (Rᵢ w)
    Lᵢ w →* Cᵢ₊₁ (Qᵢ (Lᵢ w))
    Rᵢ w →* Rᵢ (Cᵢ₊₁ w).

Use Q₀ selecting C itself and Qᵢ₊₁ selecting

    λv.Ω (Bᵢ (Ω v)).

Here Bᵢ includes the unevaluated program supplying the index.
For instance on the actual Church counter j select with
j (λu.D(j)) C where D(j) is this abstraction with the predecessor
of j as the computed index. This performs the selection by weak
head steps before touching the supplied operand. Use the same
self-application and projections as in the linked construction.

Put D = λv.C (C v) and P = λv.Ω (D (Ω v)). In composition notation
the calculation there gives D Qᵢ D = D. Hence

    P Bᵢ P = Ω D (Ω Bᵢ Ω) D Ω = Ω D Ω = P.

This includes idempotence. It holds even for entries which fail
the need condition. Also P w is a zero for any w.

**Why dependence survives.** Consider finite words on b of the
letters P, D, Ω, Cᵢ, Lᵢ, Rᵢ, Qᵢ, each applied to what follows.
Include the empty word b. Claim every word needs b. Otherwise
choose a b-free reduct of least size among all counterexamples.
Factor the reduction to this very endpoint into weak head steps
and internal reductions, by [weak head factorization](../../formal/FrontierResearch/WeakHead.lean#L284).
Every weak head prefix either ends at b or ends at an application
with last operand of one of two kinds.

1. A word on b.
2. Bᵢ (Ω w) with w a word on b.

Indeed the defining weak head steps for the letters of the three
rules leave the last operand in place until the last step of the
rule, which produces another word. The same holds for P, D and
the selecting instructions, with the displayed second case when
the selected abstraction acts. At that point Ω is at the head
and only repeats. A whole word beginning with Ω also repeats.
The blocks for letters acting on their inputs have positive
length. This accounts for every finite prefix. In particular
there is no obligation to reduce an arbitrary Bᵢ.

The b endpoint is impossible. In an application the right child
of the endpoint is a strictly smaller b-free reduct of the last
operand. This contradicts minimality directly in case 1. In case
2 apply the guard lemma at Bᵢ b with zero Ω w. We get a b-free
reduct **of the word Ω w** no larger than this child, again a
contradiction. The argument works even if the arbitrary program
is an identity, has an unbounded computation or copies its last
operand.

Consequently P b needs b. Moreover **P preserves need** on any
argument Z, including nonzeros. Indeed D b needs b by the word
argument. Apply the guard lemma to D (Ω Z), and use that Ω never
consumes an argument. Thus P(Z) loses a free name exactly when Z
does, by substitution in the other direction.

We can make P constant on closed inputs. Include as an extra Bᵢ
the independent [one-block list J](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/exception-test.md#3-obtaining-an-injection-in-all-cases).
It identifies all closed inputs by listing them against one value
and needs b at free b by the surviving original position. In
P v = P (J (P v)) the argument to J is closed when v is closed.

## 3. Below an idempotent and outside an enumeration

Assume E b and all E Tᵢ E b need b. Use §2 with the instructions
I, J, E and all E Tᵢ E. Denote the resulting P by D₀. In products
put

    A = E D₀ E.

Then E A = A E = A by idempotence of E. Also

    A A = E D₀ E D₀ E = A,
    A Tᵢ A = E D₀ (E Tᵢ E) D₀ E = A.

At b, D₀ (E b) needs b by preservation, and is a zero. The guard
lemma at E b proves that A b needs b. For closed v all values A v
agree by the corresponding property of D₀. Write k = A I.
Every idempotent V below A also satisfies (1) and (2) by insertion
of A on both sides. For closed v one has V v = A (V v) = k.

Repeat §2 with I, A and an arbitrary additional instruction p.
Use a uniform literal parameter for p. Call the result Dₚ.
For example one can select between A, p and I by the counter
modulo three at the positive positions, using the rotations of
[Links §3](composition-links.md#3-finite-implementation).
The equalities always hold, whether or not p b needs b. Put

    Vₚ = A Dₚ A.

From Dₚ A Dₚ = Dₚ we have idempotence and Vₚ below A.
From Dₚ p Dₚ = Dₚ, in ordinary application notation,

    Vₚ b = A (Dₚ (p (Dₚ (A b)))) =: H(p,b).                              (3)

If p b loses b, then H(p,b) loses b. If p b needs b then Dₚ
preserves need and returns zeros by §2. Use the guard lemma at
A b exactly as in the construction of A. Thus H(p,b) needs b
**if and only if** p b needs b.

Apply [Guarding a variable §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/erasing-arguments.md#2-guarding-a-variable-gives-a-closed-injection)
to the literal right side of (3). Every b is in the operand of
the displayed application of p. There are also p's in the two
copies of Dₚ, which that lemma allows. At p = I we just verified
the need hypothesis. Hence there exists a closed zero W such
that t ↦ λb.H(W t,b) is beta-injective on all closed classes.
Each is nonconstant since W t b needs b. Each is V with parameter
W t by (3), so has all the required properties.

Here is the optional avoidance step. The proof of the cited lemma
uses a wait W for a finite proof that the extra equation
W = λt r.I makes H(Ω,b) equal to an expression without b. Its
successful answer is λt r.I. Add a second test in the same bounded
computation for a closed t and a proof that λb.H(W t,b) equals an
entry of the given c.e. forbidden list. Both tests read the actual
W code by the same numerical recursion as there. Use the same
success answer. Success on the first test is impossible since it
would make the extra equation true in beta and erase b from
H(Ω,b). Success on the second test would make the identified entry
constant by (3), contrary to hypothesis. Thus neither test
succeeds. The normal control, the cofinal stages on failure and
the protection of H(Ω,b) are unchanged, which are exactly the
ingredients needed in the cited comparison. This proves §1.

## 4. Consequences and limits

In particular below **any** nonconstant idempotent there is a
strictly smaller one, and indeed a closed injection of them with
the same output on all closed terms. Take the empty list of T's
and forbid E. The construction is effective from a spelling of
E, so this gives an effective infinite strictly descending chain.
Transitivity follows by associativity. Antisymmetry follows by
reading the same product in the two orders of comparison.

Even the different abstractions in the injection can have the
same interpretation as each other simultaneously in all the
[multiple-arrow models](multiple-arrows.md#2-models) and in the
[stable models of the earlier argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/stable-recursion.md).
Precompose the injection on labels with t ↦ S_{L t}(I). Here L is
[the common least term](common-output.md#3-a-consequence-and-its-limit),
a zero, hence t ↦ L t is beta-injective by cancellation. Its value
in every multiple-arrow model is Σ applied to the interpretation
of t, which is Σ. The lower bound holds since L t is closed and
the upper bound follows from L lying below every constant
abstraction. The label map u ↦ Sᵤ(I) from §§3,6 of the stable
argument is a beta-injection with a single denotation in each of
the stable models. Use compositionality in the multiple-arrow
models. This additional assertion uses both earlier ordinary
results. It does not assert coincidence of the entire solution
set in a model.

For a concrete single operator with the two conditions of (2)
and idempotence, take

    G t = λb.E (t (t (E b))).

Every fixed class has an abstraction representative. Composing
its equation on either side with E gives (2). The equation then
gives idempotence. Conversely (2) and idempotence imply fixedness.
Thus for nonconstant E even requiring a countable computable
menu of extra middle tests satisfying the criterion cannot cut
the nonconstant solutions down to a nonempty finite set. For
constant E the sole solution is E.

An arbitrary retraction R onto a submonoid with unit E need not
contain these smaller idempotents. For example even the singleton
image {I} has nonconstant unit I. The construction of Vₚ does not
show R Vₚ = Vₚ. This is the missing implication in using the test
for a general monoid. It also gives no reduction of an arbitrary
fixed point equation to (1)-(2). Can the equations be made to
hold throughout a family of fixed proofs while controlling which
subidempotents survive the return?

## Checks

From formal/ at base 86a704a, Lean 4.33.1, lake env lean --stdin,
external input NeedWords.lean, SHA-256
177d82e2019dc1130781b526185efa23866edf52f78d698108bc7961224d3e1a.
WordGuard.charge checks the size assertion of the guard lemma
for terms in one possible free name, including transport through
binders, contraction and copying. WordGuard.needed checks the
least-size descent for the two kinds of weak head stops on actual
terms. Its path hypothesis is verified above for the programs.
Both report propext and Quot.sound. The selection programs, list
of words, algebra on products, use of the earlier injection and
semantic consequences are ordinary arguments without independent
review. Neither a full Lean proof nor a resolution of TLCA 25 is
claimed.
