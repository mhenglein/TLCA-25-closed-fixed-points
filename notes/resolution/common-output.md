# A least term for several arrows

23 December 2026. #149. Base 383ac93 with the new
[multiple-arrow argument](multiple-arrows.md). Does any single
finite term still denote the common part of **all** closed
interpretations, now that the previous example U can return new
outputs? If it does, (3) there gives an exact formula at a finite
count. For a test of the converse, check whether a nonconstant
closed operator can still have the same least value at every input
and infinitely many distinct fixed classes.

Test a sequence of mutually equal terms passing progressively longer
argument lists. Transfer one finite support on the operator side only.
Use Lean on the finite-state calculation. Test the scope of the
construction also for application rules needing several operator
tokens at once. The count of the actual fixed classes of arbitrary F
is the remaining target.

## 1. A single term

**Yes.** There is a closed W which in every model of
[Several tests §2](multiple-arrows.md#2-models) denotes exactly the
intersection Σ of all closed interpretations. Unlike the earlier
one-clause U, it handles any finite family of clauses at one token.
We first give the term and the proof, and then the limit on the
fixed point test.

Number all finite closed terms b₀,b₁,… computably with each
repeated infinitely often. Use a single closed program B with
B n = bₙ on Church numerals. For example decode the first member
of a computable pairing of numbers as syntax, with invalid data
giving I. Translate it by ordinary bracket abstraction to SKI
and evaluate the applicative tree by a Church fold on the three
closed combinators and application. This is purely a computation
on numerals and syntax followed by evaluation. No input term is
quoted at run time.

Use J = λd q.d and H = λd q.q. K(x) inserts a fresh vacuous binder
and I = λx.x. As in the previous note, superscripts on operands
count successive arguments.

    uₙ = λz.z K(bₙ) I              Tₙ = K(K(uₙ))
    Cₙ m = m Tₙⁿ J (m Tₙⁿ H)
    Mₙ = Kⁿ(λk.k Cₙ₊₁ Mₙ₊₁)       W = C₀ M₀.

Here Kⁿ means n successive insertions, including zero. These equations
specify finite closed programs. Use Church iteration of λx.x Tₙ
on m for the n arguments, and Church iteration of K for the n
binders. Only the generator of M is recursive. Take an ordinary
fixed point of the displayed rule abstracted over the next call
and n. The equations hold in beta and when Cₙ is applied at **any**
semantic input, because Church iteration reduces at an open argument.

We have uₙ Tₙ = uₙ and uₙ J = K(bₙ). Hence

    Mₙ Tₙⁿ J = Cₙ₊₁,                  Mₙ Tₙⁿ H = Mₙ₊₁,
    Mₙ Tₙⁿ⁺ʳ = uₙ    (r > 0),        Cₙ Mₙ = Cₙ₊₁ Mₙ₊₁.             (1)

## 2. Carrying one finite support

Work first in a completion of a finite core. For s ∈ W, take a finite
A₀ ⊆ M₀ with s ∈ C₀ · A₀. Write

    Lₙ = Aₙ · Tₙⁿ,                    Aₙ₊₁ = Lₙ · H.

Then Aₙ ⊆ Mₙ and s ∈ Cₙ · Aₙ for all n. Indeed
Lₙ · J ⊆ Cₙ₊₁ and Aₙ₊₁ ⊆ Mₙ₊₁ by (1), and

    Cₙ · Aₙ = (Lₙ · J) · Aₙ₊₁ ⊆ Cₙ₊₁ · Aₙ₊₁.

All the sets reached from A₀ by arbitrary successive applications
lie inside **one finite set** D. Include the core and follow all
result edges from A₀ outside it. Each step stays in the core or
strictly decreases rank, and branching is finite. There is no need
for a uniform bound on the tokens in the operands.

For n ≥ |D| each member of Lₙ is reached by an n-step path within
D using the same argument Tₙ. Insert a repeated segment as in
[Several tests §4](multiple-arrows.md#4-inserting-a-loop). Thus
Lₙ ⊆ uₙ by (1), so

    s ∈ (Lₙ · J) · Aₙ₊₁ ⊆ bₙ.

Every b occurs beyond that cutoff. This proves W ⊆ b for each b.
For an arbitrary web, project a finite positive witness for s ∈ W
as in [Several tests §4](multiple-arrows.md#4-inserting-a-loop).
Its image is the same token. Since the witness in the completion
forces s at b there, the projection gives s at b in the original
model. W itself is closed, proving equality with Σ.

### Beyond linear application

The insertion argument works also in a partially ordered interpretation
of pure lambda beta with monotone application satisfying substitution
at arbitrary semantic arguments. Say an element has finite orbit here
if **all** successive applications with this element as the starting
operator, with arbitrary finite argument lists, give only finitely
many values. This has nothing to do with periodicity for an F.
Assume C₀ · M₀ is the least upper bound of all C₀ · A₀ with A₀ ≤ M₀
of finite orbit. This is automatic for continuous application on a
domain in which each element is a directed supremum of such elements.

Fix one A₀. Carry the same inequalities with ≤ in place of inclusion.
Let n be at least the size of its orbit. Among

    Aₙ, Aₙ · Tₙ, …, Aₙ · Tₙⁿ

two **whole values** coincide, and repeating that segment gives
Lₙ = Aₙ · Tₙⁿ⁺ʳ ≤ uₙ for some r > 0. So C₀ · A₀ ≤ b for every b.
Taking the least upper bound proves W ≤ b. This includes interpretations
where several tokens of the operator must be used together. It does
not assume a union law in the left input. In the finite-core models
finite sets have finite orbit because there are only finitely many
subsets of D. The proof for arbitrary webs uses the separate finite
projection and does not assume that all their finite sets have finite
orbit.

## 3. A consequence and its limit

If F has finitely many closed fixed classes, the same p as in
[Several tests §1](multiple-arrows.md#1-the-conclusion) satisfies
in every multiple-arrow web

    ⟦p⟧ = ⋃ₙ fⁿ(Σ).                                                (2)

Indeed f(Σ) contains Σ since F W is closed. The increasing union
is legal and fixed by finite support. It contains W so it contains
p by (3) of that note. Conversely p is a closed fixed point.

Even this enlarged family of models loses information. W has no
abstraction reduct. For a direct check use an atom c and the token
r with just the clause ({r},r) at itself in the one-arrow model
freely completed from these two tokens. Any closed abstraction has
the token [{r,c}]r by induction at assignments containing r. This
token is absent from Ω = (λx.x x)(λx.x x). Indeed in this web
the minimal-domain test for Ω in [Several tests §6](multiple-arrows.md#6-programming-through-u)
can give only r, the sole token in its own domain. This contradicts
leastness if W is an abstraction in beta.

For arbitrary X one has Σ · X ⊆ Σ since W lies below every
vacuous abstraction K(b). For X containing Σ, also Σ ⊆ Σ · X
because W W is closed. Thus **every** closed solution of F x = W x
has interpretation Σ, and the postfixed-set test cannot apply.
Nevertheless F has infinitely many closed fixed classes. Take

    L = λl t.W (l l t),                P_t = L L t

for distinct closed normal abstractions t. Every reduct of P_t
has last operand either t or a reduct of P_t. Before the two head
arguments have been supplied the last argument is t. After supply
the operator is a reduct of W, never exposing a binder. For the
operand, reductions before substituting the right copy of L and t
are replayed by substitution, leaving a reduct of L L t. Comparing
two different tags at a smallest common reduct by size is impossible.
The arguments cannot be the different tags, nor can a tag be an
application. In the remaining case the last argument is a smaller
common reduct. This proves the claimed infinitude by confluence.

The test concerns all fixed classes, but does not recognize all
instances of infinitude. For a general F one would need a way to
transfer from its actual syntax even when arbitrary applications
of W have lost their arguments in all these models.

## Check

Temporary EveryOutput.lean outside the tree, SHA-256
`e1d4ea741f8ab5b5307535a855f67e060bc7a8d403c55faf6228a9b36133d464`,
with Lean 4.33.1 on 383ac93 via `lake env lean --stdin` from formal/.
Arrows.allOut passed with axioms propext, Classical.choice and
Quot.sound. It checks retention of the first observation, the later
cutoff and the conclusion for every n past it. It assumes the
finite closed set, the iterated relations for the two inputs,
the shift, the bounds from (1) and the last read at uₙ. These
hypotheses and the rest of the argument are ordinary mathematics.
