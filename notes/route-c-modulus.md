# How much can a list shorten a proof of equality?

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7896933742) · [Problem](../research/problem.md) · [Controls](../experiments/route-c/modulus.py)

**Ordinary proof in λβ.** Let d(X,Y) be the least number of parallel
β rounds from X to a common reduct with Y. The Y arm is free. Write

    m_F(h) = sup { d(X,Y) : d(F X,F Y) ≤ h }.

Use all closed spellings, with no fixedness test unless specified.
For the normal lists below with β-equal ends at each level, m_F has
a computable upper bound. In fact a comparison at price h needs at
most h distinct levels to recover an input comparison. This includes
self-referential lists installed by enumeration of fixedness proofs.

**No one computable bound works for this class, even on fixed
spellings with the same right target throughout.** For any total
computable g we give two injective lists. One has exactly one fixed
class and the other has a closed injection into its fixed set. In
each, at every sufficiently large h there is a fixed X with

    d(F X,F S) ≤ h,                d(X,S) > g(h)

for a single fixed S. The proof gives a computable X from h.
Thus arbitrary prescribed growth of these savings is compatible
with both known full counts. Compare the [necessary additive
savings](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/join-cost.md#1-what-changes-when-we-apply-f)
at repeated delays. This test alone cannot settle the count.

## Reading a comparison backwards

Use the [normal list](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/finite-without-return.md#2-normal-generators)
with the observation letter b passed separately, and Church addresses.
In the formulas p,q are the two environment names. Write

    H(t,w,z) = p p q b t w z,     G(t) = q p q b t,
    s(t) = λu v.u (t u v),
    p* = λp q b t w z.H(t,b P, H(s(t),w,G(s(t))) z),
    q* = λp q b t.H(s(t),b Q,G(s(t))) G(t),
    J(x) = λb.H(0,b x,G(0)),     F = λx.J(x).

In J install p*,q*. P,Q are normal with free names among p,q,t.
Write Pᵢ,Qᵢ for the **raw** outputs at the installed generators
and normal numeral i. Assume Pᵢ =β Qᵢ and put

    cᵢ = max(d(Pᵢ,Qᵢ), d(Qᵢ,Pᵢ)).

Then for h ≥ 0,

    m_F(h) ≤ (h+1)h + ∑_{i<h} (2i + cᵢ),                 (1)
    cᵢ ≤ m_F(10(i+1)).                                   (2)

For a computable bound in (1) use any searched join costs instead
of the minima. Normality of the templates matters in this argument.

For (2), one front at Qᵢ and one back at Pᵢ meet at level i.
Transport to the root with i common front steps, one block each.
Each front takes six contractions and each back four. Two rounds
normalize all copies of the new successor from a normal numeral.
Include the initial application of F. This works in both directions.

For (1), advance F X freely to J(X) and factor the other side at
its first binder. Complete h waves on the left, expanding every old
front and base by a block and developing each old payload once,
with newborn prints untouched and new indices normalized. Each
wave extends complete development. Thus the unrestricted arm from
J(Y) reaches this very forest by the [development triangle](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/simultaneous-keys.md#1-comparing-two-advancing-arguments).
The tree has depth at most h. Each payload is reached from X or
a normal-index raw print in at most h rounds.

Read the right arm at the same tree. By exact head factorization a
finished front needs a whole number of six-step blocks. The final
arity and rigid b wrapper separate the payload from the tail. A
forest applied to a tail splits since a forest never becomes a
binder. To meet that shape a base must finish its four-step block,
since at any earlier stop the immediate operator reaches a binder.
Consequently the right payloads come by reduction from Y or prints
at the unnormalized indices sⁱ(0). Use whole deterministic head
blocks before factoring the suffix on the children, so no numerical
normalization is needed on the source of this reading. Even a reduct
of sⁱ(0) still normalizes in at most 2i rounds by the parallel rectangle.

On **each** reading count the original input once. Count one further
token of level i per parent-child edge with parent at i, regardless
of where that token ends up. Indeed a front inserts a first child,
moving the old payload there and creating a level-i token at the
parent. A back adds a last child carrying a level-i token. Later
expansions may move either one. Thus the multiset of levels agrees
between readings even when the old positions differ.

Draw one arrow per final payload position from its left token type
to its right token type, with a special type for the original input.
Every vertex is balanced. The single edge out of the special vertex
lies on a directed simple cycle through it. For instance follow unused
edges until returning there, then remove loops at repeated levels.
No more than h other vertices remain. Each edge costs at most h
**from left to right** using its payload join. At level i, go from
the arriving right print to the departing left print by normalizing
its index, then using the same level's link if needed. This costs
at most 2i+cᵢ. Chaining by the directed triangle proves (1), even
if the original inputs have no normal forms. In particular F is
injective. A proof that just matches an old slot to some print
would not by itself provide this bound.

## Programming the lower estimates

Use I = λx.x and δ = λd.d d. At free p,q let

    A = λv p q.J(v v p q),     R = A A p q,
    S = J(R),                  Q = (t I I δ) A p q.

Each J uses the current p,q. In A these names are bound locally.
R and S denote their installed versions outside the templates.
S never occurs literally in the generators. Passing the environment
separately makes A closed normal. Inlining the installed generators
under its binder would create redexes. We have R →³ S and F S =β S.
Every Qᵢ reaches S by i+7 head steps. Until exposing S its last
operand is the normal binder q*.

Choose nᵢ = 1 + max({0} ∪ { g(j) : j ≤ 40(i+3) }). Make a normal
template M(t) reducing at numeral i to the literal expression

    λx.(λu₁…uₙ.x) I … I,      n = nᵢ.

Use the [literal syntax interpreter](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/simultaneous-keys.md#4-even-all-closed-arguments-can-miss-a-whole-family)
on a computable code, guarding every application with t I I so
the template is normal before installation. Prefix the result by
one further t I I to give M a variable head even in M(t) δ.
The intended reduction removes the guards before decoding. In the infinite example set

    P = M(t) δ A p q.

Then Pᵢ =β S. Advance Pᵢ to the displayed delay applied to A, p*, q*,
with δ substituted for x and the n dummy operands still pending.
Only the first dummy step is available, since every operand is normal.
Each next such redex is new. The term cannot reach a binder within
fewer than n rounds. Since S is an abstraction, d(Pᵢ,S) ≥ n by
free advance of the charged arm.

In contrast d(F Pᵢ,F S) ≤ 20(i+1). Use the path for (2) with
the tail expansion on the charged arm. There reduce the new Qᵢ
to S, matching the old S on the uncharged arm. No evaluation of
Pᵢ is needed. For the singleton example keep these Pᵢ at even i
as explained below. On either example choose the largest even i
with 20(i+1) ≤ h, for h ≥ 20. Then h < 20(i+3), proving the claim.

### The infinite count

With the installed J let D = λd t.J(d d t), Ω = δ δ. Put

    Z(u) = D D (Ω u).

Then Z(u) →² J(Z(u)). Separate all these values by the [forest
score](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/printed-answers.md#3-balancing-an-unfinished-comparison)
with ordinary tree size. Give Z(u) the colour of [u]β, and S,
R and every raw print a further common colour, including all
closed numeral spellings of the right β-class. Both prints have
this colour literally. Suppose conflicting descriptions reach a
smallest common reduct.

At a binder, factor both paths at the first binder. It is J of
a source of the original colour. For P use M(t) x =β x at fresh
x, so the head path at δ reaches δ before applying it to A.
The same works for t I I at Q. The pending R exposes J(R).
Weight payloads by membership in the first colour. Smaller payload
joins respect weights by minimality, so the two forest scores must
agree, impossible. This is the ordinary score induction allowing
unfinished front blocks under the same fresh tail name.

At an application the Z side still has last operand Ω u up to
reduction, since consuming it immediately exposes a binder. Two Z
sides force equal tags by cancellation at Ω. The other pending sources
all have last operand q*, a binder. S itself is already a binder.
This excludes all conflicts, giving an injection on all closed classes.

### The singleton count

For precision use two front and two tail generators alternating by
parity, as in [Printed answers](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/printed-answers.md#2-syntax-and-realization).
Replace p,q by the four separate environment names, using the current
phase at the root and the opposite phase in each child. Use the
phase-zero J throughout A, abstracting all four generators. Qᵢ now
takes i+9 steps to S. Each block now costs two more contractions,
still within 20(i+1) including normalization, Qᵢ and the initial step.
The proof of (1) is unchanged. For (2) use 12(i+1) instead of 10(i+1).

Keep the same back print everywhere and the costly fronts at even
levels. At odd levels enumerate all closed x with supplied proofs
F x =β x, using S on failure. Use a guarded term interpreter as above.
Install by the program recursion theorem on the index of the bounded
trial checker. Given the index the four generators, F and S can be
written without running the checker. Each trial only checks finite
syntax and a finite proof, and every valid trial occurs.

Realization gives F x =β F S at each valid link. Fixedness gives
x =β S, including arbitrary divergent solutions. Thus all raw links
really do have β-equal ends, as required in (1). This argument uses
no prior injectivity. It proves exactly one class.

**Scope and checks.** Run
`python3.12 -B -W error experiments/route-c/modulus.py`. The script
checks link paths with two and four generators, the forced
delays, and cycle shortening exhaustively through two waves and by
sampling through four. These finite tests do not verify the universal
bounds or full counts. The two constructions have different closed
actions. No finite count above one is obtained.
