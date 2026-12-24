# A single held answer forces the count for arbitrary operators

21 December 2026 · [Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7923736715) · [Problem](../research/problem.md) · [Controls](../experiments/route-c/held.py)

For either designated tσ of [§§241–244](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/eaa1a88ad71b4db04a1993cf615bc8132d40db6a/notes/universal-dec20.md#241-exactly-two-genuine-solutions-in-every-negative-image)
and **any** closed R fixing it, one of the following holds in pure β.

* Some Rᵐ z equals tσ at a fresh variable z. The only periodic class
  is tσ.
* There is a closed injection of all closed β-classes into Fix(R)
  missing both designated answers and every controller Wᵢ(Xσ).

In particular no change to the operator keeping those two answers
can give finite exhaustion. Neither a word presentation of R nor
injectivity nor computability of its inverse is assumed. The proof
also gives a **count dichotomy for the padded version of every F**
and a variant of the two-image test with arbitrary c.e. data below.
These are ordinary arguments. The count for unmodified F remains open.

## The cut we use

Let A be the classes cofinally missing some closed term M. Every reduct
can continue to a term containing no reduct of M as a subterm.
Use [Delayed names §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/eaa1a88ad71b4db04a1993cf615bc8132d40db6a/notes/delayed-names.md#1-a-fixed-point-outside-all-classes-missing-a-payload).
Its single closed program S for R takes only fixed values. If S t is
in A, then Rᵐ z is openly constant. If S has a collision on distinct
inputs, the same implication holds for **any** point of A admitting
a full backward R history, since such a point belongs to D₂ there.
Hence one such history forces either open constancy or S injective
with image disjoint from A. Under constancy every full history has
the same initial point, by substitution at depth m.

We show membership in A with the same normal term throughout,

    M = λa b c d e f.a b c d e f.

In fact no reduct of the specified representative contains six
consecutive abstractions all using their bound variables. Call this
length the used prefix, measured anywhere. Merely checking the source
fails at λa b c d e.(λx.x)(λf.a b c d e f).

## The unpadded shell of (684)

Use I = λx.x and Ω = (λx.x x)(λx.x x). Here is a sorting of the
**literal** expressions, used only to follow reductions. The data
sort U extends (682). Its productions are

    x of sort U,   λu x.V with u unused,   (V I) W,   (λx.V) W,
    I,   λu v.u,   λu v.v,   Ω L.

Here V,W have sort U, x in either binding rule has sort U and L has
the label sort below. The I in V I is literal. Sort O admits application
O O of sort O but no abstraction. Use ordinary abstraction and application
for the following arrows and their suffixes, with P = U for now.

    A₀ = P → O,       label = A₀ → O,
    B = B → C → U → O → O → O,
    C = B → C → U → O,
    D = D → P → label.

B,C,D are recursive sorts. Only their **right** arrow depths matter,
respectively 5,3,3. There is no rule coercing U into a shell arrow
or vice versa. For example the λx.V in the pending U rule is part of
that production, not a function available to the shell.

At (684) give a sort A₀, f,g sorts B,C, p sort U and v,w sort O.
Then f f g p v w and g f g p have sort O. The old stage applied to
the tail uses O O. Give h sort D and x sort P. The generators f₀,g₀,H
have sorts B,C,D, so h h E(p) has label sort. The padded arithmetic,
including the open successor and the raw list builder, is in U.
The parity selector applied to I,c₀,I,c₁ is two successive padded
applications with the literal unpadded anchors admitted in U.
The only use of the label in the controller is Ω L. Hence the raw
B(p,h) print has sort U as required. This checks T(J cσ) and
Wᵢ(J cσ), including the arithmetic before normalization.

Substitution respects the productions by structural induction with
fresh binders. Shell contractions thus preserve sorts, including
under partially supplied generators. An O operator cannot be a
binder. In (V I) W a padded binder consumes I and leaves the pending
rule. With I or either anchor in place of V the resulting operator
is respectively I, λv.I or λv.v, again pending. A contraction of
the pending rule uses substitution. Inside Ω L the only extra step
is the self-loop, and the atom cannot supply a binder. These cases
include contractions under unused branches. Thus all reducts retain
a derivation. A U prefix starts with an unused binder or is one of
the short exceptions. The pending inner λx.V can add one. Shell
abstractions end after at most five binders at O. All subterms
therefore pass the bound, proving the claimed dichotomy.

## Padding any fixed-point problem

Use p(x)=x, p(λx.t)=λu x.p(t) with fresh u, and p(t v)=p(t) I p(v).
For **every** closed F let R = p(F) I. Then

    R fixes p(t)    iff    F fixes t.
    |Fix(R)| = 1    iff    Fᵐ z is openly constant for some m ≥ 1.

Otherwise R has a closed injection into its fixed classes from
the whole β-quotient, avoiding every padded term.

Indeed padding commutes with substitution and simulates each β step
by two. For reflection use just the first four U productions with
no atoms or extra constants. They are unambiguous. Decode by dropping
the dummy binder and I operand, reading the pending form (λx.V) W as
the ordinary redex of the decoded terms. The two application cases
have different immediate left shapes. Decoding respects substitution,
so a step decodes to equality or one β step. Decode a common reduct.
This works openly. Now Rᵐ z is p(Fᵐ z) literally, and open constancy
reflects by comparing two fresh variables. Indeed a common reduct of
the two original expressions has neither variable free. R has a padded
fixed point by padding an ordinary fixed point of F. Apply the cut.

Consequently even a β-faithful translation of the equation can add
infinitely many solutions off the translated domain. At any hypothetical
finite count above one, a closed program agreeing with p on just two
distinct F solutions is also impossible. By part 3 of the cited cut
applied to F and the program as observer, one padded value would force
that observer constant on a sufficiently high power, hence on both.

## A two-image version for arbitrary lists

The **original** [§245.2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/eaa1a88ad71b4db04a1993cf615bc8132d40db6a/notes/universal-dec20.md#2452-changing-the-representation)
prints arbitrary unpadded terms. The bound does not apply to it.
Here is a change retaining its numerical tests. For any effective
sequence of c.e. saturated sets Dₑ, use (692) with data p(t) for
t ∈ Dₑ and all p(t) at *. Print the padded key numeral too. For
literal generation, pad the entire forward interpreter with its
syntax calculations, supplying the padded index by padded application.
Every required forward evaluation lifts by simulation. Failed trials
use the padded default at *. Keep the outer unary and binary displays
unchanged. Set

    Q′(t) = T(J c(p(t))).

This is a numerical β-injection on names. Only the part after padding
is a closed program on data. In the sorting above make P a separate
sort with constructors λa.a V and λa.a V W for U data V,W. These
displays are never used as functions. Their bodies have a fresh
variable head, so substitution and reduction preserve the constructors.
Now (684) uses a : P → O and x : P. The controller, including the
padded interpreter, still satisfies the bound at **every** Q′(t).

Relative to §§241–245, the conclusions (690)–(691) hold with Q′ on the
original data. Indeed the printed blocks (693) use p(t) and padded
keys. Equality of unary displays recovers the padded term, and equality
of binary displays recovers the padded key and the whole W. Reflection
recovers the original data and key. The strict comparison of two
opposite prints uses the same smaller join inside Ω L, so no change
to the minimum argument or the switch returning bare y is needed.
In particular the common fixed set and common image of the two ordinary
operators are exactly Q′(Dₑ), while every nonidentity switch at e
has the same intersection with the first image.

Even if Dₑ lists exactly the solutions of an arbitrary F, any closed
operator fixing two distinct members of this copy must admit a closed
injection into its fixed set entirely outside the copy. Thus the
intersection alone cannot be turned into finite nontrivial exhaustion
by **any** replacement operator keeping those answers. This does not
transfer the obstruction back through a numerical encoding.

[Checks](../experiments/route-c/held.py) compare two reducers on small
padded terms and the literal shell with short surrogate arithmetic and
controller. They also exhibit failure of the prefix bound without the
grammar. They do not execute the infinite search or prove the cut.
