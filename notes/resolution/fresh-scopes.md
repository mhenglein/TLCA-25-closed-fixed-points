# Does one fresh binder per level block early work?

22 December 2026. [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7951637531), [question](../../research/problem.md), base a2bfd4cca724ecda4ee0c42110bd1d01e7eb4af2.

## Question before testing

An intended protection rule for the [single list](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/meeting-prefix.md)
would delay a release by requiring it to use the last m frames of an
[open counter](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/open-clocks.md)
and then pay for a prescribed computation. Each frame has a fresh
parameter bound at that level. Can the repeated comparison use
arbitrarily many such parameters, with arbitrarily much work *after*
their use in the same part of the output? The desired inference would
be independent of the stored data. A bound computable from a fixed
comparison would let one put its own and all later releases beyond its
reach, before addressing transfers between comparisons.

Test the inference first at a rigid output with the same argument
shift. Require an actual single finite comparison, pure residuals under
repetition, and a chain of charges from the frame through the tested
step. A path in an unrelated argument as in the
[history test](history-test.md) would not answer this question.
Stop the general inference if all three are simultaneously possible.
The particular list with a specified numerical decoder would still
require an argument about that decoder.

## One closed example

**Yes, including when every parameter is retained in the output.**
Write ⟨x,y⟩ = λc.c x y and [x,y,z] = λc.c x y z with fresh c.
All following displays use literal insertion up to renaming. Let

    I = λx.x                  p(s) = ⟨I,s⟩
    D = λr.p(r r)             d = D D
    B = λa t b l.[a,l l,t b b l]
    K(z) = z B B D            S(a,t) = ⟨a,t⟩.

One contraction sends d to p(d). On free z the observer K(z) is
neutral. There is a five-step calculation

    K(S(a,t)) → B a t B D →⁴ [a,d,K(t)].                                 (1)

The first operand a survives and the last call is still literal.
Use the operator

    Φ X = λz.⟨K(z), λa.X(S(a,z))⟩.

It is a finite closed lambda term. The first field is determined
independently of X. The old call in the second field passes a genuinely
new name under a new binder, with the old parameter as tail. Set

    V = λv r s.⟨r, λa.v v [a,s,r] p(s)⟩
    C(r,s) = V V r s             X(z) = C(K(z),d).

Three steps expose

    C(r,s) →³ ⟨r, λa.C([a,s,r],p(s))⟩.                                  (2)

The fixedness comparison is (2) at X(z), against the field of Φ with
the following path b in the indicated old call

    X(S(a,z)) →* C([a,d,K(z)],p(d)).                                     (3)

Use (1) on its first register and the single step on the second.
Consequently λz.X(z) is a closed fixed point, with no extensionality
rule. In (3) start with the template for X, after the administrative
supply of its argument.

## Exactly what repetition does

Put t₀ = z and tⱼ₊₁ = S(aⱼ₊₁,tⱼ), using different variables. They are
the bound names introduced by the successive instances of (2). Let
e₀ be empty on X(z). To construct eₙ₊₁ on X(tₙ₊₁), take (3) with z
replaced by tₙ and a by aₙ₊₁. Append the residuals of eₙ over (2) at
X(tₙ), restricted to the indicated old C. This uses exactly one
comparison with its ordinary instances.

Define R₀ = K(z) and

    Rₙ₊₁ = [aₙ₊₁,pⁿ(d),Rₙ].

Then eₙ reaches C(Rₙ,pⁿ(d)), and the *other* part of its projection
over (2) reaches Rₙ in the rigid first field itself. To prove this,
assume inductively that eₙ acts in its two registers by paths
K(tₙ) →* Rₙ and d →* pⁿ(d). Those are disjoint from the three supplies
of (2). The r path is copied unchanged to the first field and the
last position of the triple in the old call. The s path is copied to
the middle of that triple and the argument of p. After (3) the
resulting registers are precisely Rₙ₊₁ and pⁿ⁺¹(d), giving the
induction including the paths. No extra work is chosen between
repetitions.

Thus for every m ≥ 1 and every h ≥ 0 take n ≥ m+h. In the first field,
the mth exposed triple, counted from the outside, records aₙ₋ₘ₊₁, and
its second component has gone through n−m ≥ h expansions of d. The
first m instances of (1) and the expansions form a **single chain of
transmissions** in the following sense. Start a mark on the operator
binder of the first frame contraction. When a marked binder contracts,
mark the result root and the root at each substituted copy. Preserve
marks at a variable on the root inserted there, and at a whole redex
on the result. Marks on other retained nodes stay put.

* In (1) the substituted B receives the mark and the supplies of a,t
  pass it on to successive binders. The t supplied at the operator of
  t b b l receives it as well. If the next frame is present, this is its
  operator binder.
* The supplies of b and l continue the transmission. Both D occurrences
  in l l are marked, in particular the next contracted operator.
  Contracting D D transfers the mark to the next D D operator in p(d).

This proves the assertion even with fresh separate event stamps checked
at each successive binder. The observer retains all m different names
in distinct nested triples. All of these steps take place in the
compulsory first component, even if the second field is never read again.

## What survives and what fails

An older opaque tail does enjoy one protection. Fix j and put a mark
strictly inside tⱼ. For steps k > j, use tⱼ as a single free parameter
when spelling tₖ₋₁. Both comparison arms are instances of paths with
that parameter free. They cannot perform a new step inside any such
copy. In particular any causal chain starting at that mark on eₖ
can already be read on eⱼ, if one counts only residual steps from a
previous e, with the same marked-start requirement. Indeed in (2) and
(3) after that stage the mark is still strictly inside the copies on
both readings, so gives no marked binder on the administrative steps.
The induction above only copies the already marked paths from earlier
registers. This is consistent with the n−m formula. A demand for the
latest m frames can start arbitrarily late.

In particular the number of frames times the amount of work following
them has no finite bound depending only on the comparison, even if one
counts only the displayed first component. Freeze such a bound. The
observer here was chosen as K, so the example does not show that the
specific list of Meeting prefix can make a false release. Neither
finite cardinality nor a merger has been inferred. A separation
argument would have to use additional properties of the actual
printed payloads, or a mechanism different from this timing rule.

## Checks

A temporary test in Lean 4.33.1 imported FrontierResearch at the base
revision. From formal/ the command `lake env lean --stdin` succeeded
with input SHA-256
`cc6247d32a41859e8c2ce96ae3ab3248fb4b9ad49d4df5d892b11bce44be9daa`.
It checked the reductions in (1), (2), (3), the single growth step and
reachability of the two indicated registers for an arbitrary finite
list of frame entries. The reports for shift, openCall and old used
propext and Quot.sound, and grow used no axioms. The lengths,
residual identification and marked transmission are checked above by
hand, beyond those Lean statements.
