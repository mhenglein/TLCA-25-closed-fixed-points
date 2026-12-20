# Two substitutions force an infinite sequence and a missed fixed point

**Update.** [Two compatible changes](route-c-recovery.md) rules out
(1) in pure λβ. The conditional deductions below record why counting
the orbit did not work. They do not give an example of missed solutions.

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7888367136)
· [Question](../research/problem.md) · [First test](route-c-diagonals.md)

Use closed terms modulo β, with no tag assumption. Suppose

    D(t,t) = b for every t,    u = P b,    p = P a = Q b,
    a = D(u,Q a),              a ≠ b.                                   (1)

This is recovery along two directed changes from u through p to Q a.
Put Gₛ y = D(s,Q y), H = Gₚ. Thus Gᵤ fixes a and H fixes b.

**Result.** The values Hⁿ a are all distinct. One can insert arbitrary
programs fixing both endpoints between successive steps. This is an
infinite orbit, with a strict obstruction to using it for the fixed
count. In a finite exhaustive set, at a minimal ordered pair, every
positive stage misses the entire fixed set under every observation
preserving the endpoints. Even tuple observations satisfy a restriction
below. On the other hand Gᵤ itself has at least two fixed answers. No
uniform choice on the family can reach the fibre P x = p of its
periodic answers. We do not decide existence of (1) in λβ.

## What the diagonal law forbids

Use [Switch perturbation §§1–3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/7e7aa3f536dc89cdd675aa71f4b598682ece16d1/notes/switch-perturbation.md) as an
ordinary proof input. If E(t,t) = c for all t and A c = B c then
x ↦ E(A x,B x) has no periodic point except c. The input concerns
all closed terms. No equality of open programs is assumed here.

Write x R y when some closed L takes b to x and a to y. This is
reflexive and compatible with every closed program, changing several
inputs at once. **There is no a R b**. Otherwise let h exchange b,a.
The controls P ∘ h and Q agree at b, while D(P(h a),Q a) = a.
This contradicts the switch result.

This also removes the tag assumption from the two-edge orientation
test of the previous note. For any proposed a = D(u,v), a common
R-successor of u,v gives a R b by D. A common R-predecessor supplies
two controls agreeing at b and producing u,v at a. One edge is covered
by reflexivity. Thus the only remaining two-edge case is directed
in one order. Exchanging the arguments of D if needed gives (1).

## Distinct at every depth

The key is that a R x implies a R H x. Apply D to the changes

    P b → P a,         Q a → Q x.

Start with a R a. Any closed map fixing a also preserves this condition.
Consequently **no** word applied to a using H and maps fixing a can
give b. This includes Gᵤ, without requiring Gᵤ b = b. For Hⁿ alone
the explicit witnessing program is z ↦ G_(P z)ⁿ a. It changes all n
occurrences together. A repetition of Hⁿ a would be a periodic point
of H, hence b by the switch result with controls constant p and Q.

Here is a stronger strictness argument. Put y ≤ x if y = L x for a
closed L fixing b. This is a preorder. For x ≠ b,

    H x ≤ x,     but x ≰ H x.

Indeed a return L(H x) = x violates the switch result for L ∘ D
with the same controls. Therefore any sequence from a with one or
more H steps between sampled entries, interleaved with any maps
fixing a and b, descends strictly at every sample. No chosen bound
on depth or on the complexity of the inserted maps is needed.

## The obstruction on all fixed answers

Suppose a and b belong to a finite exhaustive fixed set S of F.
Require (b,a) minimal among ordered pairs of different members of S
under application of closed unary programs. That is, whenever such
a program sends them to distinct listed answers, some closed program
takes those answers back in order. Some minimal pair exists by
finiteness. We do not know that any such pair admits (1).

Take a nonempty finite tuple X of words on a as in the strictness
argument, each using H at least once. Different words and depths are
allowed. For any closed observation C, if both C(b,…,b) and C(X)
eventually reach fixed classes under F, those classes coincide.
Advance both to a common time. If the answers differ, minimality gives
a return program since the words simultaneously take b to b and a
to X. Compose C with the common iterate and that return. This gives
an observation B with B(b,…,b) = b and B(X) = a.

To see the contradiction, split each word at its last H as
Lᵢ ∘ H ∘ Kᵢ, with both outside programs fixing b. Pack the p's
into a Church tuple U and the Q(Kᵢ z) into V(z). Then U = V(b).
Define E(r,s) by feeding B the entries Lᵢ(D(πᵢ r,πᵢ s)), where πᵢ
are the tuple projections. E(t,t) = b even on malformed tuples.
But E(U,V(a)) = a, impossible by the switch result.

In particular if C(b,…,b) = b and C(a,…,a) = a then C(X) cannot
reach **any** fixed class. It could only reach b, whereas a R C(X)
by the simultaneous changes, and F fixes a. This would give a R b.
The statement includes C the identity at arity one. A direct proof
of infinitude from this orbit would need a different way to turn the
entries into solutions.

## A genuine extra answer for the auxiliary operator

In fact no program J exchanges **u,p**. Otherwise the controls
J ∘ P and Q agree at b and give u,Q a at a, again impossible.
In particular u ≠ p. If two lists X,Y result from applying the same
programs to u,p respectively, no observation can send X to p and
Y to u.

Take any closed S with S p eventually periodic under H. For every
n ≥ 0, if x = Gᵤⁿ(S u) is periodic under Gᵤ then **P x ≠ p**.

Otherwise let r be a positive return time of x. Choose m ≥ n with
m ≡ n modulo r so large that Hᵐ(S p) = b, using the unique periodic
point of H. Then T(s) = Gₛᵐ(S s) sends u to x and p to b.
Thus P ∘ T exchanges u,p.

This exclusion survives arbitrary finite combinations. Let X be
a list of such periodic hits at u, with independent programs S,
periods and times. The construction gives a list of programs T
producing X on u and the all-b tuple on p. No closed observation
can send X to a and the all-b tuple to b. Otherwise postcompose
by P to exchange u,p. More generally any observation with value b
on the all-b tuple misses the **entire** fibre P x = p at X.
Its output need not be periodic.

Apply this to S(s) = Y Gₛ for any fixed point combinator Y.
The answer S u is genuinely Gᵤ-fixed and differs from a by P.
Thus (1) would itself provide a closed operator with at least two
fixed classes and an entire nonempty fibre of fixed answers missed by
all such choices. Uniformity only at the two indicated inputs was
used. This gives no upper bound on the remaining Gᵤ solutions and
no claim that Gᵤ = F.

## Falsification

The [five-point control](route-c-diagonals.md#control-and-limit)
has H(2) = H(1) = 1 ≠ 0 for its displayed path through 2. That is
exactly the forbidden extra periodic answer. The
[script](../experiments/route-c/two_step.py) exhausts all labelled
two- and three-element tables with b = 0, a = 1 satisfying (1).
Of 39,374 total tables, 19,444 give a witnessed exchange and 19,930
give a non-b cycle on the orbit. These finite algebras test the
deduction only. None is a λβ model of the hypotheses.
