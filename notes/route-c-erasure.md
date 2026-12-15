# Route C · Equal outputs and erasure · 15 December 2026

[Problem](../research/problem.md) · [Issue 151](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151).
The full count remains open. This is an ordinary counterexample to
extending the [weak head argument](route-c-clocks.md#when-two-fixed-points-have-different-weak-head-trees)
to loss of a free variable.

**Result.** Two distinct delayed solutions can join even when another
solution erases a fresh argument that neither of them can erase.
All solutions in the example have the same weak head tree. Even the
open single-change equations hold at every arity. There are infinitely
many fixed classes, so this refutes a proposed inference only.

## The collision

Write a word ABC for A (B (C z)) at an indicated input z. We build
three closed terms with the following literal complete developments,
for any two different nonnegative integers m,n.

    D⁹ F = λy z.A (y (y (B z)))       D^(2m+9) A = F A
                                        D^(2n+9) B = F B

Thus A and B are fixed. At any argument we can expand A to AAAB
and B to ABBB. The following two paths meet.

    A → AAAB → AAAABBB → AAAAABBBBB
    B → ABBB → AAABBBB → AAAAABBBBB

Each arrow expands one letter by a finite reduction. In particular
A z =β B z for fresh z. Both A and B reduce to lambdas, so each
is β-equal to its abstraction over this application. This last step
uses β alone. Write P = A. Now P z =β P⁴ z for every z.

For each k ≥ 1 use the word

    W(y₁,…,yₖ) = λz.P (y₁ (y₁ (P (… (yₖ (yₖ (P z))) …)))).

There is one P between successive double letters. With only one
input changed from P to a free y, the two runs of P around yy have
lengths 1 modulo 3. Contract each to length one modulo β. Thus the
answer is F y openly. For fixed X every such single change to X gives
the **same** X. This part does not assume a simultaneous-change rule.

## Actual terms

Use I = λu.u. Take fresh binders. With d copies of I before V put

    Q_d = λq i₁…i_d v j r.I       H_d(V) = λa.a Q_d I … I V I a
    J_d(r) = H_d(λi b.i (i r r) (b b))
    L_d(i,r) = i J_d(r) J_d(r)
    R = H₀(λi r y z.L_m(i,r) (y (y (L_n(i,r) z))))
    F = R R             A = J_m(R) J_m(R)       B = J_n(R) J_n(R)

R and both J's are normal. Each delayed solution is the application
of a normal term to itself. As in the [first clock](route-c-clocks.md#a-clock-for-any-operator),
H H reduces in two steps to Q Q I … I V I Q I … I V I H.
The next d+4 steps consume the first group, then d+1 leave V I H.
One step supplies I to the first binder of V. Up to here there was
one redex at each step. The last development supplies H to the next
binder while decoding the two guarded applications. Thus for A,B
it gives (R R) (H H), and for F it gives the displayed lambda.
All earlier stages are applications. Each full period is 2d+9.

## What survives

Represent each of the three programs by a separate symbol per stage,
up to but excluding the endpoint. In one symbolic development apply
D throughout, advancing each symbol by one stage. The last stage
becomes its displayed endpoint using initial symbols. Interpretation
as ordinary terms commutes with one development by structural induction.
Every symbol denotes an application at the start of a round, so there
is no additional redex across a boundary. Substitution commutes with
interpretation since all fillings are closed. This works even for
unequal periods.

* Every symbolic development of A z retains the free z. Outside the
  symbols all binders are used. This property survives substitution
  and development because no argument is discarded, and all three
  endpoint rules preserve it. By cofinality of D no ordinary reduct
  can lose z.
* A U has no lambda reduct for any closed U. In the symbolic path,
  give every A,B stage the second interpretation λv.Ω and every F
  stage λy v.Ω, where Ω = (λu.u u)(λu.u u). Every stage rule preserves
  this interpretation modulo β. Ordinary development does too, by
  congruence and substitution. The initial value is β-equal to Ω.
  If an actual development started with a lambda, its symbolic term
  would also start with one, since symbols denote applications. This
  contradicts the second interpretation. Cofinality gives the claim,
  also for open U with fresh names. Every solution therefore has
  weak head tree λz.⊥ by the equation for F.

## Why the count is still infinite

Let N_j be distinct normal terms λu v.v … v with j copies of v,
taking j large enough that each N_j is larger than every concrete
stage of A,B,F. Put

    T = λd t.A (d d t)      Z_j = T T (Ω N_j)      X_j = λz.Z_j.

Then Z_j →² A Z_j and F X_j →* λz.A Z_j. These fixed X_j erase
a fresh argument. They are pairwise different for the following reason.

Every reduct of T T w retains fresh w by the symbolic argument above.
The filling Ω N_j only steps to itself and cannot supply a lambda.
Every reduction of Z_j therefore lifts to the open term with w by
skipping internal loops and replaying all other steps. Every reduct
contains Ω N_j. On the other hand no D-iterate of Z_i for i ≠ j
contains N_j. Track Ω N_i as one more constant with a self-loop.
Outside the symbols every binder is used. The unused first binder of
a literal N_j must therefore lie inside a symbol. The stages are too
small, and neither Ω nor N_i contains N_j. Cofinality and confluence
exclude a join. Stripping the outer lambda gives the same separation
for the X_j.

**Test.** Run `python3 -B experiments/route-c/erasure.py`. The script
searches short word expansions, replays the two substitutions at every
chosen letter, and checks the exact developments with the independent
named reducer for three delay pairs. F depends on the pair. This does
not produce one operator collapsing the entire delayed family.
