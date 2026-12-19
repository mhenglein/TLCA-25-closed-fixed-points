# Small-operator census

Exploratory note for [#153](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/153) under
[#140](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/140), 19 December 2026. Base
`1023b9d` on `codex/tlca-25-20261214`. Scripts: [census.py](../experiments/small-census/census.py) and
[xcheck.py](../experiments/small-census/xcheck.py). Size-11 operators beyond the simple tests, with
their certificates: [frontier-11.txt](../experiments/small-census/frontier-11.txt). Independent audit
through size 10: [operator-audit.md](../reviews/operator-audit.md). Size 12 and the SHAPE certificate:
[passive-shapes.md](passive-shapes.md).

**Status.** Exhaustive bounded computation, four transfers proposed here (§3) and two short proofs by
hand (§4). An independent generator and independent tests agree on 9,182 of the 9,254 size-11
verdicts. The [review of size 11](../reviews/operator-eleven.md) checked the transfers, asked for the
explicit arity condition of VCALL, now stated, and confirmed §4 by a second route. Nothing here
addresses the finite case in general (see [Limits](#6-limits)).

## Result

- Every closed β-normal operator of size at most 11 has exactly one or infinitely many closed fixed
  classes: 3,760 have one and 9,108 have infinitely many. Through size 10 this is the normal part of
  the [audit](../reviews/operator-audit.md), which also covers operators with redexes. At size 11,
  2,665 of the 9,254 operators have one class and 6,589 have infinitely many.
- The simple tests of the audit decide 9,182 operators of size 11, and the census agrees with every
  one of them. Of the other 72, the transfers of §3 settle 68 and C004 two.
- The two smallest operators outside every automated certificate are λx y.y (x (λz u.y z)) and
  λx y.y (x (λz.y (λu.z))). Both have infinitely many classes by a short induction (§4).
- The transfers also settle the audit's seven rotations and four substitutions and the twelve hand
  cases of the first version. No operator received both verdicts.

## 1. Question

Which small closed operators do the established results leave undecided? A finite counterexample
would appear among the undecided operators at some size. Small undecided operators are also cheap
test cases for the routes in #149 to #152. By [C003](../research/claims/C003.md) every operator has a
β-normal operator with an equivalent fixed-point problem, so normal operators lose no generality.
That encoding is large, however, so small sizes say nothing directly about its universal family.

## 2. Method

The script enumerates closed β-normal terms by size, with |x| = 1, |λM| = 1 + |M| and
|M N| = 1 + |M| + |N|. Sizes 1 to 11 contain 0, 1, 2, 4, 10, 25, 72, 223, 728, 2,549 and 9,254
operators. Write Fix(F) for the closed X with F X =β X and S(F) for Fix(F) modulo β. Each operator
receives every certificate that applies.

| Certificate | Hypothesis | Verdict |
|---|---|---|
| CONST | F = λx.M with x not free in M | one |
| GUARD | [C023](../research/claims/C023.md): x occurs in M, and every abstraction in M uses its binder or has x free in its body | infinitely many |
| ACTIVE | the active-argument test of [audit §2](../reviews/operator-audit.md#2-which-arguments-can-be-applied) | infinitely many |
| [C002](../research/claims/C002.md) | F = λx y₁…yₖ.x M₁…Mₙ | infinitely many |
| [C017](../research/claims/C017.md) | F is a λI-term | infinitely many |
| [C024](../research/claims/C024.md) | x occurs at most once in the body and inner binders are affine | one if some Fⁿ p loses p for n ≤ 6; infinitely many if x occurs once and is never applied |
| [C004](../research/claims/C004.md) | two normal fixed points of size ≤ 8, or Y F differs from the only one on a certified finite view | infinitely many |
| IB | a normal fixed point exists | one or infinitely many (Intrigila and Biasone) |
| T-SELF, T-EVAL, T-VAC | §3, only with `--proposed` | the count of another operator |
| VCALL, K-INCL | §3, only with `--proposed` | infinitely many when another operator has infinitely many |
| SHAPE | rigid shapes of Fⁿ z, [passive-shapes.md](passive-shapes.md), only with `--proposed` | one if the shapes lose their constants; infinitely many if they repeat or close |
| P, V | first version, now cases of ACTIVE | infinitely many |

A transfer hands a new operator to the same table, at most three levels deep. Bounded searches only
find certificates. An unsettled operator lacks a certificate, which says nothing about its count.

The cross-check [xcheck.py](../experiments/small-census/xcheck.py) enumerates operators with the
audit's own generator and applies its simple tests: constant, first head, Guard.Safe, active
arguments, and erasure Fⁿ z = Fⁿ I for n ≤ 3. It compares each decision with the census verdict and
lists the operators those tests leave open.

## 3. Transfers

Throughout, F = λx.U is closed and bound names are distinct, so no substitution below captures a
variable.

**T-SELF (call abstraction).** Suppose every occurrence of x in U lies in a call x M with one and the
same first argument M, and x is the only free variable of M. Write U = B[a := x M] with a fresh and
x not free in B, and put

    G = λa.B (M[x := B]).

Then X ↦ X M[x := X] and A ↦ B[a := A] are inverse bijections between S(F) and S(G).

*Proof.* Let F X =β X and A = X M[x := X]. Then X =β U[x := X] = B[a := A], so
G A =β B[a := A] (M[x := B[a := A]]) =β X M[x := X] = A. Conversely let G A =β A and
X = B[a := A]. Then X M[x := X] =β G A =β A, so F X =β B[a := X M[x := X]] =β B[a := A] = X. The
composites are B[a := X M[x := X]] =β X and B[a := A] M[x := B[a := A]] =β A. ∎

Rotation is the case M = x and evaluation at a closed argument the case of closed M. For example
λx y.y (λz.y) (x (λz.x)) has M = λz.x and B = λy.y (λz.y) a, so G →β λa.a (λz.a) a, which GUARD
settles. The first pass knew only that this operator has one or infinitely many classes, from its
normal fixed point.

**T-EVAL (unfolding).** Let V have only x free. Suppose V is reached from U by β-steps and by
replacing occurrences of x with U, and also by β-steps and by replacing occurrences of x with V. Then
Fix(F) = Fix(λx.V).

*Proof.* Let F X =β X. Replacing an occurrence of x by U changes the instance at X by replacing one
occurrence of X with U[x := X] =β X, and β-steps commute with the substitution. So
V[x := X] =β U[x := X] =β X. Symmetrically, if V[x := Y] =β Y, the second derivation gives
U[x := Y] =β V[x := Y] =β Y. ∎

The script unfolds, innermost first, every call of x that has an argument other than a variable
distinct from x, and normalizes after each step. Unfolding with U gives V. It then checks that the
same procedure with V in place of U ends at V. The audit's four substitutions are instances: for
example λx y.y x (x (λz.y)) has the same fixed points as λx y.y x (y y).

**VCALL (calls as values).** Choose a call x M P⃗ in U whose first argument M does not contain x. Let
b₁…bₖ be the variables of M bound inside U, in order of first occurrence, and N = λb₁…bₖ.M, a
closed term. A term M′ has the template N when exactly k of its variables are bound inside U, say
b′₁…b′ₖ in order of first occurrence, and N b′₁…b′ₖ →β M′. The arity k must match: the proof
applies V to exactly k arguments. Let U′ be U with every call x M′ P⃗′ whose first argument has the
template N replaced by v b′₁…b′ₖ P⃗′ for a fresh variable v. Let R be the normal form of
U′ (N c₁…cₖ) for fresh c⃗. If x does not occur in R, put G = λv c₁…cₖ.R. Then
|S(F)| ≥ |S(G)|.

*Proof.* Let G V =β V with V closed. Since G V →β λc⃗.R[v := V], the term V is β-equal to an
abstraction over k binders, so λc⃗.V c⃗ =β V. Let X be a closed fixed point of λx.U′[v := V], which
exists by the fixed-point theorem. As x is not free in R,

    X (N c⃗) =β U′[x := X, v := V] (N c⃗) =β R[v := V] =β V c⃗.

Hence V =β λc⃗.X (N c⃗). Each replaced call becomes V b⃗′ P⃗′ =β X (N b⃗′) P⃗′ =β X M′ P⃗′, so
X =β U′[x := X, v := V] =β U[x := X] =β F X. Choose such an X_V for each V. If X_V =β X_W then
V =β λc⃗.X_V (N c⃗) =β W, so V ↦ X_V is injective on classes. ∎

Only the infinite verdict transfers. In λx y.y x (x (λz u.u)) the call has N = λz u.u and R = v, so
G is the identity: every closed V yields a fixed point X = λy.y X V of F.

**K-INCL (constant inputs).** If F (λa₁…aⱼ.y) →β λa₁…aⱼ.M for a fresh y, with no aᵢ free in M, then
Y ↦ λa⃗.Y maps S(λy.M) injectively into S(F).

*Proof.* If M[y := Y] =β Y then F (λa⃗.Y) =β λa⃗.M[y := Y] =β λa⃗.Y. Applying λa⃗.Y to j closed terms
recovers Y. ∎ The script tries j = 1 and j = 2.

**T-VAC (vacuous binder).** If F = λx y.M with y not free in M, then X ↦ X I and W ↦ λy.W are inverse
between S(F) and S(λw.M[x := λy.w]). This is Transfer T of the first version; audit §1 gives the
proof without an η step.

**Lemmas P and V** of the [first version](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/9fa210732376774b9305c494c713fc3a39b07eac/notes/small-census.md)
are the case of the active-argument theorem in which every position is active, as audit §2 notes.
The census keeps them as a cross-check of ACTIVE.

## 4. The two operators beyond the automated certificates

Both operators have the form F = λx y.y (x (Φ y)), so F A b →β b (A (Φ b)) for all A and b.

**Lemma O.** If Fⁿ z has a normal form containing z for every n, then F has infinitely many fixed
classes. This is the counting step at the end of the proof in
[audit §2](../reviews/operator-audit.md#2-which-arguments-can-be-applied), from the
[last step of A038](../research/approaches/A038.md): filling the normal form at z with Ω or Ω I gives
rigid terms of different sizes, and the alternative of [C014](../research/claims/C014.md) gives
infinitely many classes.

**λx y.y (x (λz u.y z)).** Here Φ b = λz u.b z. For a variable a put P₀ = a and
Pₖ = λz u₁…uₖ.a z for k ≥ 1. Then Φ Pₖ →β Pₖ₊₁, and for normal Q the term Pₖ Q reduces to the normal
term a Q or λu₁…uₖ.a Q, which contains Q.

We show that Fⁿ z Pₖ has a normal form containing z for all n, k ≥ 0. For n = 0 the term z Pₖ is
normal. For n + 1,

    Fⁿ⁺¹ z Pₖ →β Pₖ (Fⁿ z (Φ Pₖ)) →β Pₖ (Fⁿ z Pₖ₊₁),

and by induction Fⁿ z Pₖ₊₁ has a normal form Q containing z, so the whole term has the normal form
of Pₖ Q. For n ≥ 1, Fⁿ z →β λy.y (Fⁿ⁻¹ z (Φ y)) with Φ y = P₁ at a = y, so Fⁿ z has the normal form
λy.y Q with z in Q. Lemma O gives infinitely many classes.

**λx y.y (x (λz.y (λu.z))).** Here Φ b = λz.b (λu.z). Put Q₀ = a and Qₖ = λz.a (λu₁…uₖ.z) for
k ≥ 1. Then Φ Qₖ →β Qₖ₊₁, and for normal R the term Qₖ R reduces to the normal term a R or
a (λu₁…uₖ.R), which contains R. The same induction applies.

In both operators x receives an abstraction, which the active-argument test forbids. The operator
applies its own variable to that abstraction, the binders are consumed and a neutral term returns
under binders. These are small instances of the interacting arguments in the audit's closing
question.

## 5. Agreement with earlier results

- Through size 10 the census gives 1,095 operators with one class and 2,519 with infinitely many,
  matching the audit operator by operator.
- The 66 size-10 rows that the first version left open are now GUARD (50), ACTIVE (6), T-SELF (6, the
  audit's rotations of size 10) and T-EVAL (4, its substitutions). The seventh rotation, of size 9,
  is T-SELF. The first version's list of these rows, `frontier-10.txt`, is removed; the audit's
  replay reads it from commit `9fa21073`.
- The twelve hand cases of the first version all have automated certificates. GUARD settles ten,
  ACTIVE settles the passive case λx y z.z (x (λu.y)), and T-SELF settles every case except the passive
  one, including λx y.y (x (λz u.z)), which GUARD misses.

## 6. Limits

- Every certificate here decides particular operators. By [C006](../research/claims/C006.md) every
  solution of a finite counterexample generates every closed term, so these local arguments cannot by
  themselves exclude a finite counterexample. The universal family λx y.y (x P Qₑ) of C003 lies far
  beyond these sizes.
- Operators of size 11 with redexes are not covered here. The independent
  [review of size 11](../reviews/operator-eleven.md) classifies all closed syntax of that size.
- Searches are bounded: C024 stops at n = 6, C004 searches normal fixed points up to size 8 and views
  to depth 3, transfers nest three deep, and normalization stops after 400 steps or 400 nodes. Larger
  bounds can only add certificates.
- The verdicts rest on the Python normalizer and the transfer implementations. The cross-check is
  independent only for the 9,182 operators of size 11 that its simple tests decide.

## 7. Next question

Can the active-argument test track a finite family of argument shapes, such as λu₁…uₖ.a … with a
variable head, that is closed under the map Φ an operator applies to its own variable, and require
that applying a shape again yields such a shape? That would mechanize §4 and extend the test to
interacting arguments. A census of size 12, which has 35,168 normal operators, would then show the
smallest operators beyond it. The [review of size 11](../reviews/operator-eleven.md) has since
classified the operators with redexes at size 11 and read §3 and §4.

Follow-up: [passive-shapes.md](passive-shapes.md) adds the SHAPE certificate and runs the census at
size 12. There 37 normal operators stay unsettled and 2 get only the dichotomy. Hand proofs settle
all 39, so every closed normal operator of size at most 12 has one class or infinitely many. The
[audit of size 12](../reviews/operator-twelve.md) extends this to the operators with redexes.

## Commands

```sh
out=$(mktemp -d)
python3 experiments/small-census/census.py --max-size 10 --fp-size 8 --proposed --verdicts "$out/v10.tsv"
for i in 0 1 2 3 4 5; do
  python3 experiments/small-census/census.py --min-size 11 --max-size 11 --fp-size 8 --proposed \
    --shard $i/6 --verdicts "$out/v11-$i.tsv" &
done; wait
python3 experiments/small-census/xcheck.py "$out"/v10.tsv "$out"/v11-*.tsv
python3 experiments/small-census/xcheck.py --frontier 11 | diff - experiments/small-census/frontier-11.txt
```

The first run takes about six minutes and each size-11 shard about three. Each census run ends with a
JSON status: `UNKNOWN` means no conflict and some operators unsettled, `FAIL` would mean
contradictory certificates. Shard 3 reports the two operators of §4 as unsettled. The cross-check
prints PASS when every decision of the simple tests agrees with the census.
