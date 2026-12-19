# Rigid shapes of iterates

Exploratory note for [#154](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/154),
19 December 2026. [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/154#issuecomment-7861909824).
Base `b511f1b` on `codex/tlca-25-20261214`. Script: [census.py](../experiments/small-census/census.py),
certificate SHAPE. Unsettled operators of size 12:
[unsettled-12.txt](../experiments/small-census/unsettled-12.txt). Companion: the
[small-operator census](small-census.md).

**Status.** Two ordinary proofs (Theorems R and K), hand inductions for thirteen operators (§6), and a
bounded census of every closed β-normal operator through size 12. The independent tests of the
census cross-check agree with all 34,785 size-12 verdicts they decide. The theorems and §6 need an
independent reading before any record cites them. [Q001](../research/questions/Q001.md) remains open.

## Result

- Normalize F applied to a *shape*, a normal term over constants that stand for rigid parts. Then
  replace the rigid parts of the result by constants again. If the shapes lose their constants, a
  power of F is constant and F has one fixed class. If they repeat while keeping a constant, every
  Fⁿ z has a normal form containing z, and F has infinitely many (Theorem R). Theorem K adds a
  constant for rigid terms under vacuous binders.
- The test agrees with every other certificate through size 12. It certifies all 9,747 operators of
  size 12 with one class, each through a constant power F, F², F³ or F⁴, and 7,384 of the 25,382
  with infinitely many. At size 11 it certifies all 2,665 with one class and 2,238 of the 6,587
  with infinitely many.
- It settles 11 of the 48 size-12 operators that the census left unsettled before. Now 37 of the
  35,168 normal operators of size 12 are unsettled, and two more have a normal fixed point, so one
  class or infinitely many. No operator receives both verdicts.
- Hand inductions show that 13 of the 37 have infinitely many classes (§6). For 8 others F² z has
  no normal form, so the counting step of the census does not apply. The remaining 16 call x two
  or three times, and their iterates grow quickly.

## 1. Rigid values and shapes

A **rigid neutral** is a β-normal term z M₁…Mⱼ, j ≥ 0, whose only free variable is z. A **rigid
vacuum** is λv₁…vⱼ.N with j ≥ 1 and N a rigid neutral. Its binders are vacuous since N has no other
free variable. Both are normal and contain z.

Take two fresh variables c and k. A **shape** is a β-normal term whose free variables are among c
and k, in which k never has an operand. An **instance** of a shape replaces each occurrence of c by
some rigid neutral and each occurrence of k by some rigid vacuum. Different occurrences may receive
different terms.

**Lemma 1.** Every instance of a shape is normal. It contains z exactly when the shape contains c
or k.

*Proof.* The fillers are normal and have no free variable but z, so no binder captures anything.
A rigid neutral is not an abstraction, so a filled c creates no redex, even with operands. A rigid
vacuum is an abstraction, but k has no operand. Every filler contains z, and z occurs nowhere
else. ∎

## 2. Abstraction and resolution

Let T be normal, with free variables among c and k, where k has no operand. Its **abstraction**
α(T) is computed from the root.

1. At an application with head c and arguments M₁…Mⱼ, let i be the largest index for which
   M₁, …, Mᵢ have no free variables but c and k. Replace c M₁…Mᵢ by c and continue in the remaining
   arguments.
2. Replace an abstraction λv.P by k when the abstraction of P is c or k. Then v does not occur in P.

Elsewhere α descends into subterms. **Mode R** uses rule 1 only and **mode K** uses both.

**Lemma 2.** α(T) is a shape, and every instance of T is an instance of α(T).

*Proof.* Replacing a whole spine by a spine with the same variable head, or an abstraction without
operand by a variable, creates no redex. So α(T) is normal, and k still has no operand. For the
second claim, the instance of a subterm replaced by rule 1 is N M₁*…Mᵢ*, where N is a rigid neutral
and each Mₗ* is an instance of the shape Mₗ. By Lemma 1 it is normal, its head is z and its only
free variable is z, so it is a rigid neutral. The instance of a subterm replaced by rule 2 is λv.Q,
where Q is a rigid neutral or rigid vacuum by induction. That is a rigid vacuum. ∎

Now let T be normal with free variables among c and k, where k may have operands. A **resolution**
of T replaces every maximal application k A₁…Aᵢ with i ≥ 1, innermost first, by k or by
c A_{t+1}…Aᵢ for some 1 ≤ t ≤ i. Write Res(T) for the finite set of resolutions.

**Lemma 3.** Each resolution is normal and gives k no operand. Fill c in T by rigid neutrals and k
by rigid vacua. The result reduces to an instance of some member of Res(T).

*Proof.* A maximal application is not an operator, so replacing it by k or by an application with
head c creates no redex. For the reduction proceed from the inside. Once the arguments have reduced
to instances A₁*, …, Aᵢ*, the filler λv₁…vⱼ.N of k contracts against them. If j > i the result is
λv_{i+1}…vⱼ.N, a rigid vacuum. If j ≤ i it is N A*_{j+1}…Aᵢ*, an instance of c A_{j+1}…Aᵢ. ∎

## 3. Exact shapes

The counting step is Lemma O of the [census](small-census.md#4-the-two-operators-beyond-the-automated-certificates),
from [audit §2](../reviews/operator-audit.md#2-which-arguments-can-be-applied): if Fⁿ z has a
normal form containing z for every n, then F has infinitely many fixed classes.

**Theorem R.** Put S₀ = c and S_{n+1} = α(nf(F Sₙ)) in mode R, as long as F Sₙ has a normal form.

1. Fⁿ z has a normal form that is an instance of Sₙ.
2. If some Sₙ does not contain c, then Fⁿ is constant and F has exactly one fixed class.
3. If Sᵢ = Sⱼ for some i < j and S₀, …, S_{j−1} contain c, then F has infinitely many fixed
   classes.

*Proof.* For 1 use induction on n. The variable z is a rigid neutral, so F⁰ z is an instance of c.
Suppose Fⁿ z reduces to an instance S* of Sₙ. Rename the occurrences of c in Sₙ apart, as
c₁, …, c_p with fillers N₁, …, N_p. Renaming free variables does not change redexes, so the
reduction of F Sₙ to its normal form T applies to the renamed term and ends at the renamed T.
Substituting each Nᵢ for cᵢ preserves reduction. It gives a reduction from F S* to an instance of
T, which is normal by Lemma 1. By Lemma 2 this is an instance of S_{n+1}.

For 2, the only instance of a term without c is the term itself. So Fⁿ z reduces to the closed
normal term Sₙ, and Fⁿ X =β Sₙ for every closed X. Every fixed class is then the class of Sₙ.
Since Y F is a fixed point, exactly one class exists.

For 3, each shape determines the next, so the sequence repeats with period j − i from i on. Every
Sₙ is among S₀, …, S_{j−1} and contains c. By 1 and Lemma 1 each Fⁿ z has a normal form containing
z, and Lemma O applies. ∎

## 4. A vacuous constant

**Theorem K.** Let 𝒮 be a finite set of shapes containing c. Suppose that for each S in 𝒮 the term
F S has a normal form T, and α(R) lies in 𝒮 for every R in Res(T), in mode K. If every member of 𝒮
contains c or k, then F has infinitely many fixed classes.

*Proof.* We show that every Fⁿ z reduces to an instance of a member of 𝒮. For n = 0 take c.
Suppose Fⁿ z reduces to an instance S* of S in 𝒮, and let T be the normal form of F S. Rename the
occurrences of c and k apart as before. The reduction of F S to T applies to the renamed term, and
filling the renamed constants turns it into a reduction from F S* to T filled with rigid neutrals
and rigid vacua. In T, k may have operands. By Lemma 3 the filled T reduces to an instance of some
R in Res(T), which is normal by Lemma 1. By Lemma 2 it is an instance of α(R), which lies in 𝒮.
Each member of 𝒮 contains c or k, so this normal form contains z. Lemma O applies. ∎

Theorem K certifies only the infinite count. Resolution keeps every possible number of vacuous
binders, so a resolution without constants need not occur in any actual iterate.

## 5. Examples

**λx y.y (x (λz.y)).** F c = λy.y (c (λz.y)). The argument of c contains y, so S₁ is this term.
Then F S₁ = λy.y (S₁ (λz.y)) →β λy.y ((λz.y) (c (λw z.y))) →β λy.y y, without c. So F² is
constant, as audit §2 notes.

**λx y.y y y (x (λz.y)).** The shapes are λy.y y y (c (λz.y)), then
λy.y y y (y (λz.y) (c (λz u.y))) and λy.y y y (y (λz.y) (y (c (λz u v.y)))). The next one,
λy.y y y (y (λz.y) (y y)), has no c, so F⁴ is constant. This is the only operator through size 12
that needs a power above three.

**λx y.y (x (λz.y)) (x x).** F c = λy.y (c (λz.y)) (c c), and rule 1 gives
S₁ = λy.y (c (λz.y)) c. In nf(F S₁) the first argument of y becomes y c, since S₁ (λz.y) passes c
to the constant function λz.y. The second argument becomes an application with head c and closed
arguments. So S₂ = λy.y (y c) c, and F S₂ has the same shape. The count is infinite.

**λx y.y (x (λz u v.z) x).** S₁ = λy.y c. Then F S₁ →β λy.y (λv.c), and rule 2 gives S₂ = λy.y k.
Next F S₂ →β λy.y (λv.k), which abstracts to S₂ again. So 𝒮 = {c, λy.y c, λy.y k} satisfies
Theorem K. In the actual iterates the number of vacuous binders grows with n, so the exact shapes of
Theorem R never repeat.

## 6. Census

| Size | Operators | One | Infinitely many | One or infinitely many | Unsettled |
|---|---:|---:|---:|---:|---:|
| 1 to 10 | 3,614 | 1,095 | 2,519 | 0 | 0 |
| 11 | 9,254 | 2,665 | 6,587 | 0 | 2 |
| 12 | 35,168 | 9,747 | 25,382 | 2 | 37 |

The two unsettled operators of size 11 are those of census §4, which have infinitely many classes.
The two operators of size 12 with only the dichotomy are λx y.y (x x (λz.y y)) and
λx y.y (x x (λz.y) x). The census finds normal fixed points for them, so Intrigila and Biasone give
one class or infinitely many. The shape test runs at most 12 exact steps and closes at most 60
shapes with the vacuous constant. Each normalization stops after 2,000 steps or 600 nodes. The
cross-check reproduces 34,785 of the size-12 verdicts with the audit's generator and simple tests,
without disagreement.

The 37 unsettled operators of size 12 fall into three groups. Below, p is the fresh variable, to
keep z free for the operators' binders.

**No normal iterate (8).** In λx y.y y (x x) (λz.y), F p = λy.y y (p p) (λw.y) and
F p (F p) →β F p (F p) (p p) (λw.F p). So F p (F p) has no head normal form, and F² p, which
contains it, has no normal form. The same holds for λx y.y y (x x (λz.y)), λx y.y y (λz.y) (x x),
λx y.y (λz.y y) (x x), λx y.y (λz.y) (y (x x)) and λx y.y (λz.y) y (x x). In λx y.y (x x) (λz.y y)
and λx y.y (x x) (y (λz.y)) the term F p (F p) has a head normal form, but F p (F p) recurs inside
it. In all eight, x occurs only in x x. So T-SELF of the census transfers the problem to G = λa.B B,
where B is the body with a in place of x x, and no value of G has a normal form. Lemma O does not
apply.

**Abstraction arguments (8).** Each operator has the form λx y.C[x (Φ y)], where the context C is
y [ ], λz.y [ ], y (λz.[ ]) or y y [ ], and Φ y has only y free. With P₀ = a, the table gives a
family with Φ Pₖ →β Pₖ₊₁ for all k ≥ 0, where Φ b is Φ y with b for y.

| Operator | Φ b | Pₖ for k ≥ 1 | Pₖ R →β |
|---|---|---|---|
| λx y z.y (x (λu v.y u)) | λu v.b u | λu v₁…vₖ.a u | λv₁…vₖ.a R |
| λx y z.y (x (λu.y (λv.u))) | λu.b (λv.u) | λu.a (λv₁…vₖ.u) | a (λv₁…vₖ.R) |
| λx y.y (x (λz u v.y z)) | λz u v.b z | λz u₁…u₂ₖ.a z | λu₁…u₂ₖ.a R |
| λx y.y (x (λz u.y (λv.z))) | λz u.b (λv.z) | λz u₁…uₖ.a (λv₁…vₖ.z) | λu₁…uₖ.a (λv₁…vₖ.R) |
| λx y.y (x (λz.y (λu v.z))) | λz.b (λu v.z) | λz.a (λu₁…u₂ₖ.z) | a (λu₁…u₂ₖ.R) |
| λx y.y (λz.x (λu v.y u)) | λu v.b u | λu v₁…vₖ.a u | λv₁…vₖ.a R |
| λx y.y (λz.x (λu.y (λv.u))) | λu.b (λv.u) | λu.a (λv₁…vₖ.u) | a (λv₁…vₖ.R) |
| λx y.y y (x (λz.y y)) | λz.b b | λz.a a | a a |

In the first seven rows, Pₖ R has a normal form containing R for every normal R. In the last row
C = y y [ ], and Pₖ Pₖ R reduces to a a R. So in every row, C[R] with y replaced by Pₖ has a normal
form containing R.

**Claim.** For all n, k ≥ 0, Fⁿ p Pₖ has a normal form containing p. Hence each operator has
infinitely many fixed classes.

*Proof.* Induction on n, for all k at once. The term p Pₖ is normal. Next,
Fⁿ⁺¹ p Pₖ →β C′[Fⁿ p (Φ Pₖ)] →β C′[Fⁿ p Pₖ₊₁], where C′ is C with Pₖ for y. By induction
Fⁿ p Pₖ₊₁ has a normal form Q containing p, and C′[Q] has a normal form containing Q. Finally
Fⁿ⁺¹ p →β λy.C[Fⁿ p (Φ y)], and Φ y is P₁ with y for a. So Fⁿ⁺¹ p has the normal form λy.C[Q′],
where Q′ is the normal form of Fⁿ p P₁ with y for a and contains p. Lemma O applies. ∎

This is the induction of census §4, which settles the two operators of size 11 in the same way.
The [review of size 11](../reviews/operator-eleven.md) confirms those two by a second route: there
Φ preserves injective maps, so no power erases the input, and C024 applies.

**Several calls (21).** The other 21 operators call x two or three times: in separate arguments, as
in λx y.y (x (λz.y)) (x y), nested, as in λx y.y (x (x (λz.y y))), or with x as an argument, as in
λx y.y (x x) (λz.y) x. The normalizer computes F p, F² p and F³ p for all of them, with up to 344
nodes, and F⁴ p for all but λx y.y (x x) (x (λz.y)), with up to 4,756 nodes. Their shapes keep
growing within the bounds. Five of them still yield to short inductions, which the normalizer
confirms through F⁶ p.

- λx y.y (x (λz.y)) (x y). Here F A b →β b (A (λz.b)) (A b). For a variable a, the terms
  Fⁿ p a and Fⁿ p (λz.a) have normal forms containing p. At n = 0 they are normal, and

      Fⁿ⁺¹ p a →β a (Fⁿ p (λz.a)) (Fⁿ p a),    Fⁿ⁺¹ p (λz.a) →β a (Fⁿ p (λz.a)).

  So Fⁿ⁺¹ p →β λy.y (Fⁿ p (λz.y)) (Fⁿ p y) has a normal form containing p.
- λx y.y (x (x (λz.y y))), λx y.y (x (x (λz.y) y)) and λx y.y (x (y (x (λz.y)))). For n ≥ 1,
  Fⁿ p has a normal form λy.y Mₙ with p in Mₙ. This holds for F p. Given it for n, the term
  Fⁿ p (λz.b) reduces to b, since λz.b discards Mₙ. So Fⁿ⁺¹ p reduces to λy.y (Fⁿ p (y y)), and
  Fⁿ p (y y) →β y y Mₙ[y := y y], which is normal because y y is neutral.
- λx y.y (x (x (λz.y))) y. The same argument with Fⁿ p = λy.y Mₙ y. Now Fⁿ p (λz.y) →β y (λz.y),
  and Fⁿ p (y (λz.y)) →β y (λz.y) Mₙ[y := y (λz.y)] (y (λz.y)), again normal.

In all five, Lemma O gives infinitely many classes.

## 7. Limits

- Theorem R decides an operator only when its exact shapes lose the constant or repeat, and
  Theorem K only when a closed set of shapes is found. Neither tracks a variable bound by F inside
  the arguments of a constant, so growth around such variables defeats both. The inductions of §6
  track iterates applied to families of arguments instead, and only by hand.
- Lemma O needs every iterate to have a normal form, which fails for the first group already at
  size 12.
- Every bound is finite and only finds certificates. An unsettled operator lacks a certificate,
  which says nothing about its count. By [C006](../research/claims/C006.md) every solution of a
  finite counterexample generates every closed term, so certificates of this kind cannot by
  themselves exclude one.
- The verdicts rest on the Python normalizer and the implementation of α and resolution. The
  cross-check is independent only for the verdicts that its simple tests decide.
- Operators with redexes are not covered at size 12.

## 8. Implications and next question

Every closed normal operator through size 11 has one or infinitely many classes, by the census and
§4 there. Among normal operators of size 12, a finite count above one could only occur among the 8
operators of the first group and the 16 unsettled operators of the third. The induction for the
second group is the pattern that #154 asks to mechanize, and seven of its families lie in the class
𝒫 of #154. The family of λx y.y y (x (λz.y y)) does not, since
λz.a a drops its argument. There the iterate applies each member of the family to itself. The five inductions of the third
group follow two or three argument patterns at once, which suggests a summary induction over such
patterns.

**Next question.** By T-SELF the fixed classes of λx y.y y (x x) (λz.y) correspond to those of
G = λa.B B with B = λy.y y a (λz.y), and G a has no head normal form for any a. Are Y G and Θ G
β-distinct, and do the later fixed-point combinators of Böhm's sequence give further classes?

## Commands

```sh
out=$(mktemp -d)
for i in 0 1 2 3 4 5 6 7; do
  python3 experiments/small-census/census.py --min-size 12 --max-size 12 --fp-size 8 --proposed \
    --shard $i/8 --verdicts "$out/v12-$i.tsv" &
done; wait
grep -h UNSETTLED "$out"/v12-*.tsv | cut -f4 | LC_ALL=C sort | diff - experiments/small-census/unsettled-12.txt
python3 experiments/small-census/xcheck.py "$out"/v12-*.tsv
```

Each shard takes about eleven minutes. Every census run ends with a JSON status, `UNKNOWN` when some
operators are unsettled, and the cross-check prints PASS. The commands of the
[census note](small-census.md#commands) cover sizes up to 11, and their outputs do not change.
