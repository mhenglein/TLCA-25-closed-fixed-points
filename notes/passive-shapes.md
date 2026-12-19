# Rigid shapes of iterates

Exploratory note for [#154](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/154) and
[#156](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/156), 19 December 2026. Scopes:
[#154](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/154#issuecomment-7861909824),
[#156](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/156#issuecomment-7863299075),
[corrections](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/154#issuecomment-7863899612).
Base `daee69f` on `codex/tlca-25-20261214`. Scripts: [census.py](../experiments/small-census/census.py),
certificate SHAPE, and [forms12.py](../experiments/small-census/forms12.py) for the hand proofs of §6.
Unsettled operators of size 12: [unsettled-12.txt](../experiments/small-census/unsettled-12.txt).
Review: [passive-shapes-12.md](../reviews/passive-shapes-12.md). Companion: the
[small-operator census](small-census.md).

**Status.** Two ordinary proofs (Theorems R and K), a bounded census of every closed β-normal
operator through size 12, and hand proofs for the 39 operators of size 12 that the census leaves
open or undecided (§6). Eight of those proofs come from a review on #154. The independent tests of
the census cross-check agree with all 34,785 size-12 verdicts they decide, and a script checks the
first iterates of every hand induction. An [independent reading](../reviews/passive-shapes-12.md)
agrees with the counts of §§1–6 and checks the open reductions of §6 in Lean. This version applies
its three qualifications. [Q001](../research/questions/Q001.md) remains open.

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
- Hand proofs give all 39 remaining operators infinitely many classes (§6). The
  [one-zero theorem](one-zero-anchor.md) settles the 8 whose second iterates do not normalize, in
  a [review on #154](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/154#issuecomment-7862790304).
  Inductions on Fⁿ z, on its form or on its values at a family of arguments, settle 28 through the
  counting step of the census. One more reduces to an operator of size 11 by T-EVAL. The 2 with a
  normal fixed point also have the fixed point Θ F, which has a head normal form but no normal
  form.
- So every closed β-normal operator of size at most 12 has one fixed class or infinitely many, and
  the census together with §6 says which. At size 12, 9,747 have one class and 25,421 infinitely
  many. The [audit of size 12](../reviews/operator-twelve.md) reaches the same totals and also
  settles every operator with redexes. So every representative of an operator with a finite count
  above one has at least 13 nodes.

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
The two operators of size 12 with only the dichotomy are λx y.y (x x (λz.y y)) and λx y.y (x x
(λz.y) x). The census finds normal fixed points for them, so Intrigila and Biasone give one class or
infinitely many. Both have infinitely many, as the end of this section shows. The shape test runs at
most 12 exact steps and closes at most 60 shapes with the vacuous constant. Each normalization stops
after 2,000 steps or 600 nodes. The cross-check reproduces 34,785 of the size-12 verdicts with the
audit's generator and simple tests, without disagreement.

The 37 unsettled operators of size 12 fall into three groups. Below, p is the fresh variable, to
keep z free for the operators' binders.

**No normal second iterate (8).** In all eight, F p is normal and F² p has no normal form. In
λx y.y y (x x) (λz.y), F p = λy.y y (p p) (λw.y) and F p (F p) →β F p (F p) (p p) (λw.F p). So
F p (F p) has no head normal form, and F² p, which contains it, has no normal form. The same holds
for λx y.y y (x x (λz.y)), λx y.y y (λz.y) (x x), λx y.y (λz.y y) (x x), λx y.y (λz.y) (y (x x))
and λx y.y (λz.y) y (x x). In λx y.y (x x) (λz.y y) and λx y.y (x x) (y (λz.y)) the term F p (F p)
has a head normal form, but F p (F p) recurs inside it. In all eight, x occurs only in x x. So
T-SELF of the census transfers the problem to G = λa.B B, where B is the body with a in place of
x x. G applied to a fresh variable has no normal form, and Lemma O does not apply. A
[review on #154](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/154#issuecomment-7862790304)
proves that all eight have infinitely many classes, using the
[one-zero theorem](one-zero-anchor.md#1-the-tests). G Ω has no abstraction reduct, while at a
suitable closed argument the relevant part of G exposes a binder. The review also corrects an
earlier version of this paragraph, which claimed that no value of G has a normal form. In the last
two, G K(K(K(I))) reduces to I, where K(U) = λz.U and I = λv.v. The
[review of §6](../reviews/passive-shapes-12.md#eight-divergent-cases) writes these proofs out.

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
λx y.y (x x) (λz.y) x. Their iterates keep growing. Only λx y.y (x x) (x (λz.y)) has an F⁴ p
without normal form. The other twenty yield to inductions on the form of Fⁿ p. They use three facts
about a normal term M and a variable y.

- (N) If N is normal and neutral, M[y := N] is normal, since a neutral term in head position
  creates no redex.
- (V) If N is normal and neutral and z is not free in N, then M[y := λz.N] has a normal form. Each
  call y A₁ … Aₖ with k ≥ 1 becomes N A₂′ … Aₖ′, again neutral, where Aᵢ′ is the normal form of
  Aᵢ[y := λz.N].
- (P) If y never occurs applied in M, then M[y := V] is normal for every normal V.

An earlier version of this note settled five of the twenty:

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

In the table below, G stands for Fⁿ⁻¹ p, with F⁰ p = p. Rows 9 to 15 also use Cₙ, the normal form of
G G, which has only p free. The other rows do not use it, and there G G need not have a normal form:
in row 4, F p (F p) →β F p (F p) M₁[y := F p]. Each row gives the form of Fⁿ p for n ≥ 1, which
holds at n = 1 with C₁ = p p. Given the forms up to n, unfold Fⁿ⁺¹ p →β λy.U[x := Fⁿ p], where U is
the body of F, and reduce the calls of Fⁿ p innermost first. The last column gives the new part of
Fⁿ⁺¹ p, and its slot G holds Fⁿ p. Each Fⁿ p contains p, in Mₙ in rows 1 to 4 and in G in the
other rows. In rows 9 to 15 each Cₙ is neutral with head p.

| | Operator | Fⁿ p | Next part |
|---|---|---|---|
| 1 | λx y.y (x (x (x (λz.y)))) | λy.y Mₙ | Mₙ₊₁ = y Mₙ Mₙ[y := y Mₙ] |
| 2 | λx y.y (x (x (λz.y) x)) | λy.y Mₙ | Mₙ₊₁ = y (Fⁿ p) Mₙ[y := y (Fⁿ p)] |
| 3 | λx y.y (x (x (λz.y)) x) | λy.y Mₙ | Mₙ₊₁ = y Mₙ (Fⁿ p) |
| 4 | λx y.y y (x (x (λz.y))) | λy.y y Mₙ | Mₙ₊₁ = T T Mₙ[y := T], T = y Mₙ[y := λz.y] |
| 5 | λx y.y (x (x (λz.y))) x | λy.y Mₙ G | Mₙ₊₁ = y G Mₙ[y := y G] G |
| 6 | λx y.y x (x (λz.y y)) | λy.y G Mₙ | Mₙ₊₁ = y y Mₙ[y := λz.y y] |
| 7 | λx y.y x (x (x (λz.y))) | λy.y G Mₙ | Mₙ₊₁ = T G Mₙ[y := T], T = y Mₙ[y := λz.y] |
| 8 | λx y.y (x x (λz.y)) x | λy.y Dₙ G | Dₙ₊₁ = D′ Dₙ[y := D′] G G (λz.y), D′ = Dₙ[y := Fⁿ p] |
| 9 | λx y.y (x x) (λz.y) x | λy.y Cₙ (λz.y) G | Cₙ₊₁ = Cₙ Cₙ (λz.Cₙ) G (λz.Fⁿ p) G |
| 10 | λx y.y (x x) x (λz.y) | λy.y Cₙ G (λz.y) | Cₙ₊₁ = Cₙ Cₙ G (λz.Cₙ) G (λz.Fⁿ p) |
| 11 | λx y.y (λz.y) (x x) x | λy.y (λz.y) Cₙ G | Cₙ₊₁ = Cₙ (λz.Cₙ) Cₙ G G Cₙ G |
| 12 | λx y.y (λz.y) x (x x) | λy.y (λz.y) G Cₙ | Cₙ₊₁ = Rₙ₋₁ G Cₙ Cₙ G Cₙ |
| 13 | λx y.y x (x x (λz.y)) | λy.y G (Cₙ (λz.y)) | Cₙ₊₁ = Cₙ (Cₙ (λz.G)) (Cₙ (λz.Fⁿ p)) |
| 14 | λx y.y x (x x) (λz.y) | λy.y G Cₙ (λz.y) | Cₙ₊₁ = Cₙ Cₙ (λz.G) Cₙ (λz.Fⁿ p) |
| 15 | λx y.y x (λz.y) (x x) | λy.y G (λz.y) Cₙ | Cₙ₊₁ = Cₙ (λz.G) Cₙ (λz.Fⁿ p) Cₙ |

Two rows show the computations. In row 1, Fⁿ p (λz.y) →β y because λz.y discards Mₙ. Then
Fⁿ p y →β y Mₙ and Fⁿ p (y Mₙ) →β y Mₙ Mₙ[y := y Mₙ], which is normal by (N). In row 9,
Fⁿ p V →β V Cₙ (λz.V) G for every V, so

    Fⁿ p (Fⁿ p) →β Fⁿ p Cₙ (λz.Fⁿ p) G →β Cₙ Cₙ (λz.Cₙ) G (λz.Fⁿ p) G,

which is normal and neutral with head p. Rows 4 and 7 also use (V) with N = y, and row 6 with
N = y y. In these three rows read the recurrence up to normalization: Mₙ[y := λz.y] and
Mₙ[y := λz.y y] stand for their normal forms, which exist by (V), although the displayed terms may
still contain redexes. In row 8, Dₙ is neutral with head p, and y occurs in it only as the body of
λz.y. So (P) applies to Dₙ[y := Fⁿ p] and to Dₙ[y := D′].

In rows 12 to 15 the head becomes an earlier iterate, and the computation descends to p. In row 12,
Fᵏ p (λz.Fᵏ p) →β Fᵏ p (Fᵏ⁻¹ p) Cₖ, which reduces to Fᵏ⁻¹ p (λz.Fᵏ⁻¹ p) (Fᵏ⁻¹ p) Cₖ Cₖ. So its normal
form Rₖ satisfies R₀ = p (λz.p) and Rₖ = Rₖ₋₁ (Fᵏ⁻¹ p) Cₖ Cₖ. In rows 13 to 15, Fᵏ p (Fᵏ p) reduces
to Fᵏ⁻¹ p (Fᵏ⁻¹ p) applied to two or four more arguments. In row 14, for instance,
Fᵏ p V →β V (Fᵏ⁻¹ p) Cₖ (λz.V), so

    Fᵏ p (Fᵏ p) →β Fᵏ p (Fᵏ⁻¹ p) Cₖ (λz.Fᵏ p) →β Fᵏ⁻¹ p (Fᵏ⁻¹ p) Cₖ (λz.Fᵏ⁻¹ p) Cₖ (λz.Fᵏ p).

By induction on k, Cₖ₊₁ is Cₖ applied to these arguments.

So in all twenty, every Fⁿ p has a normal form containing p, and Lemma O gives infinitely many
classes. The script [forms12.py](../experiments/small-census/forms12.py) checks every form and
every recurrence of the table against the actual normal forms of the iterates. It goes through
F⁵ p, except in rows 1, 4 and 7, where it stops at F⁴ p because F⁵ p passes 60,000 nodes.

**λx y.y (x x) (x (λz.y)).** Here F³ p = λy.y C (y y), where C is the normal form of
F² p (F² p). So F³ p (F³ p) →β C C (C C) (F³ p (F³ p)), and F⁴ p has no normal form. Fixed points
are simpler. If X =β F X, then X V =β V (X X) (X (λz.V)) for every V. This gives X (λz u.y) =β y,
then X (λz.y) =β y y, and so X =β λy.y (X X) (y y). Conversely, every fixed point X of
λx y.y (x x) (y y) satisfies X (λz.y) =β y y and is therefore a fixed point of F. This is T-EVAL of
the census, unfolding only the call x (λz.y). The census script also unfolds x x, so it misses
this case. GUARD gives λx y.y (x x) (y y), of size 11, infinitely many classes, so F has infinitely
many too.

**The two operators with a normal fixed point.** λx y.y (x x (λz.y y)) has the normal fixed point
N = λy.y (λa b.a), and λx y.y (x x (λz.y) x) has N = λy.y (λa b c.a). Let X = Θ F, with Turing's
Θ = A A and A = λa b.b (a a b), so that X head-reduces to F X. In the first operator, X X
head-reduces to X W with W = X X (λz.X X), and then to X X (λz.X X) (X X (λz.W W)). The second
operator behaves the same way. So head reduction of X X never ends and X X has no head normal form.
Then X head-reduces to λy.y (X X (λz.y y)), or to λy.y (X X (λz.y) X), and has the Böhm tree
λy.y ⊥. So X has a head normal form but no normal form, and X ≠β N because N is normal. A normal
fixed point allows only one class or infinitely many, by Intrigila and Biasone, so both operators
have infinitely many.

The script also replays the computations of the last two paragraphs. Six deliberately wrong
variants of it fail. The first version missed one of them, which builds Θ from another operator, so
the script now also checks that Θ F reduces to F (Θ F).

With these proofs, every closed β-normal operator of size at most 12 has one class or infinitely
many, and the census with this section says which. At size 12, 9,747 have one class and 25,421
infinitely many.

## 7. Limits

- Theorem R decides an operator only when its exact shapes lose the constant or repeat, and
  Theorem K only when a closed set of shapes is found. Neither tracks a variable bound by F inside
  the arguments of a constant, so growth around such variables defeats both. The inductions of §6
  follow the whole iterate, or the iterate applied to a family of arguments, by hand.
  [forms12.py](../experiments/small-census/forms12.py) checks only their first iterates.
- Lemma O needs every iterate to have a normal form. That fails for the first group and for
  λx y.y (x x) (x (λz.y)), which need the one-zero theorem and T-EVAL instead. The
  [review of §6](../reviews/passive-shapes-12.md#eight-divergent-cases) writes out the proofs for
  the first group.
- Every bound is finite and only finds certificates. An unsettled operator lacks a certificate,
  which says nothing about its count. By [C006](../research/claims/C006.md) every solution of a
  finite counterexample generates every closed term, so certificates of this kind cannot by
  themselves exclude one.
- The verdicts rest on the Python normalizer and the implementation of α and resolution. The
  cross-check is independent only for the verdicts that its simple tests decide.
- This note covers only normal operators. The [audit of size 12](../reviews/operator-twelve.md)
  settles the operators of size 12 with redexes.

## 8. Implications and next question

Every closed β-normal operator through size 12 has one or infinitely many fixed classes. Through
size 10 the census settles them all, and at sizes 11 and 12 short hand proofs settle the rest. So a
normal operator with a finite count above one would have size at least 13. With the
[review of size 11](../reviews/operator-eleven.md) and the [audit of size 12](../reviews/operator-twelve.md),
which cover operators with redexes, every representative of such an operator has at least 13 nodes.

Beyond the census, the proofs at size 12 use four arguments:
- the counting step, Lemma O, after an induction on the form of the iterates;
- T-EVAL, with a choice of which calls to unfold;
- the one-zero theorem after T-SELF;
- a fixed point without normal form beside a normal one.

The forms in the table of §6 do not describe families of arguments, as in the class 𝒫 of #154.
They describe the whole iterate, with slots for the previous iterate and for its self-application.
Every step of those inductions uses only (N), (V) and (P), so a script could guess the forms from
the first iterates and then check the step symbolically.

**Next question.** Can a certificate guess forms like those of §6 from the first iterates, check the
induction step with (N), (V) and (P), and so leave few of the size-13 normal operators unsettled?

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
[census note](small-census.md#commands) cover sizes up to 11, and their outputs do not change. The
checks of §6 take about fifteen seconds and also end with PASS:

```sh
python3 experiments/small-census/forms12.py
```
