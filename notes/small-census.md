# Small-operator census

Exploratory note for [#153](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/153) under
[#140](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/140). Base `cf026cc` on
`codex/tlca-25-20261214`. Script: [census.py](../experiments/small-census/census.py). Undecided
operators of size 10: [frontier-10.txt](../experiments/small-census/frontier-10.txt).

**Status.** A diagnostic census plus three small results proposed here: Lemma P, Lemma V and
Transfer T. They need an independent reading before any record cites them. Nothing here addresses
the finite case in general (see [Limits](#6-limits)).

## Result

- Every closed β-normal operator of size at most 9 has exactly one or infinitely many closed fixed
  classes. The proof combines C002, C004, C017 and C024 with §4 and the twelve short arguments in
  §5.
- Established results alone leave 10 operators of size 8 and 44 of size 9 undecided. Among them are
  λx y z.z (x z), λx y z.y (x y) and λx y.y (λz.x y).
- Of the 2549 operators of size 10, 59 remain undecided. Another 7 have a normal fixed point, so
  Intrigila and Biasone give one or infinitely many classes, but the census does not decide which.
- No operator received both verdicts.

## 1. Question

Which small closed operators do the established results leave undecided? A finite counterexample
would appear among the undecided operators at some size. Small undecided operators are also cheap
test cases for the routes in #149 to #152. By [C003](../research/claims/C003.md) every operator has a
β-normal operator with an equivalent fixed-point problem, so normal operators lose no generality.
That encoding is large, however, so small sizes say nothing directly about its universal family.

## 2. Method

The script enumerates closed β-normal terms by size, with |x| = 1, |λM| = 1 + |M| and
|M N| = 1 + |M| + |N|. Sizes 1 to 10 contain 0, 1, 2, 4, 10, 25, 72, 223, 728 and 2549 operators.
Each operator F receives every certificate that applies.

| Certificate | Hypothesis | Verdict |
|---|---|---|
| CONST | F = λx.M with x not free in M | one |
| [C002](../research/claims/C002.md) | F = λx y₁…yₖ.x M₁…Mₙ | infinitely many |
| [C017](../research/claims/C017.md) | F is a λI-term | infinitely many |
| [C024](../research/claims/C024.md) | x occurs at most once in the body and inner binders are affine | one if some Fⁿ p loses p for n ≤ 6; infinitely many if x occurs once and is never applied |
| [C004](../research/claims/C004.md) | two normal fixed points among the closed normal terms of size ≤ 8, or Y F differs from the only one on a certified finite view | infinitely many |
| IB | a normal fixed point exists | one or infinitely many (Intrigila and Biasone) |
| P, V, T | §4, only with `--proposed` | infinitely many, or the count of a smaller operator |

Bounded searches only find certificates. An undecided operator lacks a certificate, which says
nothing about its count.

## 3. Counts

| Size | Operators | Undecided by established results | One | Infinitely many | One or infinitely many only | Undecided with §4 | Undecided after §5 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2–7 | 114 | 0 | 42 | 72 | 0 | 0 | 0 |
| 8 | 223 | 10 | 73 | 148 | 0 | 2 | 0 |
| 9 | 728 | 44 | 229 | 489 | 0 | 10 | 0 |
| 10 | 2549 | 209 | 751 | 1732 | 7 | 59 | not attempted |

The columns *One* to *Undecided with §4* come from a run with `--proposed`. The size-1 row is empty
because no closed term has size 1.

## 4. Results proposed here

Throughout, F = λx y₁…yₘ.T is closed and β-normal, T is not an abstraction, x is free in T,
B = λy₁…yₘ.T and D = λd p.F (d d p). For every closed N, D D N →β F (D D N), so D D N is a closed
fixed point.

**Lemma V.** Suppose every occurrence of x in T heads a maximal application x v₁…vₖ, with k ≥ 0,
whose arguments are variables other than x. Then F has infinitely many closed fixed classes.

**Lemma P** is the case k = 0: x occurs in T and is never applied.

*Proof.* If x is the head of T, C002 applies. Otherwise T has a variable yⱼ at its head. Let p be
fresh, D′ = λd p.B[x := d d p] the normal form of D, and call a reduct of E E′ q, with E and E′
each D or D′, a q-unit.

1. *Redexes.* Every redex in a reduct of D D p has one of four forms: E E′, which yields λp′.K; the
   application of such a λp′.K to the unit's parameter; F u, where u is a unit or the term d d p′
   inside a copy of D; or a copy of B, with units at the positions of x, applied to variables. The last form arises because a unit at a
   position of x receives the arguments v₁…vₖ. Instantiating the leading binders by variables only
   renames, and T is normal with a variable head, so no new redex appears. When k < m the remaining
   λyₖ₊₁…yₘ stands where a maximal application stood, so nothing applies it. Inner abstractions of
   T keep argument positions under variable heads.
2. *Persistence.* Contracting E E′ copies d. Contracting λp′.K keeps the parameter because p′ occurs
   in K. Contracting F u keeps u because x occurs in T. Instantiating a copy of B can erase only a
   variable bound in some copy of T, never p. So every reduct of D D p contains p. It occurs only as
   the last argument of E E′ or of λp′.K, never in function position.
3. *Inert markers.* For closed β-normal c, the reducts of D D c are exactly the terms R[p := c] for
   reducts R of D D p. No redex lies in c, and none is created by c, because c is normal and never
   applied.
4. *Closed subterms.* A closed subterm of a reduct of D D p is D, D′, E E′, F, some λp′.K or a closed
   subterm of a copy of T. Units contain their parameter free, so the last kind are closed subterms
   of T itself, all smaller than F. Let cᵢ = λa b.aⁱ b with i ≥ 1 and |cᵢ| = 2i + 3 > |F|. No closed
   subterm of a reduct is cᵢ. Under two binders cᵢ is an application headed by its first binder.
   Under two binders D has the abstraction F at its head. D′ there has an abstraction or a term
   containing (d d) p′, whose function part is an application. F there has head y₁ or is an
   abstraction, or F has a single binder. Every λp′.K has one binder above an application, a head
   y₁ or an abstraction under two binders. E E′ is an application.
5. *Distinctness.* Suppose D D cᵢ =β D D cⱼ. Confluence gives reducts R and R′ of D D p with
   R[p := cᵢ] ≡ R′[p := cⱼ]. Choose an occurrence of p in R. At the same position R′ has p, which
   gives i = j. Otherwise the position lies inside an occurrence of p in R′, which makes the closed cᵢ
   a proper subterm of cⱼ; those are open. Otherwise R′ has a subterm S ≠ p there with
   S[p := cⱼ] ≡ cᵢ. If S contains p then cⱼ is a proper subterm of cᵢ. If not, S ≡ cᵢ is a closed
   subterm of a reduct, which step 4 excludes. ∎

**Transfer T.** If F = λx y.M with y not free in M, then S(F) is in bijection with S(G) for
G = λw.M[x := λy.w].

*Proof.* F X =β λy.M[x := X]. If F X =β X, put W = X I. Then X =β λy.W and
W =β M[x := λy.W] =β G W. Conversely, if G W =β W then F (λy.W) =β λy.M[x := λy.W] =β λy.W. The
maps X ↦ X I and W ↦ λy.W are inverse between the two fixed sets. ∎

The census applies T up to three times and then certifies the normal form of G.

## 5. The twelve remaining operators of size at most 9

Each case gives a pair of maps that are inverse between S(F) and the fixed set of a decided operator.
Below, K = λa z.a. Both λa z₁…zₖ.a and λw z₁…zₖ z₁′…zₖ′.w w have infinitely many classes by C002.
Every equation was checked in both directions; this is what makes the maps inverse.

**Self-application.** For F = λx y z₁…zₖ.y (x x) put W = X X. A fixed point satisfies
W = λz₁…zₖ.X W = λz₁…zₖ z₁′…zₖ′.W W and X = λy z₁…zₖ.y W. So X ↦ X X and W ↦ λy z₁…zₖ.y W are
inverse onto S(λw z₁…zₖ z₁′…zₖ′.w w). This covers λx y z.y (x x) at size 8 and λx y z u.y (x x) at
size 9.

**Evaluation at a closed argument.** Put A = X N for the closed N shown.

| Operator | A | Equation | X recovered as |
|---|---|---|---|
| λx y z.y (x (λu.u)) | X I | A = λz.A, a fixed point of K | λy z.y A |
| λx y.y (λz.x (λu.u)) | X I | A = λz.A | λy.y (λz.A) |
| λx y.y (x (λz u.z)) | X K | A = λu.A | λy.y A |
| λx y.y (λz u.x x) | X X | A = λu.A | λy.y (λz u.A) |
| λx y z.y (λu.x x) | X X | A = λz z′.A, a fixed point of λa z z′.a | λy z.y (λu.A) |

For example, in the first row X I = λz.I (X I) = λz.X I. Conversely, for A = λz.A the term
X = λy z.y A satisfies F X = λy z.y (λz′.I A) = λy z.y A = X, and X I = λz.A = A.

**A constant argument.** Here x is applied to a constant function returning x.

| Operator | Identity of fixed points | Same fixed set as |
|---|---|---|
| λx y.y (x (λz.x)) | X (λz.X) = X | λx y.y x (λI) |
| λx y z.y (x (λu.x)) | X (λu.X) = λz.X | λx y z.y (λu.x) (Lemma P) |
| λx y.y (λz.x (λu.x)) | X (λu.X) = X | λx y.y (λz.x) (Lemma P) |
| λx y.y (x (λz u.x)) | X (λz u.X) = λu.X | λx y.y (λu.x) (Lemma P) |

The identity holds for the fixed points of both operators in each row, so the two fixed sets are
equal. In the first row, X = λy.y (X (λz.X)) gives X (λz.X) = (λz.X) (X (λz.X)) = X and hence
X = λy.y X. Conversely, X = λy.y X gives X (λz.X) = (λz.X) X = X.

**Passive instantiation.** In λx y z.z (x (λu.y)) the argument of x is not a variable, but y never
occurs in function position. The proof of Lemma V goes through. Instantiating y by λu.N creates no
redex and erases nothing. Its binders nest into λu.λu.…y, where the innermost y is bound by a copy
of B that is never applied, so no new closed subterm appears. Hence infinitely many classes.

## 6. Limits

- Lemma V does not reach the universal family λx y.y (x P Qₑ) of C003, where x is applied to closed
  abstractions. By [C006](../research/claims/C006.md), every solution of a finite counterexample
  generates every closed term. An argument from a missing marker therefore decides particular
  operators and cannot exclude a finite counterexample by itself, as #152 also notes.
- Every undecided operator of size 10 applies x to a non-variable or to x itself. No normal fixed
  point of size at most 8 was found for the 59 undecided ones. That does not mean none exists.
- C024's iterate test stops at n = 6. C004 searches normal fixed points up to size 8 and certified
  views to depth 3. Larger bounds may decide more operators.

## 7. Next tests

1. Mechanize the evaluation and constant-argument transfers of §5. For each closed subterm N of F,
   unfold X N with the fixed-point equation, then check both directions. Run this on the 59 operators.
2. Prove passive instantiation in general. Allow any argument at a position whose binder never
   occurs in function position, then bound the closed subterms of reducts.
3. Extend the census to size 11 (9254 operators) and report the smallest operator that resists all
   of the above. A small resistant operator is a concrete target for #149 to #152.
4. Review Lemma V and Transfer T independently before any record cites them.

## Reproduce

```
python3 experiments/small-census/census.py --max-size 10 --fp-size 8 --proposed
python3 experiments/small-census/census.py --max-size 10 --fp-size 8
```

Each run takes about four minutes. The final line is a JSON status. `UNKNOWN` means no conflict and
some operators undecided; `FAIL` would mean contradictory certificates.
