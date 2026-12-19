# Divergent self-calls

Exploratory note for [#158](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/158),
19 December 2026. Scope: [claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/158#issuecomment-7866005477).
Base `d8683a5` on `codex/tlca-25-20261214`. Script: [selfcall.py](../experiments/small-census/selfcall.py),
which uses [census.py](../experiments/small-census/census.py) and the parser of
[template.py](../experiments/small-census/template.py), both unchanged. Companions: the
[size-13 census](census-13.md), the [small-operator census](small-census.md) and the
[one-zero theorem](one-zero-anchor.md).

**Status.** An ordinary soundness proof that reduces the certificate to T-SELF, C002 and the
one-zero theorem, a script that searches for it, and bounded runs over every closed β-normal
operator through size 13. Not yet reviewed. [Q001](../research/questions/Q001.md) remains open.

## Result

- A *self-call certificate* applies T-SELF of the census to an operator F, but keeps the target
  G = λa.T without normalizing it. It then takes one of two routes. On route **C002**, G has a
  head normal form λa y⃗.a N⃗, and [C002](../research/claims/C002.md) applies to G. On route **ZERO**,
  rounds of weak head reduction take T to a term H A⃗ in which H reproduces itself with more
  arguments. Then every value of G is a zero, and the outputs G Ω and G K(K(I)) answer a test of
  the [one-zero theorem](one-zero-anchor.md#1-the-tests) differently. Section 2 proves both routes.
- It settles 33 of the 50 operators of size 13 without a normal F² p
  ([census-13 §3](census-13.md#3-the-124-operators)), 9 by C002 and 24 by ZERO. So 91 of the 124
  operators of size 13 remain without a certificate.
- It reproduces the eight divergent cases of size 12 in the
  [review of passive-shapes §6](../reviews/passive-shapes-12.md#eight-divergent-cases) without hand
  input, each by the review's route: rows 1–6 by ZERO, rows 7–8 by C002.
- C002 also settles the two operators with only the dichotomy that the earlier certificates leave
  open: λx y.y (x x (λz.y y)) of size 12, proved by hand in
  [passive-shapes §6](passive-shapes.md#6-census), and λx y.y (x x (λz u.y y)) of size 13. So all nine
  operators of size 13 with a normal fixed point have infinitely many classes.
- On all 186,642 closed β-normal operators of size at most 13 it certifies 21,125 operators, and
  none of the 50,776 with one class. The two erasing operators of
  [census-13 §2](census-13.md#2-cross-check), which have one class, get no certificate either.
  They are not among the 50; the issue counted them in by mistake.
- It leaves 17 of the 50 (§4). For 3 of them every value of G is a cycle with nothing to read. For
  the other 14 every value of G is an abstraction.

## 1. The certificate

Let F = λx.U be closed and normal. T-SELF ([census §3](small-census.md#3-transfers)) applies when
every occurrence of x in U lies in a call x M with one and the same first argument M, and x is the
only free variable of M. Write U = B[a := x M] with x not free in B, and

    G = λa.T,        T = B (M[x := B]).

Then X ↦ X M[x := X] and A ↦ B[a := A] are inverse bijections between the fixed classes of F and
those of G. The census normalizes G and stops when that fails within its bounds. The certificate
keeps T as it is.

A *round* is one weak head step on the whole term, followed by steps inside the arguments of its
spine. Each argument is replaced by its normal form if one is found within the bounds, and kept
otherwise. A term H *loops* if one or more rounds take it to H Y⃗ for a list Y⃗, possibly empty,
with H and its arguments unchanged. The first round needs H to be an application with an
abstraction at the head.

**Route C002.** Head reduction takes G to a head normal form λa y⃗.a N⃗. Its head is the outer
binder a.

**Route ZERO.** Rounds take T to a term H A⃗ in which H loops, H →⁺ H Y⃗. The *readings* are the
terms of Y⃗ and A⃗. From a reading R, at most four *moves* lead to a term R′. Each move is one of
these:
- *open*: weak head steps take R to an abstraction λz.R₁; continue with R₁;
- *argument*: weak head steps take R to z N₁ … Nₙ, where z is bound by an earlier opening;
  continue with one Nᵢ.

The route succeeds at R′ when two things hold. Rounds take R′[a := Ω] to a term with a looping
prefix, as above. And weak head steps take R′[a := K(K(I))] to an abstraction, where
K(K(I)) = λu v w.w.

The script tries C002 first. It then tries the readings, fewest moves first.

**Examples.** In λx y.y y (x x (λz u.y)), B = λy.y y (a (λz u.y)) and T = B B. One round takes
B B to B B (a (λz u.B)), so H = B B loops with the reading R = a (λz u.B). R[a := Ω] = Ω (λz u.…)
loops, and R[a := K(K(I))] reaches λv w.w. No move is needed. In λx y.y (x (λz.x)) (λz.y) y, two
rounds take T to H A⃗ with H looping and one argument A = λy z.z a (λu.z) z. Two openings and the
first argument of z give a. This is the path the script prints with `--operator`:
`open, open, argument 1 of 3 of a local head`.

## 2. Soundness

**Theorem.** If F gets a self-call certificate, then F has countably infinitely many fixed
classes.

By T-SELF it is enough that G has infinitely many fixed classes. On route C002 this is C002: G is
closed and β-convertible to λa y⃗.a N⃗. Route ZERO needs four lemmas. A *whnf* is an abstraction
or a term z N⃗ with a variable at the head. A *zero* is a term with no abstraction reduct.

**Lemma 1 (weak head steps).**
(a) If R →wh R′, then R[a := V] →wh R′[a := V]. If R is an application, then also R Z →wh R′ Z.
(b) Suppose M has a whnf reduct. Then every reduction from M contains at most ℓ(M) weak head
steps, where ℓ(M) is the length of the weak head reduction of M.

*Proof.* (a) The head redex (λx.P) Q of R stays at the head after a substitution for a and after
adding arguments.

(b) By the standardization theorem (Barendregt, *The Lambda Calculus*, 1984, §11.4), a standard
reduction from M to a whnf begins with the weak head reduction of M. So ℓ(M) is finite.

We show by induction on ℓ(M) that every β-step M → N gives ℓ(N) ≤ ℓ(M), and ℓ(N) = ℓ(M) − 1 for
the weak head step.
- If ℓ(M) = 0, then M is λx.P or z P⃗, and so is N.
- Otherwise M = (λx.P) Q R⃗ →wh M₁ = P[x := Q] R⃗, and ℓ(M₁) = ℓ(M) − 1. If the step contracts
  the head redex, then N = M₁. If it is inside P, Q or some Rᵢ, then N →wh N₁ = P′[x := Q′] R⃗′.
  Also M₁ →* N₁ in finitely many steps, since a step in Q may be copied. By the induction
  hypothesis along M₁ →* N₁, ℓ(N₁) ≤ ℓ(M₁). So ℓ(N) = ℓ(N₁) + 1 ≤ ℓ(M). ∎

**Lemma 2 (loops).** Suppose H loops, H →⁺ H Y⃗. Then for every term V and every list Z⃗, the term
H[a := V] Z⃗ has no whnf, so it is a zero.

*Proof.* β-reduction is closed under substitution. So by Lemma 1(a), H[V] →⁺ H[V] Y⃗[V] by rounds,
and each round still starts with a weak head step. Adding arguments keeps both kinds of step.
Repeating the loop gives a reduction

    H[V] Z⃗ →⁺ H[V] Y⃗[V] Z⃗ →⁺ H[V] Y⃗[V] Y⃗[V] Z⃗ →⁺ ⋯

with infinitely many weak head steps. By Lemma 1(b), H[V] Z⃗ has no whnf reduct. ∎

**Lemma 3 (readings).** Let V be a term and R a reading. Splitting applications whose operator is a
zero takes the output G V to R[a := V]. A move from R to R₁ matches a test of the theorem at
every V:
- if R →wh* λz.R₁, then opening R[V] gives R₁[V];
- if R →wh* z N⃗ with z ≠ a, then splitting R[V] gives each Nᵢ[V].

*Proof.* By Lemma 1(a) and closure under substitution,

    G V →β T[V] →* H[V] A⃗[V] →⁺ H[V] Y⃗[V] A⃗[V].

By Lemma 2, every prefix H[V] Y₁[V] … of this spine is a zero. So each application of the spine
splits, and the right children are the readings at V.

For an opening, R[V] →wh* λz.R₁[V] by Lemma 1(a). For an argument, R[V] →wh* z N⃗[V]. Every prefix
z N₁[V] … Nⱼ[V] is a zero, because every reduct of it has z at the head.

The rules of the theorem apply up to β, and these displays are unique up to β. Take P Q =β P′ Q′
with P and P′ zeros. Every reduct of P Q is P₁ Q₁ with P →* P₁ and Q →* Q₁, and likewise for P′ Q′.
So confluence gives P =β P′ and Q =β Q′. For λz.P =β λz.P′ the same argument gives P =β P′. ∎

**Lemma 4 (the last test).** Suppose rounds take R′[a := Ω] to a term with a looping prefix.
Then R′[a := Ω] has no abstraction reduct. If weak head steps take R′[a := K(K(I))] to an
abstraction, then R′[a := K(K(I))] has one.

*Proof.* The first term reduces to H′ A⃗′ with H′ looping, and H′ A⃗′ has no whnf by Lemma 2.
Suppose R′[Ω] had a whnf reduct. Every reduct of a whnf is a whnf. So by confluence, H′ A⃗′ would
have a whnf reduct, which is impossible. The second claim is immediate. ∎

**Proof of the theorem on route ZERO.** By Lemmas 2 and 4, applied to T and H, every value G V is
a zero. Take this test program on an output G V:
1. follow the splits of Lemma 3 to the reading R;
2. make the moves to R′;
3. try to open a lambda.

At V = K(K(I)) every step succeeds. At V = Ω the same steps are tried, and by Lemma 4 the last
opening fails. So the outputs G Ω and G K(K(I)) answer the tests of
[one-zero-anchor §1](one-zero-anchor.md#1-the-tests) differently. G takes a zero value, so by the
theorem of that note, G has countably infinitely many fixed classes. By T-SELF, so does F. ∎

Every hypothesis matters. The script's controls have one fixed class, each shown by a constant
power Fᵏ. Each control gets a false certificate when one hypothesis is dropped:
- *any head in C002*: λx y.y (x (λz u.u)), whose G has normal form λa.λu.u;
- *a loop that keeps only the head of H*: λx y.y (λz u.z z) (x x);
- *the last test without a zero at Ω*: λa.Ω ((λu z.Ω) a);
- *an opening that does not shift the index of a*: λa.Ω (λy.(λu.y Ω) a).

## 3. Results

| Size | Operators | C002 | ZERO | Among the operators the census leaves open |
|---|---:|---:|---:|---|
| ≤ 8 | 337 | 82 | 0 | – |
| 9 | 728 | 144 | 1 | – |
| 10 | 2,549 | 432 | 1 | – |
| 11 | 9,254 | 1,336 | 8 | – |
| 12 | 35,168 | 4,331 | 33 | the 8 of the review and 1 of the 2 with only the dichotomy |
| 13 | 138,606 | 14,662 | 95 | 33 of the 392 unsettled and 1 of the 9 with only the dichotomy |

Every other certificate is for an operator to which the census already gives infinitely many
classes. No operator with one class gets one. Of those 50,776 operators, 50,310 have no target. The
other 466 have a target G whose values are all abstractions.

At size 13, all 33 certificates for operators on the open list fall in the group of 50 without a
normal F² p:

| Route | Count | Operators |
|---|---:|---|
| C002 | 9 | λx y.y (λz.x x (λu.y y)), λx y.y (λz.x x (λu.y z)), λx y.y (λz.x x (λu.z y)), λx y.y (λz.x x (λu.z z)), λx y.y (λz.x x) (y (λz.y)), λx y.y (λz.x x) (λz.y y), λx y.y (x (λz.x)) (y (λz.y)), λx y.y (x x) (λz u.y y), λx y.y (x x) (λz.y (λu.y)) |
| ZERO, no move | 15 | λx y.y (y (λz u.y)) (x x), λx y.y (λz u.y y) (x x), λx y.y (λz u.y) (x x) y, λx y.y (λz.y) (y (x (λz.x))), λx y.y (λz.y) (y (λz.x x)), λx y.y (λz.y) y (x (λz.x)), λx y.y y (x x (λz u.u)), λx y.y y (x x (λz u.y)), λx y.y y (x x (λz u.z)), λx y.y y (x x) (λz u.u), λx y.y y (x x) (λz u.y), λx y.y y (x x) (λz u.z), λx y.y y (λz u.u) (x x), λx y.y y (λz u.y) (x x), λx y.y y (λz u.z) (x x) |
| ZERO, one opening | 7 | λx y.y (λz.y y) (λz.x x), λx y.y (λz.y) (λz.y (x x)), λx y.y (λz.y) y (λz.x x), λx y.y y (λz.x x (λu.y)), λx y.y y (λz.x x (λu.z)), λx y.y y (λz.x x) (λz.y), λx y.y y (λz.y) (λz.x x) |
| ZERO, three or four moves | 2 | λx y.y (x (λz.x)) (λz.y) y, λx y.y (x (λz.x)) y (λz.y) |


## 4. The 17 operators left

**Cycles without readings (3).** λx y.y (x (λz.x) (λz.y)) y, λx y.y (x (λz.x)) (λz.y y) and
λx y.y (y (λz u.y) (x x)). Here T itself loops with no new arguments, T →⁺ T. So every value of G
is an unsolvable term that returns to itself, and there is nothing to read. Through size 13, 16
more operators loop with nothing to read, such as λx y.y (x (λz.x)) y. The census settles all 16
by GUARD ([C023](../research/claims/C023.md)). The three fail its condition only at one subterm
whose binders are ignored and which does not contain x: λz.y, λz.y y and λz u.y.

**Abstraction values (14).** Every value of G is an abstraction, so neither route applies:
- two with two binders: λx y.y (λz u.y z) (x x) and λx y.y (λz u.z y) (x x);
- the twelve with three binders: λx y z.y (y (λu.y) (x x)), λx y z.y (λu.y y) (x x),
  λx y z.y (λu.y) (y (x x)), λx y z.y (λu.y) y (x x), λx y z.y y (x x (λu.y)),
  λx y z.y y (x x (λu.z)), λx y z.y y (x x) (λu.y), λx y z.y y (x x) (λu.z),
  λx y z.y y (λu.y) (x x), λx y z.y y (λu.z) (x x), λx y z.z (x x) (λu.y y) and
  λx y z.z (λu.y y) (x x).

In nine of these 14, weak head steps take T to λz.W with z not free in W. Then G =β λa z.W, and
T-VAC of the census transfers the count to G′ = λw.W[a := K(w)]. A probe outside the script found
route ZERO on G′ for two of the nine: λx y z.y (λu.y) y (x x) and λx y z.y y (λu.y) (x x). This is
not part of the certificate and is not checked here.

## 5. Validation

- `selfcall.py` with no options: PASS. It runs 13 known cases, all with the expected route. It also
  runs 6 controls without a certificate, each with one class shown by a constant power.
- `--mutations`: PASS. A control catches each of the four mutations of §2.
- `--sizes 1-13`: all 186,642 operators in about 7 seconds in one process, with the counts of §3.
- `--crosscheck` against the census verdicts: PASS. No operator with one class or a conflict has a
  certificate, every verdict has a line, and the 126 listed operators split into 9 C002, 24 ZERO
  and 93 without a certificate. The verdicts come from the runs for #157. census.py has not
  changed since, and the census was not rerun for this note: NOT RUN.
- `scripts/check.py`: PASS for the infrastructure and the gate. The research experiments and the
  formal checks are NOT RUN by that script.
- `git diff --check`, a replay from a clean export, and `scripts/reproduce.py` on the commit: see
  the issue thread.
- Independent review: NOT RUN.

## 6. Limits

- No operator with one class reaches the comparison of readings. So the cross-check tests T-SELF
  and route C002 against operators with one class, but tests route ZERO only on operators with
  infinitely many classes. The soundness of route ZERO rests on §2, on the six rows of the review,
  and on the hand-built controls.
- The script compares only the inputs Ω and K(K(I)), and only by opening a lambda. A failure
  within the bounds proves nothing.
- A first version also compared readings at K(I), I and K(K(K(I))). It also accepted a variable at
  the head as the final display, and allowed a nested loop as a move. Through size 13 these
  options settled one more operator, λx y.y y (y y (x x)), which the census already settles by
  GUARD. They were removed to keep the proof short.

## 7. Implications and next question

Route ZERO turns the six hand arguments of the review into a mechanical check, and it covers 24
more operators at size 13. C002 after T-SELF covers nine more, and it settles the last operator of
size 13 that had only the dichotomy. 91 operators of size 13 now remain without a certificate:

- 17 divergent self-calls;
- 10 operators whose F³ p or F⁴ p has no normal form;
- 57 abstraction arguments;
- 7 operators with fast growth.

A closed normal operator of size 13 with a finite count above one would be among these 91. For 9
of the 14 operators with abstraction values, T-VAC on G is the obvious next step.

**Next question.** Does the proof of GUARD (C023) extend to the three cycles without readings,
whose only unguarded subterm ignores its binders? Or does one of them have exactly one fixed
class?

## Commands

```sh
python3 experiments/small-census/selfcall.py
python3 experiments/small-census/selfcall.py --mutations
python3 experiments/small-census/selfcall.py --operator 'λx y.y (x (λz.x)) (λz.y) y'
```

The first prints one line per known case and control, then PASS, in under a second. The second
prints `caught` four times and PASS. The third prints the moves of §1. For the full comparison,
make the census verdicts as in [template-iterates](template-iterates.md#commands) for sizes 1–12
and as in [census-13](census-13.md#commands) for size 13, in the same directory `$out`. Then run:

```sh
python3 experiments/small-census/selfcall.py --sizes 1-13 --out "$out/s.tsv"
python3 experiments/small-census/selfcall.py --crosscheck "$out/s.tsv" \
  --verdicts "$out"/v1-11.tsv "$out"/v12-*.tsv "$out"/v13-*.tsv \
  --open experiments/small-census/unsettled-13.txt --still-open "$out/still-13.txt"
```

The run prints the counts per size and status. The cross-check prints one line per size, census
status and certificate status, then `126 listed operators: 9 C002, 24 ZERO, 93 without a
certificate` and PASS. The 93 lines of `still-13.txt` are the 17 of §4, the two erasing operators
and the 74 operators of the other groups. The default bounds are 400 head steps on G (head cap
600), 30 rounds to find a loop and 40 rounds for one loop, 200 steps and size 300 for each spine
argument, size 400 during rounds, 400 weak head steps and size 2000 for a whnf, and four moves.
