# Normal operators of size 13

Exploratory note for phase 2 of [#157](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/157),
19 December 2026. Scope: [claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/157#issuecomment-7864925167).
Base `fd6d174` on `codex/tlca-25-20261214`. Scripts: [census.py](../experiments/small-census/census.py),
unchanged, and [template.py](../experiments/small-census/template.py). The operators that both leave
open: [unsettled-13.txt](../experiments/small-census/unsettled-13.txt). Earlier sizes:
[small-census.md](small-census.md), [passive-shapes.md](passive-shapes.md) and
[template-iterates.md](template-iterates.md).

**Status.** Exhaustive bounded computation with existing certificates. No new proofs, not reviewed.
[Q001](../research/questions/Q001.md) remains open.

## Result

- Size 13 has 138,606 closed β-normal operators. The independent generator of
  [xcheck.py](../experiments/small-census/xcheck.py) finds the same number. The census gives 37,269
  of them one fixed class and 100,936 infinitely many. For 9 it finds a normal fixed point, which
  allows only one class or infinitely many. It leaves 392 unsettled. No operator gets both verdicts.
- The [template certificate](template-iterates.md) gives 266 of the 392 infinitely many classes,
  and 8 of the 9 as well. It certifies none of the 37,269 operators with one class. Each of its
  replays agrees with direct normalization of the first iterates.
- The cross-check gives two of the remaining 126 exactly one class. In λx y.y y (x (λz u.z z)) and
  λx y.y (λz u.z z) (x x), the terms F² p and F² I have a common reduct, so F² is constant. The
  census tests erasure only when x occurs at most once and every inner binder is affine.
- So 124 operators of size 13 remain without a certificate. In 60 of them some iterate Fⁿ p with
  n ≤ 4 has no normal form within the bounds, 57 apply x to an abstraction, and the iterates of the
  other 7 outgrow the bounds of the template. A closed normal operator of size 13 with a finite
  count above one would be among these 124.

## 1. Counts

The census ran unchanged with the settings of size 12, `--fp-size 8 --proposed`, in ten shards of
36 to 42 minutes each. The template ran with its defaults in ten shards of 3.5 to 6 minutes. The new
option `--open` of `template.py --crosscheck` writes the operators that the census leaves unsettled
and the template does not certify. With it the script also fails if a census verdict has no
template line, and it now fails on a census conflict in any case. Through size 12 its output is
unchanged.

| Size | Operators | One | Infinitely many | Dichotomy only | Unsettled | Template certifies | Left by both |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 to 10 | 3,614 | 1,095 | 2,519 | 0 | 0 | 0 | 0 |
| 11 | 9,254 | 2,665 | 6,587 | 0 | 2 | 0 | 2 |
| 12 | 35,168 | 9,747 | 25,382 | 2 | 37 | 21 | 16 |
| 13 | 138,606 | 37,269 | 100,936 | 9 | 392 | 266 | 126 |

The first five columns are the census verdicts. *Dichotomy only* means a normal fixed point and no
other certificate, so one class or infinitely many by Intrigila and Biasone. The last two columns
count only the unsettled operators. Through size 12 the hand proofs of
[census §4](small-census.md#4-the-two-operators-beyond-the-automated-certificates) and
[passive-shapes §6](passive-shapes.md#6-census) settle every operator left by both.

At size 13 the first certificate of each operator is GUARD for 61,350, CONST for 25,914, ACTIVE for
11,687, K-INCL for 9,759, T-VAC for 9,256, C002 for 7,683, VCALL for 4,993, T-SELF
for 5,177, T-EVAL for 2,254, SHAPE for 94, C004 for 38 and IB for 9. The definitions are in
[census.py](../experiments/small-census/census.py) and in [small-census.md §3](small-census.md#3-transfers).

The template certifies 93,915 of the 100,936 operators with infinitely many classes, and none with
one class. The replays reach F⁴ p for 92,240 certificates, F³ p for 1,602, F² p for 329 and F p for
18; each stops where the next iterate passes the replay bound. No replay fails. Of the 7,021
operators with infinitely many classes but no certificate, the search stops on the number of slots
for 2,908, on a level-1 value for 2,824, on the size of a key for 895, on the step size for 226,
on fuel for 147 and on rounds for 21.

## 2. Cross-check

[xcheck.py](../experiments/small-census/xcheck.py) regenerates the operators of size 13 with the
generator of the [operator audit](../reviews/operator-audit.md) and finds the same 138,606. Its
simple tests decide 136,373 of them. They agree with the census on 99,127 operators with infinitely
many classes and 37,244 with one. They give one class to two operators that the census leaves
unsettled, which the script counts as disagreements, so it ends with `FAIL 2 disagreements`. No
operator gets opposite verdicts.

The two operators are λx y.y y (x (λz u.z z)) and λx y.y (λz u.z z) (x x). The audit test finds a
common reduct of F² p and F² I by complete developments. Then F² X =β F² I for every X, so every
fixed point equals F² I. The census misses both because its erasure test C024 requires that x occur
at most once and that every inner binder be affine. In the first operator y and z occur twice, in
the second x and z.

## 3. The 124 operators

[unsettled-13.txt](../experiments/small-census/unsettled-13.txt) lists the 126 operators left by
both scripts, including the two of §2. The option `--describe` of template.py prints for each one
the calls of x, the sizes of F p to F⁴ p within the replay bounds of 4,000 steps and 8,000 nodes,
and the reason the template stops. That gives four groups.

| Group | Operators | Examples |
|---|---:|---|
| F² p without normal form | 50 | λx y.y (λz.y y) (λz.x x), λx y.y (x (λz.x)) (λz.y y), λx y z.y (λu.y y) (x x) |
| F³ p or F⁴ p without normal form | 10 | λx y.y (x (λz u.y)) (x x), λx y.y (λz.x x) (x (λz.y)) |
| Abstraction arguments | 57 | λx y z u.y (x (λv w.y v)), λx y.y (x (λz u v w.y z)), λx y.y (x (x (λz u.y z))) |
| Fast growth | 7 | λx y z.y (x (x z)) (λu.z), λx y z.y (λu.y) (x (x y)) |

*Without normal form* means here that normalization stops on these bounds, not a proof of
divergence.

**F² p without normal form (50).** In all of them every call of x has the same first argument M, x
in 43 and λz.x in 7. So T-SELF of the census transfers the count to G = λa.B (M[x := B]), where the
body of F is B with x M for a. The census normalizes G and stops when that fails within its
bounds. At size 12 the eight operators of this kind needed the
[review of §6](../reviews/passive-shapes-12.md#eight-divergent-cases): C002 applied to a head normal
form of G for two of them, and the [one-zero theorem](one-zero-anchor.md#1-the-tests) for six. The
same arguments look applicable to part of the 50. In λx y.y y (x x (λz u.y)), for instance,
B = λy.y y (a (λz u.y)) and B B →β B B (a (λz u.B)), so every value of G is a zero. One reading
a (λz u.B) has no abstraction reduct at a = Ω but has one at a = λu v w.w. Twelve of the 50 bind
three variables, like λx y z.y (λu.y y) (x x). Every value of their G is an abstraction, so the
one-zero theorem does not apply as stated.

**F³ p or F⁴ p without normal form (10).** Nine call x twice: four side by side, like
λx y.y (x x) (x (λz.y)) at size 12, and five nested, like λx y z.y (λu.y) (x (x z)). For that
size-12 operator T-EVAL settled the count by unfolding only the call x (λz.y), while the census
unfolds every call. The tenth, λx y z.z z (x x (λu.y)), calls x once, as x x.

*Followed up in [iterate-normalization](iterate-normalization.md) (#166). For two of the five nested,
λx y z.y (λu.y) (x (x z)) and λx y z.y y (x (x (λu.z))), Fⁿ w has a normal form for every n. F⁴ w
has 468,133 and 9,918 nodes. With Lemma O of [small-census §4](small-census.md#4-the-two-operators-beyond-the-automated-certificates)
both have infinitely many classes. Not reviewed.*

**Abstraction arguments (57).** Each iterate through F⁴ p has a normal form, but x receives an
abstraction. Each level of the template then needs a slot for a deeper argument, and the search
stops on the number of slots for 36 of them, on the size of a key for 14, on the step size for 4
and on a level-1 value for 3. Of the 57, 46 call x once. Several have the form λx y⃗.C[x (Φ y)] of
[census §4](small-census.md#4-the-two-operators-beyond-the-automated-certificates), with a family
Pₖ closed under Φ. In λx y z u.y (x (λv w.y v)), Pₖ = λv w₁…wₖ.a v as for the size-11
operator λx y.y (x (λz u.y z)). In λx y.y (x (λz u v w.y z)), Pₖ = λz u₁…u₃ₖ.a z. Others use their
own argument twice, as Φ b = λz u.b (b z) in λx y.y (x (λz u.y (y z))), so that the family grows
quickly. Eleven call x twice, as in λx y.y (x (x (λz u.y z))).

**Fast growth (7).** Six call x inside a call of x, like λx y z.y (x (x z)) (λu.z), and one is
λx y z.y (z (λu.y)) (x x). Their iterates are normal through F⁴ p, but F⁴ p has 469 to 5,225 nodes,
and the template stops on its bounds. With larger bounds (80 slots, 60 rounds, fuel and caps of
30,000, keys of up to 2,000 nodes) it still certifies none of the seven, and stops on a level-1
value for four of them. At size 12 the iterates of nested calls also grew quickly, and inductions
on the form of Fⁿ p in [passive-shapes §6](passive-shapes.md#6-census) settled them.

## 4. Limits

- Every search is bounded. An operator left open lacks a certificate within these bounds, which says
  nothing about its count. Larger bounds can only add certificates.
- The groups of §3 rest on normalization within bounds and on the shape of the operator. They
  suggest arguments but prove nothing.
- The verdicts rest on the Python implementations of the census and of the template. The template
  certificates rest on [Theorem T](template-iterates.md#3-the-step), which is not yet reviewed. The
  cross-check is independent only for the 136,373 operators that its simple tests decide.
- Only normal operators of size 13 are covered. Operators with redexes, larger operators and the
  general finite case of [C006](../research/claims/C006.md) are not.
  *(19 December 2026: [redexes-13](redexes-13.md) (#168) settles the 441,860 operators of size 13
  with redexes, not reviewed: 172,469 have one class and 269,391 infinitely many. If its arguments
  and the routes of §5 hold, a finite count above one needs at least 14 nodes in every
  representative.)*

## 5. Implications and next question

Every closed β-normal operator through size 12 has one or infinitely many fixed classes. At size 13
all but 124 of the 138,606 do. If the 124 do as well, a normal operator with a finite count above
one has size at least 14. Most of the 124 resemble hand cases of sizes 11 and 12. The 38 with two
binders and no normal F² p resemble the eight settled with T-SELF and the one-zero theorem. The four
with two calls side by side resemble λx y.y (x x) (x (λz.y)), settled with T-EVAL. The abstraction
arguments resemble the families of census §4, and the fast growth resembles the nested calls of
passive-shapes §6. New in kind are the twelve with three binders and no normal F² p, where every
value of G is an abstraction, and the five nested calls without a normal F³ p or F⁴ p.

*(19 December 2026: all 124 are now settled, none of the routes reviewed. The certificates of later
notes and two hand proofs settle 122, as [need-of-z §6](need-of-z.md#6-run-through-size-13) lists,
and [iterate-normalization](iterate-normalization.md) (#166) the last two. If these routes hold, a
normal operator with a finite count above one has size at least 14.)*

**Next question.** How many of the 50 operators without a normal F² p does a mechanical version of
the size-12 argument, T-SELF followed by C002 or the one-zero theorem, settle?

## Commands

```sh
out=$(mktemp -d)
for i in 0 1 2 3 4 5 6 7 8 9; do
  python3 experiments/small-census/census.py --min-size 13 --max-size 13 --fp-size 8 --proposed \
    --shard $i/10 --verdicts "$out/v13-$i.tsv" > "$out/census-$i.txt" &
done; wait
for i in 0 1 2 3 4 5 6 7 8 9; do
  python3 experiments/small-census/template.py --sizes 13-13 --shard $i/10 \
    --out "$out/t13-$i.tsv" > "$out/template-$i.txt" &
done; wait
python3 experiments/small-census/template.py --crosscheck "$out"/t13-*.tsv \
  --verdicts "$out"/v13-*.tsv --open "$out/open13.txt"
diff "$out/open13.txt" experiments/small-census/unsettled-13.txt
python3 experiments/small-census/xcheck.py "$out"/v13-*.tsv
python3 experiments/small-census/template.py --describe experiments/small-census/unsettled-13.txt
python3 experiments/small-census/template.py --describe experiments/small-census/unsettled-13.txt |
  awk -F'\t' '$5 == "other" {print $1}' | while read -r t; do
    python3 experiments/small-census/template.py --operator "$t" --max-slots 80 --max-rounds 60 \
      --fuel 30000 --cap 30000 --key-cap 2000 --base-fuel 30000 --base-cap 30000 --levels 3
  done
```

The census shards take 36 to 42 minutes each and the template shards 3.5 to 6, on ten cores. Each
census file ends with a JSON status `UNKNOWN`, which means no conflict and some operators
unsettled. The crosscheck ends with `126 operators open after both` and `PASS`, and the diff is
empty. The cross-check ends with `FAIL 2 disagreements` for the two operators of §2. The last loop
takes about 2.5 minutes, including the description, and prints `no certificate` seven times, with
the reasons base, base, size, rounds, key size, base and base.
