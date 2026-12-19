# Abstraction-valued self-calls and an injection test by flow analysis

19 December 2026 · [Issue #161](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/161) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/161#issuecomment-7867128735) · base d98f78b · [script](../experiments/small-census/selfvac.py)

**Status: not reviewed.** Q001 stays open. The script uses census.py, selfcall.py and returns.py unchanged.

## Result

Issue #161 asked about 14 operators of size 13 for which every value of the T-SELF target is an abstraction. **9 of the 14 now have a certificate for countably infinitely many closed β-fixed classes.**
- After T-VAC, two get ZERO and two get the recurrence criterion (CYCLE).
- The five in which z is used pass a new flow test on F itself (INJ).

**The flow test INJ (§2).** A 0-CFA of the iterates G (G (… (G z))) checks two things:
- G has no closed proper subterm;
- no abstraction with a vacuous binder can reach an operator position.

If both hold, no reduction from these iterates erases anything, so every iterate needs z. Also, the only closed subterms of their reducts are copies of G in operator position. So no reduct contains a call Pₗ Pᵣ of [unreadable-cycles §3](unreadable-cycles.md#3-a-stronger-injection-and-a-directional-consequence). Those are the two hypotheses of the injection there, which maps the closed β-quotient into the fixed set.

**Run through size 13.** `selfvac.py` tries C002 and ZERO after T-SELF, INJ on F, CYCLE and INJ on each target, and C002 and ZERO after T-VAC.
- It certifies **85,723 of the 186,642 closed normal operators** of size at most 13.
- No operator with one class gets a certificate.
- Of the [126 listed operators of size 13](../experiments/small-census/unsettled-13.txt), 91 get a certificate and 35 do not.
- Without the two erasing controls, which have one class, **33 are left** relative to this collection of tests.
- For each of the 33, the last flow test the script tries fails because a vacuous binder reaches an operator.

**Update (#163).**
- [witness-flow](witness-flow.md) replaces the exclusion of erasure by a witness analysis. It settles 17 of these 33.
- [five-erasing-calls](five-erasing-calls.md) settles four more by hand.
- The 12 left are listed in [witness-flow §6](witness-flow.md#6-the-16-that-wit-leaves). *(19 December 2026: [binding-time-witness](binding-time-witness.md), #164, settles 3 of them, so 9 are left. [need-of-z](need-of-z.md), #165, settles 7 more, so 2 are left: λx y z.y (λu.y) (x (x z)) and λx y z.y y (x (x (λu.z))).)*
- The count of 33 below is unchanged, as a statement about the tests of this note.

Further results:
- INJ settles 40 of the 57 abstraction-argument operators of #159.
- It settles both size-11 operators that [small-census §4](small-census.md#4-the-two-operators-beyond-the-automated-certificates) settled by hand.
- It settles 13 of the 37 operators listed at [size 12](../experiments/small-census/unsettled-12.txt).

## 1. Routes and transfers

Each route below concludes that its target has countably infinitely many fixed classes. Each transfer keeps the number of classes.

- **T-SELF** ([census §3](small-census.md#3-transfers)) takes F to G = λa.B (M[x := B]). Its targets are those of [selfcall.py](../experiments/small-census/selfcall.py).
- **T-VAC** ([census §3](small-census.md#3-transfers)) applies when weak head steps take the body of G = λa.T to λz.W with z not free in W. Then G =β λa z.W. The maps X ↦ X I and V ↦ λz.V are inverse bijections between the fixed classes of G and those of

      G′ = λw.W[a := λz.w].

- **C002 and ZERO** are the two routes of [divergent-selfcalls §2](divergent-selfcalls.md#2-soundness). Both are statements about a closed operator alone, so they apply to a T-VAC target too.
- **CYCLE** is the criterion of [unreadable-cycles §1](unreadable-cycles.md#1-the-criterion), checked in Lean. Suppose the body of a target reduces to some T that uses the input, does not start with a binder and satisfies T* →* T. Then there are infinitely many classes. The script uses the search of [returns.py](../experiments/unreadable-cycles/returns.py): six full developments, with states and contractions capped at 160 nodes.
- **INJ** is §2 below.

For each F the script tries, in order:
1. C002 and ZERO after T-SELF, as in #158;
2. INJ on F;
3. CYCLE and INJ on each T-SELF target;
4. while T-VAC applies, at most three times: C002, ZERO, CYCLE and INJ on the T-VAC target.

A miss is unknown.

## 2. The flow test

Let G = λa.T be closed. Write Gⁿ z for G (G (… (G z))), with n literal *outer applications* and a variable z.

**Flow.** Label the nodes of G. Let Φ be the least assignment of sets of abstraction labels to nodes and binders such that:

1. an abstraction node ℓ has ℓ ∈ Φ(ℓ);
2. an occurrence of the variable bound at ℓ has Φ(var ℓ) in its set;
3. for an application node p and every ℓ ∈ Φ(operator of p): Φ(var ℓ) ⊇ Φ(operand of p) and Φ(p) ⊇ Φ(body of ℓ);
4. Φ(var a) ⊇ Φ(T).

Rule 4 covers all outer applications at once. Their operands are the iterates Gᵏ z with k ≥ 1, whose flow is Φ(T), and z, whose flow is empty.

**G passes FLOW if**
- (1) no proper subterm of G is closed, and
- (2) for every application node p of G, every ℓ ∈ Φ(operator of p) has a binder that occurs in its body.

By (1) the binder a occurs in T, since T would otherwise be closed. So the operator of an outer application is not vacuous either.

### Lemma 1: the flow is sound for every reduction

Every node of a reduct of Gⁿ z descends from a node of Gⁿ z and keeps its label. The outer applications share one label p\*, with operator flow {root}, operand flow Φ(T) and Φ(p\*) = Φ(T).

**Claim.** If an abstraction with label ℓ is the operator of an application with label p, then ℓ ∈ Φ(operator of p).

*Proof.* Call a labelled term consistent if every child has a set inside the set its parent's label allows. That is:
- for an operator child, Φ(child) ⊆ Φ(operator of p);
- for an operand child, Φ(child) ⊆ Φ(operand of p);
- for the body of an abstraction ℓ, Φ(child) ⊆ Φ(body of ℓ).

Gⁿ z is consistent: with equality inside the copies of G, and with Φ(z) = ∅ at the innermost outer application. β-reduction never changes which binder node binds an occurrence, so every bound occurrence keeps a label whose binder is the label of its binder.

Now let a consistent term make the step (λx.b) r → b[x := r] at a node labelled p, where λx has label ℓ.
- By rule 1 and consistency, ℓ ∈ Φ(operator of p).
- So rule 3 gives Φ(r) ⊆ Φ(operand of p) ⊆ Φ(var ℓ), and Φ(b) ⊆ Φ(body of ℓ) ⊆ Φ(p).
- Each copy of r replaces an occurrence of x, whose set contains Φ(var ℓ), so it fits its new parent.
- The root of the contractum is b, or r if b = x. Either way its set lies inside Φ(p), so it fits where p was.

So the reduct is consistent. The claim follows from rule 1 and consistency. ∎

This is closure analysis under arbitrary β-reduction, including reduction under binders and in open terms.

### Lemma 2: nothing is erased, so every iterate needs z

**Claim.** If G passes FLOW, no reduction from any Gⁿ z contracts a redex whose binder is vacuous. So every reduct of Gⁿ z has z free.

*Proof.* By induction on the reduction, the binder of every abstraction whose label is not vacuous in G still occurs in its body. A step whose binder occurs in its body keeps at least one copy of its argument, so it removes no occurrence of another variable for good. By Lemma 1 and (2), the next operator has a label that is not vacuous; for an outer application it is the root. So the next step is not erasing either. A step that is not erasing keeps every free variable of the whole term. ∎

### Lemma 3: the only closed subterms are copies of G

**Claim.** If G passes FLOW, every closed subterm of a reduct of Gⁿ z is a reduct of G standing as the operator of an outer application.

*Proof.* Initially this holds by (1). Take a step (λx.b) r → b[x := r], which is not erasing by Lemma 2.
- r is not closed, because it stands as an operand. In particular the redex is not closed.
- Subterms that enclose the redex keep their free variables and their positions.
- A new subterm b′[x := r], where b′ contains x, contains the free variables of r. So it is not closed.
- Every other subterm of the contractum is a copy of a subterm of b or of r, and keeps its parent. ∎

### Theorem INJ

**If G passes FLOW, then G has countably infinitely many closed β-fixed classes.**

*Proof.* Choose any closed normal Q with Q I →* G, and let J, Pₜ and Y(t) = Pₜ Pₜ be as in [§3 of the cycle note](unreadable-cycles.md#3-a-stronger-injection-and-a-directional-consequence).
- Every Gⁿ z needs z. Suppose Gⁿ z =β U. Then a common reduct has z free by Lemma 2, so z is free in U.
- A literal call Pₗ Pᵣ, whatever its labels, contains J and Q as closed subterms in operand position. By Lemma 3 no reduct of any Gⁿ z contains one. That is more than the cofinal avoidance the test of §3 asks for.

With H = I the test gives Y(s) = Y(t) ⇒ s = t for all closed s and t. Each Y(t) is a fixed point of G by step (1) there. So the closed fixed classes are infinitely many. They are countably many because closed terms are. ∎

§3 is an ordinary proof; its review is recorded in [reviews/unreadable-cycles.md](../reviews/unreadable-cycles.md).

### What each condition does

The script's `--mutations` drops each part of the test in turn. Each mutation then certifies an operator with exactly one class:
- dropping (2), rule 4, or the argument flow of rule 3 certifies λx y.y (x (λz.y));
- dropping the result flow of rule 3 certifies λx y z.y (x z (λu.y));
- a T-VAC that ignores whether z is vacuous certifies λx y.y (x (λz u.u)).

Condition (1) has no such control: no operator with one class through size 13 passes the rest of the test. The proof needs (1) in Lemma 2, for the root, and in Lemma 3.

## 3. The 14 operators of #161

| Operator | Certificate |
| --- | --- |
| λx y z.y (λu.y) y (x x) | ZERO after T-SELF and T-VAC (reading 1 of 1) |
| λx y z.y y (λu.y) (x x) | ZERO after T-SELF and T-VAC (reading 1 of 2) |
| λx y z.y (λu.y y) (x x) | CYCLE after T-SELF and T-VAC (start 2, period 1) |
| λx y z.y y (x x (λu.y)) | CYCLE after T-SELF and T-VAC (start 1, period 1) |
| λx y z.y y (x x (λu.z)) | INJ on F |
| λx y z.y y (x x) (λu.z) | INJ on F |
| λx y z.y y (λu.z) (x x) | INJ on F |
| λx y z.z (x x) (λu.y y) | INJ on F |
| λx y z.z (λu.y y) (x x) | INJ on F |
| λx y.y (λz u.y z) (x x) | none |
| λx y.y (λz u.z y) (x x) | none |
| λx y z.y (y (λu.y) (x x)) | none |
| λx y z.y (λu.y) (y (x x)) | none |
| λx y z.y y (x x) (λu.y) | none |

Take λx y z.z (x x) (λu.y y) as an example. The abstraction λu.y y is passed only to the variable z. The analysis finds that the abstraction λz, which binds it, never reaches an operator position. So λu.y y never does either.

**The five left.** Each of them erases. Take the first. Its target is G = λa.B B with B = λy.y (λz u.y z) a.
- In G z, the fifth leftmost-outermost step contracts (λu.M) z with u not free in M.
- That step drops a copy of the input z, while M still contains z.
- The same probe finds such a step, the fourth or fifth, in each of the other four.

FLOW rejects every erasing step, so it cannot see that a copy of the input survives.

In the first four, T-VAC applies at each of the three depths the script tries; a separate probe found eight T-VAC steps in a row. In the fifth, T-VAC applies once, and that target fails FLOW. The two erasing controls also reach λz.W with z vacuous. Their T-VAC targets contain a closed proper subterm and fail (1).

## 4. The run through size 13

| Status | Operators | census.py verdict UNSETTLED or DICHOTOMY |
| --- | ---: | ---: |
| C002 after T-SELF | 20,987 | 13 |
| ZERO after T-SELF | 138 | 30 |
| ZERO after T-VAC | 14 | 2 |
| CYCLE after T-SELF | 20 | 3 |
| CYCLE after T-VAC | 27 | 2 |
| INJ on F | 64,081 | 104 |
| INJ after T-SELF | 19 | 0 |
| INJ after T-VAC | 437 | 0 |
| none | 100,919 | 288 |

INJ by size:

| Size | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| on F | 1 | 1 | 1 | 3 | 7 | 23 | 68 | 238 | 849 | 3,084 | 12,166 | 47,640 |
| on a target | | | | | | | | 2 | 8 | 28 | 96 | 322 |

**Cross-check against the census verdicts: PASS.**
- None of the 50,776 operators with one class gets a certificate.
- 64,433 INJ certificates fall on operators that census.py already proves have infinitely many classes. These include all 456 certificates on a target.
- The other 104 are INJ on F:
  - 2 UNSETTLED operators at size 11;
  - 1 DICHOTOMY and 13 UNSETTLED at size 12;
  - 7 DICHOTOMY and 81 UNSETTLED at size 13.

The census verdicts come from the runs used for #157 and #158. census.py has not changed since.

**The 126 listed operators of size 13, by the groups of `template.py --describe`:**

| Group | Listed | C002 | ZERO | CYCLE | INJ | none |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| no normal F² p | 52 | 9 | 26 | 5 | 5 | 7 |
| abstraction argument (#159) | 57 | | | | 40 | 17 |
| no normal F³ p | 2 | | | | 1 | 1 |
| no normal F⁴ p | 8 | | | | 1 | 7 |
| other | 7 | | | | 4 | 3 |
| total | 126 | 9 | 26 | 5 | 51 | 35 |

The 7 without a certificate in the first row are the two erasing controls and the five of §3. The CYCLE column includes the three operators of #162, through their T-SELF targets. Every INJ certificate among the 126 is INJ on F.

**The 33 left**, apart from the controls:

```text
λx y z.y (x (x (z (λu.y))))
λx y z.y (x (x (z (λu.z))))
λx y z.y (x (z x) (λu.y))
λx y z.y (y (λu.y) (x x))
λx y z.y (z (λu.y)) (x x)
λx y z.y (λu.y) (x (x y))
λx y z.y (λu.y) (x (x z))
λx y z.y (λu.y) (y (x x))
λx y z.y x (x (x (λu.y)))
λx y z.y x (x (x (λu.z)))
λx y z.y y (x (x (λu.y)))
λx y z.y y (x (x (λu.z)))
λx y z.y y (x x) (λu.y)
λx y z.y z (x (x (λu.y)))
λx y z.z z (x x (λu.y))
λx y.y (x (x (λz u.y z)))
λx y.y (x (λz u.y (z y)))
λx y.y (x (λz u.y (z z)))
λx y.y (x (λz u.y z) x)
λx y.y (x (λz u.y z) y)
λx y.y (x (λz u.y z)) x
λx y.y (x (λz u.y z)) y
λx y.y (x (λz u.y)) (x x)
λx y.y (x (λz.x)) (x (λz.y))
λx y.y (x (λz.y (λu.z y)))
λx y.y (x x) (λz.x (λu.y))
λx y.y (λz u.y z) (x x)
λx y.y (λz u.z y) (x x)
λx y.y (λz.x x) (x (λz.y))
λx y.y (λz.y) (x (λz.x y))
λx y.y (λz.y) (x (λz.y x))
λx y.y x (x (λz.x (λu.y)))
λx y.y y (x (λz.x (λu.y)))
```

**Earlier lists.**
- Of the 37 operators in [unsettled-12.txt](../experiments/small-census/unsettled-12.txt), INJ certifies 13, and #158 had already certified 8.
- Each of the 16 left at size 12 contains λz.y or λz.y y, an abstraction with a vacuous binder. "Left" means without an automated certificate: [hand proofs](passive-shapes.md#6-census) settle all 37 *(clarified 19 December 2026)*.

## 5. Validation

| Check | Status |
| --- | --- |
| `selfvac.py`: 13 known cases with the expected route; 6 one-class controls without a certificate, each with its constant power 2 or 3 found | PASS |
| `selfvac.py --mutations`: five mutations, each caught by a control; condition (1) has no control | PASS |
| Full run `--sizes 1-13`, 4 shards of 2 to 6 s; identical output on a second run | done |
| `--crosscheck` against the census verdicts | PASS |
| `scripts/check.py` | PASS for the infrastructure and the gate; the research experiments and formal checks are NOT RUN by that script |
| `git diff --check`, a replay from a clean export, and `scripts/reproduce.py` on the commit | see the issue thread |
| Independent review | NOT RUN |
| Formal (Lean) | NOT RUN |
| Census rerun | NOT RUN; verdicts reused, census.py unchanged |

## 6. Limits

- INJ rests on Lemmas 1–3 and on §3 of the cycle note. None of this is checked in Lean.
- Lemma 1 is standard closure analysis. I know of no proof of it in this repository, so the proof here is the one to review.
- The 64,433 INJ certificates on operators that census.py already proves have infinitely many classes are a consistency check, not an independent test. The negative tests are the 50,776 operators with one class, none of which passes, and the five mutations.
- FLOW is coarse. It rejects any erasing redex, even one that leaves a copy of the input behind.
- The list of 126 is what census.py and template.py leave. So the count of 33 rests on the template certificate of #157 as well, whose review is #160.

## 7. Implications and next question

At size 13, every operator still without a certificate erases somewhere. In each, the last flow test tried fails only because a vacuous abstraction reaches an operator position. In all five of §3 the erased argument is a copy of the input, and another copy survives.

So the next step is an erasure analysis: it would allow an erasing step when the input still occurs in the rest of the term.

*Answered in part by [witness-flow](witness-flow.md):* instead of tracking erased arguments, it shows that every term at the top or in an operand keeps a free variable.

**Next question:** can the flow test track which erased arguments leave a copy of the input behind? For example, annotate the analysis with "contains a" and accept a vacuous operator when a copy survives at the redex. How many of the 33 would that settle?

## Commands

```sh
python3 -B experiments/small-census/selfvac.py
python3 -B experiments/small-census/selfvac.py --mutations
python3 -B experiments/small-census/selfvac.py --operator 'λx y z.z (x x) (λu.y y)'
```

The first prints one line per known case and control, then PASS, in under a second. The second prints `caught` five times, `no control  no-closed`, and PASS. The third prints `INJ F itself`.

For the full comparison, make the census verdicts in the same directory `$out`:
- for sizes 1–12 as in [template-iterates](template-iterates.md#commands);
- for size 13 as in [census-13](census-13.md#commands).

Then run:

```sh
for i in 0 1 2 3; do
  python3 -B experiments/small-census/selfvac.py --sizes 1-13 --shard $i/4 --out "$out/r-$i.tsv" &
done; wait
python3 -B experiments/small-census/selfvac.py --crosscheck "$out"/r-*.tsv \
  --verdicts "$out"/v1-11.tsv "$out"/v12-*.tsv "$out"/v13-*.tsv \
  --open experiments/small-census/unsettled-13.txt --still-open "$out/still-13.txt"
```

The cross-check prints one line per size, census status, certificate status and route, then `126 listed operators: 9 C002, 5 CYCLE, 51 INJ, 26 ZERO, 35 without a certificate` and PASS.
