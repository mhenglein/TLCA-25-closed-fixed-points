# Witness flow: an injection test that allows erasure

19 December 2026 · [Issue #163](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/163) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/163#issuecomment-7868713340) · base 0f616d8 · [script](../experiments/small-census/witness.py)

**Status: not reviewed.** Q001 stays open. The script imports selfvac.py, and through it census.py, selfcall.py and returns.py, all unchanged.

## Result

The flow test INJ of [abstraction-valued-selfcalls §2](abstraction-valued-selfcalls.md#2-the-flow-test) excludes erasure. A new test, **WIT**, allows it. WIT proves the two hypotheses of the injection in [unreadable-cycles §3](unreadable-cycles.md#3-a-stronger-injection-and-a-directional-consequence) directly.
- It shows that every term that can stand at the top of a reduct of G (G (… (G z))) has a free variable, which must be z.
- It shows that every term that can stand in operand position has a free variable. A literal mixed call contains the closed operand J, so none occurs.

It asks nothing about vacuous binders or closed subterms of G.

**Run through size 13.** `witness.py` tries the routes of `selfvac.py` first, then WIT on F and on the same targets.
- WIT certifies **30,629 operators that the earlier routes leave**.
  - 30,524 of them have infinitely many classes by census.py already.
  - **105 are UNSETTLED in the census**: 2 of size 12 and 103 of size 13.
- All routes together now certify **116,352 of the 186,642 closed normal operators** of size at most 13, up from 85,723.
- No operator with one class gets a certificate, and no earlier status changes.
- Of the [126 listed operators of size 13](../experiments/small-census/unsettled-13.txt), WIT certifies 17. They are **17 of the 33** that #163 lists (§5). That leaves 18 listed operators: the 16 of §6 and the two erasing controls, which have one class.
- Of the [37 listed operators of size 12](../experiments/small-census/unsettled-12.txt), WIT certifies 2: λx y.y x (x (λz.y y)) and λx y.y y (x (λz.y y)). The routes of `selfvac.py` and WIT together certify 23 of the 37. The other 14 have no automated certificate, but they are not open: [hand proofs](passive-shapes.md#6-census) give all 37 infinitely many classes, and [an independent reading](../reviews/passive-shapes-12.md) agrees. Below they serve only as test cases. *(Corrected 19 December 2026: an earlier version said "14 are left", as if they were open.)*
- [five-erasing-calls](five-erasing-calls.md) (0f616d8, #163) settles four of the 16 that WIT leaves, by hand. **12 of the 33 are left** relative to these certificates. *(19 December 2026: the refinement BT of [binding-time-witness](binding-time-witness.md), #164, settles 3 of the 12, so 9 are left. [need-of-z](need-of-z.md), #165, settles 7 of the 9, so 2 are left.)*

## 1. Labels and the flow Φ

Let G = λa.T be closed. As in [abstraction-valued-selfcalls §2](abstraction-valued-selfcalls.md#2-the-flow-test):
- every node of G has a label;
- all n outer applications of Gⁿ z = G (G (… (G z))) share one label p\*;
- the free z has its own label.

Φ is the 0-CFA there (rules 1–4), and its Lemma 1 is reused.
- Lemma 1 holds under arbitrary β-reduction, erasing or not.
- If an abstraction with label ℓ is the operator of an application with label P in a reduct, then ℓ ∈ Φ(operator of P). For P = p\*, Φ(operator of p\*) = {root}.
- Its proof also shows two facts:
  - every node of a reduct keeps the label of the node it descends from;
  - every bound occurrence is bound by an abstraction whose label is the static binder of its label.

## 2. The label flow Ψ

A *position* is one of the following:
- the operator or the operand slot of an application label P, including p\*;
- the body slot of an abstraction label ℓ;
- the top.

Let Ψ be the least assignment of sets of labels to positions with these rules.

- **(Ψ0)** Each slot holds its static child.
  - Ψ(p\*, operator) ∋ root.
  - Ψ(p\*, operand) ∋ p\*, z.
  - Ψ(top) ∋ p\*.
- **(Ψ1) Substitution.** Suppose a variable label bound at ℓ lies in Ψ(π). Then Ψ(P, operand) ⊆ Ψ(π) for every application label P with ℓ ∈ Φ(operator of P).
- **(Ψ2) Contraction.** Suppose an application label P lies in Ψ(π). Then Ψ(ℓ, body) ⊆ Ψ(π) for every ℓ ∈ Φ(operator of P).

### Lemma 2: every label stands where Ψ allows

**Claim.** Take a reduct of any Gⁿ z with n ≥ 1.
- Its root has its label in Ψ(top).
- Every other node has its label in Ψ(π), where π is the slot it fills under the label of its parent.

*Proof.* Gⁿ z satisfies the claim with its static labels.
- The root and the operands of outer applications are p\* or z.
- Their operators are copies of G.
- Inside each copy, every child is the static child.

Now suppose a reduct satisfies the claim and contracts (λx.b) r at a node with label P in position π. By Lemma 1 the label ℓ of λx lies in Φ(operator of P).
- **The contractum at π.**
  - Suppose b is not an occurrence of x bound by this λx. Then the contractum is rooted at the root of b. Its label lies in Ψ(ℓ, body), which is inside Ψ(π) by (Ψ2), since P ∈ Ψ(π).
  - Otherwise the label of b is a variable label bound at ℓ, and it lies in Ψ(ℓ, body) ⊆ Ψ(π). So Ψ(P, operand) ⊆ Ψ(π) by (Ψ1). The contractum is r, whose label lies in Ψ(P, operand).
- **Occurrences of x in b.** Each stood at some position π′, and each is replaced by a copy of r.
  - Its label lies in Ψ(π′) and is bound at ℓ.
  - So Ψ(P, operand) ⊆ Ψ(π′) by (Ψ1), and that set contains the label of r.
- **Every other node** keeps its label, its parent's label and its slot, because substitution copies r with its labels. ∎

## 3. Witnesses

For a set E of binder labels, let A_E be the greatest sets of labels with these properties:
- z ∈ A_E;
- a variable label bound at ℓ lies in A_E if and only if ℓ ∉ E;
- an application label P lies in A_E only if Ψ(P, operator) ⊆ A_E or Ψ(P, operand) ⊆ A_E;
- an abstraction label ℓ lies in A_E only if Ψ(ℓ, body) ⊆ A_{E ∪ {ℓ}}.

### Lemma 3: a label in A_E keeps a witness

**Claim.** Take a reduct t of any Gⁿ z with n ≥ 1. Every node of t with a label in A_E has a free variable that is either z or bound in t by an abstraction whose label is not in E.

*Proof.* By induction on the size of the subterm at the node.
- **z.** The node itself.
- **A variable label bound at ℓ ∉ E.** The node itself. By §1 its binder is an abstraction labelled ℓ.
- **An application label P ∈ A_E.** Some slot s has Ψ(P, s) ⊆ A_E. By Lemma 2 the child in slot s has a label in A_E. By induction that child has such a variable, which is free in the application too.
- **An abstraction label ℓ ∈ A_E.** By Lemma 2 its body has a label in A_{E ∪ {ℓ}}. By induction the body has a free variable that is z or is bound at a label outside E ∪ {ℓ}. That variable is not the one this abstraction binds, whose label is ℓ. So it is free in the abstraction, and its binder label is outside E. ∎

The induction runs on the actual finite subterm. So the circular rules for A_E are sound as a greatest fixed point.

The only base case without a witness is a variable bound at a label in E. Inside an abstraction ℓ, the rule puts ℓ into E, because a variable bound there is not free in the abstraction.

### Theorem WIT

**Let G = λa.T be closed. Suppose Ψ(top) ⊆ A_∅ and Ψ(P, operand) ⊆ A_∅ for every application label P, including p\*. Then G has countably infinitely many closed β-fixed classes.**

*Proof.*
- **Need.** Let t be a reduct of Gⁿ z with n ≥ 1.
  - By Lemma 2 the root of t has a label in Ψ(top) ⊆ A_∅. By Lemma 3, t has a free variable.
  - Reduction creates no free variables, so that variable is z. For n = 0 the term is z itself.
  - So no reduct of any Gⁿ z loses z. If Gⁿ z =β U, a common reduct contains z, and hence so does U.
- **No mixed call.** By Lemmas 2 and 3, every operand of every reduct has a free variable.
  - A literal call Pₗ Pᵣ contains the application x J, whose operand J = λl q a r s b.q I is closed.
  - So no reduct of any Gⁿ z contains a literal call, even when its labels have free names. Cofinal avoidance in §3 holds trivially at every n.
- **Conclusion.** With H = I, §3 gives Y(s) = Y(t) ⇒ s = t for all closed s and t, and each Y(t) is a fixed point of G. So the closed fixed classes are infinitely many. They are countably many because closed terms are. ∎

The first hypothesis follows from the second at p\*. Ψ(top) is the least set that contains p\* and is closed under (Ψ1) and (Ψ2), and Ψ(p\*, operand) is such a set. So Ψ(top) ⊆ Ψ(p\*, operand). The script checks the top anyway, because that check names the need of z.

§3 is an ordinary proof; its review is recorded in [reviews/unreadable-cycles.md](../reviews/unreadable-cycles.md).

### Computing A_∅

The script computes A_E through its complement. For each label q it computes the minimal sets K of binder labels such that q ∉ A_E exactly when E ⊇ K. This is the least fixed point of the dual rules:
- a variable bound at ℓ gets {ℓ};
- z gets nothing;
- an application P gets the unions K₁ ∪ K₂, where K₁ belongs to a label in Ψ(P, operator) and K₂ to a label in Ψ(P, operand);
- an abstraction ℓ gets K ∖ {ℓ} for every K of a label in Ψ(ℓ, body).

Then q ∈ A_∅ exactly when ∅ is not among its sets. Enumerating the sets E directly would be exponential in the number of binders. The minimal sets stay small: the whole run takes about 25 s per shard.

### What each rule does

`witness.py --mutations` drops each rule in turn. Each mutation then certifies an operator with exactly one class.

| Dropped | Smallest operator with one class it certifies |
| --- | --- |
| (Ψ1) | λx y z u.y u (x (λv w.v)) |
| (Ψ2) | λx y.y |
| the ℓ added to E by the abstraction rule | λx y.y |
| rule 4 of Φ, or the argument flow of its rule 3 | λx y.y (x (λz.y)) |
| the result flow of rule 3 of Φ | λx y.y y (x (λz.y)) |

Neither check has such a control, for two different reasons.
- Dropping the top check changes nothing, since the operand check at p\* implies it.
- Without the operand check, no operator with one class through size 13 passes, on F or on any target (`--search`). The proof needs the operand check all the same, because it excludes the literal calls.

## 4. The run through size 13

The script takes the status of `selfvac.py` when that is a certificate. Otherwise it tries WIT on F itself, then on each T-SELF target and its T-VAC targets, at most three times, as in `selfvac.py`. Every transfer keeps the number of fixed classes ([abstraction-valued-selfcalls §1](abstraction-valued-selfcalls.md#1-routes-and-transfers)).

| Status | Operators of size 1–13 |
| --- | ---: |
| C002 | 20,987 |
| INJ | 64,537 |
| WIT | 30,629 |
| ZERO | 152 |
| CYCLE | 47 |
| no certificate | 70,290 |

The WIT certificates by census status and route:

| Size | INF: on F | INF: on a target | UNSETTLED |
| ---: | ---: | ---: | ---: |
| 6–10 | 426 | 0 | 0 |
| 11 | 1,336 | 1 | 0 |
| 12 | 5,358 | 10 | 2 |
| 13 | 23,349 | 44 | 103 |

104 of the 105 UNSETTLED ones pass WIT on F itself. The exception, λx y z.y (z (λu.z)) (x x), passes on its T-SELF target.

The 103 of size 13 include the 17 listed in [unsettled-13.txt](../experiments/small-census/unsettled-13.txt). The other 86 are UNSETTLED in the census but already settled by the template certificate of #157, because the list of 126 is what census.py and template.py leave. Both of size 12 are in [unsettled-12.txt](../experiments/small-census/unsettled-12.txt).

**Cross-check.**
- No certificate falls on any of the 50,776 operators with one class.
- Every status other than "no certificate" in the run of `selfvac.py` is unchanged. Exactly the 30,629 above move from no certificate to WIT.

## 5. The 17 of the 33 that WIT settles

All pass WIT on F itself.

From the abstraction-argument group of #159 (12 of the 17 that #163 lists):
```text
λx y z.y (x (z x) (λu.y))
λx y z.y x (x (x (λu.z)))
λx y.y (x (x (λz u.y z)))
λx y.y (x (λz u.y (z y)))
λx y.y (x (λz u.y (z z)))
λx y.y (x (λz u.y z) x)
λx y.y (x (λz u.y z) y)
λx y.y (x (λz u.y z)) x
λx y.y (x (λz u.y z)) y
λx y.y (x (λz.y (λu.z y)))
λx y.y (λz.y) (x (λz.x y))
λx y.y (λz.y) (x (λz.y x))
```

From the five of #161 (1 of 5): `λx y z.y y (x x) (λu.y)`. It is also settled by [five-erasing-calls](five-erasing-calls.md).

From the others of #163 (4 of 11):
```text
λx y z.y (x (x (z (λu.y))))
λx y z.y (λu.y) (x (x y))
λx y z.z z (x x (λu.y))
λx y z.y (z (λu.y)) (x x)
```

## 6. The 16 that WIT leaves

Four of the five of #161 are settled by hand in [five-erasing-calls](five-erasing-calls.md):
```text
λx y z.y (y (λu.y) (x x))
λx y z.y (λu.y) (y (x x))
λx y.y (λz u.y z) (x x)
λx y.y (λz u.z y) (x x)
```

**These 12 have no certificate here or there:**
```text
λx y z.y x (x (x (λu.y)))
λx y z.y y (x (x (λu.y)))
λx y z.y z (x (x (λu.y)))
λx y.y x (x (λz.x (λu.y)))
λx y.y y (x (λz.x (λu.y)))
λx y.y (x (λz u.y)) (x x)
λx y z.y (λu.y) (x (x z))
λx y z.y y (x (x (λu.z)))
λx y.y (x (λz.x)) (x (λz.y))
λx y.y (x x) (λz.x (λu.y))
λx y.y (λz.x x) (x (λz.y))
λx y z.y (x (x (z (λu.z))))
```

*(19 December 2026: BT certifies the first, the fourth and the last of these, and three of the four above. See [binding-time-witness §6](binding-time-witness.md#6-the-12-and-the-14).)*

The first five are in the abstraction-argument group of #159. The other seven are among the others of #163.

The script records only the first failing check of the last target it tries. Of the 18 listed operators left (these 16 and the two controls), that check is the top for 17. For λx y.y (λz u.z y) (x x) it is an operand of its last T-VAC target.

`--explain` lists every failing position. For each of the 12 and each of the 14 size-12 test cases, every target tried fails the top check, and so the operand check at p\* as well.

## 7. Validation

| Check | Status |
| --- | --- |
| `witness.py`: 12 known cases with the expected route; 9 one-class controls without a certificate, each with its constant power 1, 2 or 3 found | PASS |
| `witness.py --mutations`: six mutations, each caught by a control; the two checks have no control | PASS |
| `witness.py --search`: the smallest one-class operator each mutation certifies, among the 50,776 | done |
| Full run `--sizes 1-13`, 4 shards of 23 to 31 s | done |
| `--crosscheck` against the census verdicts | PASS |
| `--explain` on the 12 open operators, the 14 size-12 test cases and the two controls: every target tried fails the top check and the operand check at p\* | done |
| Comparison with the run of `selfvac.py`: only "no certificate → WIT" changes | PASS |
| `scripts/check.py`, `git diff --check`, `scripts/reproduce.py` and a replay from a clean export | see the issue thread |
| Independent review | NOT RUN |
| Formal (Lean) | NOT RUN |
| Census rerun | NOT RUN; verdicts reused, census.py unchanged |

## 8. Limits

- WIT rests on Lemma 1 of abstraction-valued-selfcalls, Lemmas 2 and 3 here, and §3 of the cycle note. None of this is checked in Lean, and only §3 has a review.
- The certificates on operators that census.py already proves infinite are a consistency check, not an independent test. The negative tests are:
  - the 50,776 operators with one class;
  - the six caught mutations.
- **WIT is coarse in a specific way.** Take λx y z.y x (x (x (λu.y))), which is λx.λy.λz.(y x) (x (x (λu.y))). In the labels that `--explain` prints, 1 is λy, 2 is λz and 12 is the y of λu.y.
  - In an inner copy the binder y receives λu.y′, where y′ belongs to the enclosing copy. So y x contracts to the bare y′.
  - If the enclosing copy is itself an inner copy, y′ is in turn replaced by some λu.y″. The whole body (y x) (…) then contracts to the bare y″.
  - All of this happens only in copies whose λy has fired. The 0-CFA cannot tell them apart from the outermost copy, whose λy never fires.
  - So Ψ puts label 12 into the body slot of λz (`body of 2: 2 3 9 11 12`). The abstraction rule for λy counts this y as bound by the λy around it, so λy.λz.y looks closed. The killing sets are:
    - {1} for label 12, a variable bound at λy;
    - {1} for label 2, since 12 ∈ Ψ(2, body) and {1} ∖ {2} = {1};
    - ∅ for label 1, since 2 ∈ Ψ(1, body) and {1} ∖ {1} = ∅;
    - ∅ for p\*: its operator slot holds the root, killed by ∅ through label 1, and its operand slot holds label 1.
  - Every failing position fails at label 1 or p\* only. These positions are the top, the operand of p\*, and the operand of y x (label 4), whose x receives the iterates.
  - In fact the top keeps z. A reduct of Fⁿ z either still has its outer redex, with a reduct of Fⁿ⁻¹ z as operand, or has the form λy w.y t′ (…). There the head y is bound by the top λy, which never fires, so t′ is never erased. t′ is a reduct of Fⁿ⁻¹ z, so it keeps z by induction on n.
  - The same induction shows that no instance of label 1 is ever closed. Every instance is a reduct of some Fᵏ z with k ≥ 1 that has the form λy w.y t′ (…).
- The listed operator λx y.y (x (x (x (λz.y)))) of size 12 fails in the same way. There Ψ puts the y of λz.y (label 11) straight into the body slot of λy (label 1), and again only label 1 and p\* fail.
- In general there are two coarse points:
  - the 0-CFA merges copies of a binder whose variable has been replaced with copies in which it is still bound;
  - the abstraction rule excludes every variable with the same binder label, including one bound by an outer copy.
- The list of 126 is what census.py and template.py leave. So the counts of the listed operators rest on the template certificate of #157 as well, whose review is #160.

## 9. Implications and next question

- WIT handles erasing steps directly, so erasure as such no longer blocks the small operators that are left.
- For all 12 open operators of the 33 and all 14 size-12 test cases, every target tried fails the top check. So every target fails the operand check at p\* as well.
- In the two cases examined, every failure goes back to label 1, the λy of F, through a bare y from a fired copy. The cause is the imprecision above, not a reduct that loses z or has a closed operand. In the first case label 1 is in fact never closed.
- Several of the 12 are close relatives of operators that WIT settles. Compare λx y z.y x (x (x (λu.y))), which WIT leaves, with λx y z.y x (x (x (λu.z))), which it settles.

**Next question:** suppose the flow also records, for each variable label, whether an instance may come from a copy whose binder has fired. The abstraction rule would then count only the other instances as bound. Does this binding-time-sensitive flow settle the 12 open operators of size 13, and does it certify the 14 size-12 test cases, which hand proofs already settle? In the two examples it would at least have to show that label 1 is never closed, which is true in the first.

*Followed up in [binding-time-witness](binding-time-witness.md) (#164). BT settles 3 of the 12 and certifies 4 of the 14. For 7 of the others, it reduces the question to the need of z (its §7). [need-of-z](need-of-z.md) (#165) proves need for all 9 that were open, and settles those 7.*

## Commands

```sh
python3 -B experiments/small-census/witness.py
python3 -B experiments/small-census/witness.py --mutations
python3 -B experiments/small-census/witness.py --operator 'λx y.y (x (λz u.y z)) y'
python3 -B experiments/small-census/witness.py --operator 'λx y z.y x (x (x (λu.y)))' --explain
```

- The first prints one line per known case and control, then PASS, in under a second.
- The second prints `caught` six times, then `no control` for `no-top` and `no-operand`, then PASS, in about 3 s.
- The third prints `WIT F itself`.
- The fourth prints `-` and the reason of each route. Then, for F itself, its only target, it prints:
  - the labels;
  - the positions that may be closed, beginning with `top may be closed at: 1 p*`;
  - the body slots;
  - the killing sets.

For the full comparison, make the census verdicts in a directory `$out` as in [abstraction-valued-selfcalls](abstraction-valued-selfcalls.md#commands), then run:

```sh
for i in 0 1 2 3; do
  python3 -B experiments/small-census/witness.py --sizes 1-13 --shard $i/4 --out "$out/w-$i.tsv" &
done; wait
python3 -B experiments/small-census/witness.py --crosscheck "$out"/w-*.tsv \
  --verdicts "$out"/v1-11.tsv "$out"/v12-*.tsv "$out"/v13-*.tsv \
  --open experiments/small-census/unsettled-13.txt --still-open "$out/still-13.txt"
python3 -B experiments/small-census/witness.py --search --sizes 1-13 \
  --verdicts "$out"/v1-11.tsv "$out"/v12-*.tsv "$out"/v13-*.tsv
```

- The cross-check prints one line per size, census status, certificate status and route. It ends with `126 listed operators: 9 C002, 5 CYCLE, 51 INJ, 17 WIT, 26 ZERO, 18 without a certificate` and PASS.
- The search prints each mutation with the first operator with one class it certifies, or None for the two checks.
