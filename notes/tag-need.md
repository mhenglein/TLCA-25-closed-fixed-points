# Tags under need

19 December 2026 · [Issue #170](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/170) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/170#issuecomment-7875133753) · base 7091530 · [script](../experiments/small-census/tagneed.py)

**Status: not reviewed.** Q001 stays open. The script imports `need.py`, and through it the scripts that NEED imports, all unchanged. NEED is not reviewed either.

## Result

[redexes-13 §5](redexes-13.md#5-the-tag-lemma) separates the fixed points Xₑ = D D (Ω (λz.e)) of a closed F, where D = λd p.F (d d p), under two hypotheses on the reducts of D D p: (i) each has p free, and (ii) none contains Ω. This note replaces both by conditions that a program can check on F, and says what they leave.

- **Lemma N (§2).** (i) holds if and only if F has *need*: every reduct of Fⁿ w has w free, for every n ≥ 1. This is the observer theorem of [C032](../research/claims/C032.md) with H = R = I, stated for the standard D instead of the D of C032. §2 gives a direct proof.
- **Lemma T (§3).** Under (i) alone: if Xₑ =β Xₑ′ for closed normal terms e ≢ e′, then some reduct of D D p contains Ω (λz.e). So (ii) can be weakened to **(ii⁺)**: no reduct of D D p has Ω as an operator.
- **Theorem TAG-N (§3).** If F has need and (ii⁺) holds, F has countably infinitely many closed fixed classes. If need fails, F has exactly one. So every closed F falls into one of three cases: no need (one class), need and (ii⁺) (infinitely many), and need without (ii⁺).
- **Finite counts (§4).** With [A073](../research/approaches/A073.md): if F has finitely many classes, at least two, then F has need, all fixed points D D P with P closed are one class, and for *every* closed normal e some reduct of D D p contains Ω (λz.e). By [C010](../research/claims/C010.md), the third case also contains an operator with one class, so it is not settled by need.
- **Lemma F (§5).** A flow analysis on the nodes of D D p certifies (ii⁺). It is sound for arbitrary β-reduction.
- **Route TAG-N (§6)** is a NEED certificate for F and the flow check, without BT. Through size 13 it certifies 131,819 of the 186,642 closed normal operators, and none of the 50,776 with one class. Every one of these operators already had a certificate or a hand proof, so the run settles nothing new. It gives a second certificate, by one short proof, for 97 % of the operators with infinitely many classes in the census.
- **Validation (§7).** The known cases, controls and mutations pass, and so does the cross-check with the census. Bounded searches on 4,514 operators find nothing against Lemma N, Lemma F or a NEED certificate.

## 1. Setting

F is a closed term, D = λd q.F (d d q) and M = D D p, with p free. For a closed term P put X_P = D D P. Then X_P → (λq.F (D D q)) P → F X_P, so X_P is a fixed point of F. For a closed normal term e put Pₑ = Ω (λz.e), with Ω = δ δ and δ = λy.y y, and Xₑ = X_{Pₑ}.

*Need* is hypothesis (a) of [need-of-z](need-of-z.md): for every n ≥ 1, every reduct of Fⁿ w has w free, for a variable w. By Church–Rosser, need fails exactly when some Fⁿ w is β-convertible to a closed term, which is what C032 calls an erasing power.

## 2. Lemma N

**Lemma N.** Every reduct of D D p has p free if and only if F has need.

*Proof that (i) gives need.* Suppose that Fⁿ w →* R and that w is not free in R. Then R is closed, and

    D D p →* F (D D p) →* Fⁿ (D D p) = (Fⁿ w)[w := D D p] →* R[w := D D p] = R.

So R is a reduct of D D p without p.

*Proof that need gives (i).* Suppose D D p = R₀ → R₁ → ⋯ → R_k, and put n = k + 1. Each Rₜ is mapped to a reduct φ(Rₜ) of Fⁿ w. If p is not free in R_k, then w is not free in φ(R_k), against need.

- **Copies of D.** The reducts of D are the terms D_A = λd q.A[x := d d q] with F x →* A. The term d d q is normal and no abstraction, so every redex of F (d d q) lies in F, and its contraction is an instance of a step of F x.
- **Units.** An *open unit* is a term D_A D_B q. A *half-open unit* is a term (λq′.N) q. In both, q is p or the variable of a half-open unit around it. R₀ is the open unit D D p.
  - Contracting D_A D_B gives λq′.A[x := D_B D_B q′]. The open unit becomes a half-open unit, with new open units D_B D_B q′ inside.
  - Contracting a half-open unit, called *firing*, gives N[q′ := q].
- **Invariant.** In every Rₜ, the copies of D occur only as the two parts of open units, and every occurrence of p or of the variable of a half-open unit is the argument of a unit. Both hold for R₀. A unit is an application, and it changes only by the two contractions above, by steps inside it, or by copying as a whole.
- **Levels.** R₀ has level n. A unit created inside a unit of level m has level m − 1, and copies keep their level. Each creation is a step, so the units of Rₜ have level at least n − t, which is at least 1.
- **The map φ.** Replace each unit, outermost first:
  - an open unit D_A D_B q of level m by A[x := B[x := ⋯ B[x := w] ⋯]], with m − 1 copies of B;
  - a half-open unit (λq′.N) q of level m by φ(N[q′ := q]), where the units inside N have level m − 1.

  So φ(R₀) = Fⁿ w. By the invariant, φ(Rₜ) has no free variable other than w, and φ commutes with substitution for every other variable.
- **Simulation.** Each step Rₜ → Rₜ₊₁ gives φ(Rₜ) →* φ(Rₜ₊₁):
  - contracting D_A D_B, or firing: φ(Rₜ₊₁) = φ(Rₜ);
  - a step A → A′ inside the D_A of an open unit: the step A[x := Y] → A′[x := Y];
  - a step B → B′ inside the D_B: the same step at each of the m − 1 levels, which takes finitely many steps;
  - any other step contracts (λy.S) T, where λy.S is neither a copy of D nor the abstraction of a half-open unit. Its image is the step (λy.φ(S)) φ(T) → φ(S)[y := φ(T)] = φ(S[y := T]).

  By the invariant, these are all the redexes.
- **Conclusion.** So φ(R_k) is a reduct of Fⁿ w. If p is not free in R_k, then R_k contains no unit: by the invariant, the outermost units have the argument p. Then φ(R_k) = R_k, without w. ∎

The levels are what makes this work: n = k + 1 leaves no unit of level 0, so no unit that φ cuts off is ever unfolded. C032 proves its observer theorem the same way, by a finite unfolding of marked calls ([composition.pdf, Lemma 3](../output/pdf/composition.pdf#page=2)).

## 3. Lemma T and Theorem TAG-N

**Lemma T.** Suppose every reduct of D D p has p free. Let e ≢ e′ be closed normal terms with Xₑ =β Xₑ′. Then some reduct of D D p contains Ω (λz.e), at a position where another reduct has p.

*Proof.*
- **Lifting** ([redexes-13 §5](redexes-13.md#5-the-tag-lemma)). Pₑ is no abstraction, and its only reduct is itself. So every reduct of Xₑ is R[p := Pₑ] for a reduct R of D D p.
- By Church–Rosser, R[p := Pₑ] ≡ R′[p := Pₑ′] for reducts R and R′ of D D p. By hypothesis R has p at some position σ, so the common term has Pₑ at σ.
- Suppose the path to σ meets p in R′, at a position τ ≤ σ. Then Pₑ is a subterm of Pₑ′. It is not Pₑ′ itself, since e ≢ e′. It is not a subterm of the normal term λz.e′, since it is no normal form. This is impossible.
- So R′ has a subterm S at σ with S[p := Pₑ′] ≡ Pₑ. S has no p, since otherwise Pₑ′ would be a subterm of Pₑ, which fails for the same reasons. So S ≡ Pₑ. ∎

**Theorem TAG-N.** Let F be closed.

1. If need fails, F has exactly one closed fixed class.
2. If F has need and no reduct of D D p has Ω as an operator, the Xₑ are pairwise β-distinct, and F has countably infinitely many closed fixed classes.

*Proof.*
1. Let Fⁿ w →* R with R closed. For every term X, Fⁿ X →* R. A fixed point X satisfies X =β Fⁿ X =β R. And F R =β F (Fⁿ X) = Fⁿ (F X) =β R, so R is fixed. This is the erasure certificate of the census ([small-census](small-census.md), C024).
2. By Lemma N, every reduct of D D p has p free. If Xₑ =β Xₑ′ with e ≢ e′, Lemma T gives a reduct with the subterm Ω (λz.e), whose operator is Ω. There are infinitely many closed normal terms, and only countably many closed terms. ∎

(ii⁺) is weaker than (ii): Ω may stand as an argument. For F = λx.x Ω, the reducts of D D p contain Ω, but never as an operator, and TAG-N applies.

## 4. Finite counts

**Corollary.** Suppose F has finitely many closed fixed classes, and at least two. Then:

- F has need, by Theorem TAG-N.1;
- the fixed points X_P, for all closed P, form one class U. This is the theorem of A073, applied to H = λq.D D q, whose values on closed terms are all fixed points;
- for every closed normal e, some reduct of D D p has the subterm Ω (λz.e), at a position where another reduct has p. This is Lemma T for e and any e′ ≢ e;
- some other fixed class exists, and it contains no X_P.

So the reducts of the single term D D p would contain every closed normal term. This is not absurd. [C010](../research/claims/C010.md) builds an injective operator H with exactly one fixed class, conditional on the published theorem that C010 uses. An injective operator has need, since a power that erases would be constant. With one class, all Xₑ are equal, so Lemma T applies to H for every e, and H falls into the third case of the theorem. A YES witness has the same kind of universality, in addition to its second class.

The third case also contains small operators with infinitely many classes. For λx y.y (λz.z z) (x x) and λx y.y y (x (λz.z z)), of size 12, the census finds infinitely many classes, so they have need. In both, D D p reaches a term with Ω as an operator. Let X = D D p. For the first, X →* λy.y δ (X X), and X X →* X δ (X X) →* δ δ (X X) (X X). For the second, X →* λy.y y (X δ), and X δ →* δ δ (X δ). The census settles them by other routes.

## 5. The flow analysis

**Labels.** Every node of a reduct of M descends from a node of M, its *label*. Substitution copies labels. Contraction removes the redex node, its abstraction and the occurrences of the variable, and copies the argument. A node keeps the kind of its label, and a variable node is bound by a node whose label is the binder of its label, or it is p.

**Constraints.** flow is the least map from labels to sets of labels such that

- n ∈ flow(n);
- for an application a = o r of M and an abstraction k = λx.b in flow(o): flow(b) ⊆ flow(a), and flow(r) ⊆ flow(u) for every occurrence u of x.

Write a₀ and a₁ for the children of an application a in M.

**Invariant (I).** In every reduct of M, if a node with label X has the child with label Y in slot s, then flow(Y) ⊆ flow(Xₛ). The root has a label Y with flow(Y) ⊆ flow(root of M).

*Proof.* (I) holds for M. Contract a redex with labels A for the application, K for the abstraction and N for the argument. By (I), K ∈ flow(A₀) and flow(N) ⊆ flow(A₁). The constraints for A and K give flow(body K) ⊆ flow(A), and flow(A₁) ⊆ flow(u) for every occurrence u of the variable of K. The new pairs of parent and child are these:

- *The parent of the redex and the root of the contractum.* The body of the abstraction has a label B with flow(B) ⊆ flow(body K). If B is no occurrence of the variable, the root keeps B, and flow(B) ⊆ flow(A). If B is an occurrence u, the root is a copy of the argument, and flow(N) ⊆ flow(A₁) ⊆ flow(u) ⊆ flow(body K) ⊆ flow(A). In both cases flow(A) is contained in the flow of the slot of the parent.
- *The parent of an occurrence u and the copy of the argument that replaces it.* flow(N) ⊆ flow(A₁) ⊆ flow(u).

All other pairs are copies of pairs that were there before. ∎

**Self-application.** Let k = λx.b be an abstraction of M. A copy d of k in a reduct may get the body x x, with both occurrences bound by d, only if b passes the first rule below that applies:

- (a) x occurs in b. The occurrences of the variable of d descend from those in b, since a substitution for another variable brings in a term from outside d.
- (b) b is no abstraction. The body of d stays an abstraction otherwise: it is never a redex, and never a variable.
- (c) If b has the head x and j arguments, then j = 1, and the argument a passes these tests: x occurs in a, a is no abstraction, a does not have the head x with an argument, and flow(a) contains an occurrence of x. While d stands, its variable is never substituted. So its body stays the node with label b, with the head x and j arguments, and the same holds inside the argument. By (I), the child of b in slot 1 has a label whose flow set is contained in flow(a), so it can be an occurrence of x only if flow(a) contains one.
- (d) Otherwise, some application a₂ ∈ flow(b) has an occurrence of x in flow(a₂₀) and one in flow(a₂₁).

Rules (a) to (c) are exact: an abstraction that fails them never gets the body x x. Let SA be the set of abstractions of M that pass, and OMEGA the set of applications a of M with flow(a₀) ∩ SA ≠ ∅ and flow(a₁) ∩ SA ≠ ∅.

**Lemma F.** If no application b of M has flow(b₀) ∩ OMEGA ≠ ∅, then no reduct of M has Ω as an operator.

*Proof.* Suppose a reduct has an application with label B whose operator is Ω, with label A, and whose two parts are copies of δ with labels K₁ and K₂. By (I), A ∈ flow(B₀), K₁ ∈ flow(A₀) and K₂ ∈ flow(A₁). The body of each copy of δ is an application with label E whose children are occurrences of the variable of the copy, with labels u and u′. By (I), E ∈ flow(body Kᵢ), u ∈ flow(E₀) and u′ ∈ flow(E₁). So Kᵢ passes rule (d), and the exact rules (a) to (c) do not exclude it. Hence K₁, K₂ ∈ SA, A ∈ OMEGA, and B is reported. ∎

Without (a) to (c), the analysis refuses two of the six operators of NEED (§8). In D D p the second binder y of F = λx y.y (x (λz.x)) (x (λz.y)) has the body y (x (λz.x)) (x (λz.y)), with two arguments, but the flow sets of its body reach an application of two occurrences of y.

## 6. Run through size 13

`tagneed.py --sizes 1-13 --shard i/8 --out …`, for i = 0 to 7, writes one line for each closed normal operator of size at most 13, 186,642 in all: the size, TAG-N or "-", the reason, the verdict and tag of the table of `redexes13.py`, and the operator. The shards take 5 to 15 minutes each, on ten cores, while the two searches of §7 run.

| Size | Operators | TAG-N | Refused by the flow check | No NEED certificate | One class in the census |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 to 10 | 3,614 | 2,493 | 0 | 1,121 | 1,095 |
| 11 | 9,254 | 6,484 | 0 | 2,770 | 2,665 |
| 12 | 35,168 | 24,796 | 6 | 10,366 | 9,747 |
| 13 | 138,606 | 98,046 | 73 | 40,487 | 37,269 |
| All | 186,642 | 131,819 | 79 | 54,744 | 50,776 |

The cross-check compares every line with the census verdicts, which are reviewed through size 12 and not reviewed at size 13 ([census-13](census-13.md)):

| Census status | Operators | TAG-N | Not certified |
| --- | ---: | ---: | ---: |
| One class | 50,776 | 0 | 50,776 |
| Infinitely many | 135,424 | 131,532 | 3,892 |
| Dichotomy only | 11 | 8 | 3 |
| Unsettled | 431 | 279 | 152 |

- No operator with one class gets a certificate. The table of `redexes13.py` gives none of the certified operators the verdict ONE either. For 1,911 of them, all of size 13, it gives no verdict and defers to the census.
- The 279 unsettled operators that TAG-N certifies are 20 of the 37 of unsettled-12, 39 of the 126 of unsettled-13, and 220 others of size 13, which the template certificate settles. The 8 with only the dichotomy include both of size 12 and λx y.y (x x (λz u.y y)) of size 13, which has no template certificate and which C002 settles ([divergent-selfcalls](divergent-selfcalls.md)).
- Through size 13 every operator already has a certificate or a hand proof, so TAG-N settles nothing new. It gives a second certificate, by one short proof, for 131,532 of the 135,424 operators with infinitely many classes in the census, 97 %. Among them are the two operators of #166, which BT cannot reach and [iterate-normalization](iterate-normalization.md) settles.
- The sha256 digest of the 186,642 lines, sorted by size and operator, is `d0cf8295e8caf0f8fcf6340b0a5196e3d8c6f3d76620c34f96985b14a7a5e8bc`.

**What the flow check refuses.** It refuses 79 operators, 6 of size 12 and 73 of size 13. `--refusals` lists them.

- 14 have one class in the census. For each, the search of `need.loses` finds a closed reduct of some Fⁿ w. So need fails, and the first case of the theorem applies.
- 57 have infinitely many classes in the census. The other 8 are unsettled there, and the template certificate settles them; none is on unsettled-13. By Theorem TAG-N.1 all 65 have need, and NEED shows it for 54.
- For λx y.y (λz.z z) (x x) and λx y.y y (x (λz.z z)) of §4 the refusal is right, since D D p reaches Ω as an operator. For the others it may come from the over-approximation of §5.

**What NEED leaves.** On 54,744 operators the flow check passes but NEED gives no certificate. Of these, 50,762 have one class in the census. The other 3,982 are 3,835 with infinitely many classes, 144 unsettled and 3 with only the dichotomy. They include the 17 of unsettled-12 and the 87 of unsettled-13 that TAG-N leaves.

## 7. Validation

| Check | Result |
| --- | --- |
| Known cases: 16 operators, 5 Ω controls, and the 12 one-class controls of NEED | PASS |
| `--mutations`: six mutations caught by controls, and `no-flow` recorded as having none | PASS |
| `--lists` | unsettled-12: 20 of 37 TAG-N; unsettled-13: 39 of 126 TAG-N; the others and the two tag operators of #168 without a NEED certificate |
| Full run through size 13, eight shards | 186,642 lines; every shard exits 0 |
| `--crosscheck` against the census verdicts | PASS: every operator has a verdict, and none with one class is certified |
| `--refusals` on the run | PASS: the counts of §6; no operator with both a NEED certificate and a closed reduct of some Fⁿ w |
| `--evidence --sizes 1-10`, all 3,614 operators | PASS: 1,445,600 reducts of D D p, no conflict |
| `--evidence --sizes 11-13 --sample 300`, seed 170 | PASS: 360,000 reducts of D D p, no conflict |
| `scripts/check.py` | infrastructure PASS, gate PASS; research experiments and formal NOT_RUN |
| `git diff --check` | PASS |
| `scripts/reproduce.py` from a clean checkout, and shard 7 again from a fresh clone | see the issue thread |

The known cases check that TAG-N certifies the 13 operators that should pass and refuses the other 3, that the flow check refuses each Ω control and a breadth-first search of up to 5,000 reducts of its D D p finds Ω as an operator, and that no one-class control gets a certificate.

For each operator, `--evidence` searches up to 400 reducts of D D p breadth first, each of at most 220 nodes, and runs `need.loses`, NEED's search for an Fⁿ w without w. It fails on a reduct without p where NEED shows need, against Lemma N; on a reduct with Ω as an operator where the flow check passes, against Lemma F; and on an Fⁿ w without w where NEED shows need. Through size 10 the flow check passes on all 3,614 operators, and NEED shows need for 2,493. For 300 random operators of each size from 11 to 13, the flow check passes on all 900, and NEED shows need for 636.

The run was made before three changes to the script that do not touch the certificate: comments, the wording of one message, and the mode `--refusals`.

## 8. Failed and repaired attempts

- **A control that was not one.** The first control for the mutation `sa-body` was λx.(λu.u (λv.v v)) (λw.w w). Its F x reduces to Ω itself, which is never an operator, so the control could not be caught. It was replaced before any run by λx.(λa.(λc.c) (a a)) (λa.(λc.c) (a a)) x, whose bodies become a a only after a step.
- **Flow alone.** The first flow check used rule (d) only. It refused λx y.y (x (λz.x)) (x (λz.y)) and λx y.y (λz.x x) (x (λz.y)), which NEED certifies. A search of 20,000 reducts of D D p, of at most 260 nodes, found Ω as an operator in neither. Rules (a) to (c) were added.
- **The argument in rule (c).** Rule (c) first excluded only an argument that is an abstraction or lacks x. Then λx y.y (y (λz u.y) (x x)) from unsettled-13 was refused: its binder y has the body y (y (λz u.y) (x x)), whose argument has the head y. The last clause of (c) was added. A run through size 13 started before this change was stopped and discarded.
- **The flow set of the argument.** The first full run through size 13 used rule (c) without its last test. Its flow check refused 291 operators. A search of 3,000 reducts of D D p, of at most 260 nodes, found Ω as an operator for 3 of them, and NEED certified need for 244. The smallest refusal was λx y.y (x x y): the body y (x x y) of its binder y passed rule (c), although no flow set makes x x y become y. With the flow test, 79 of the 291 are still refused. That run, including its evidence searches, was replaced by the run of §6.
- **The two tag operators of #168** were first expected to pass. The flow check passes on both. NEED cannot show need for them, since G g has no head normal form. The grammars of redexes-13 §5 prove (i), which is need by Lemma N.

## 9. Limits

- Lemmas N, T and F and the theorem are short ordinary proofs, not reviewed. Lemma N for C032's D is formalized in Lean. The version here is not.
- TAG-N needs a certificate of need. NEED is not reviewed, and it gives no certificate when the iterates have parts without head normal form.
- The flow analysis over-approximates. It may refuse an operator whose D D p never has Ω as an operator.
- The searches have bounds, and a miss is unknown. The run covers the normal operators of sizes 1 to 13 only.
- The corollary of §4 depends on A073, and its remark on C010 on a published theorem that the repository uses as a hypothesis.

## 10. Implications and next question

- By Lemma N, hypothesis (i) of the tag lemma is a property of the iterates Fⁿ w alone. Any proof of need serves it: a NEED certificate, or the normal forms of [iterate-normalization](iterate-normalization.md).
- (ii⁺) is checked on D D p, a single term, by a cheap analysis. Together, TAG-N gives a route to infinitely many classes that needs neither BT nor WIT.
- A YES witness must have need and violate (ii⁺) in a strong way: its D D p builds Ω (λz.e) for every closed normal e (§4). Operators that do this exist (C010). So the problem now sits inside the third case, and a proof there must use more than the tags.

**Next question.** Does TAG-N certify the normal operators of size 14 that the other routes leave (#171), and how fast is it there? The eight shards through size 13 take 5 to 15 minutes each on ten cores, and size 14 has 563,907 normal operators, four times as many as size 13.

## Commands

```sh
python3 -B experiments/small-census/tagneed.py
python3 -B experiments/small-census/tagneed.py --mutations
python3 -B experiments/small-census/tagneed.py --lists
python3 -B experiments/small-census/tagneed.py --operator 'λx y z.y (λu.y) (x (x z))' --explain
python3 -B experiments/small-census/tagneed.py --operator 'λx y.y (λz.z z) (x x)'
python3 -B experiments/small-census/tagneed.py --evidence --sizes 1-10
python3 -B experiments/small-census/tagneed.py --evidence --sizes 11-13 --sample 300
```

- The first prints one line per known case and control, then PASS, in about 1.5 s.
- The second prints `caught` six times and `no control` once, then PASS.
- The third prints the tallies of §6 for unsettled-12 and unsettled-13, and `need not shown` for the two tag operators of #168.
- The fourth prints empty sets SA and OMEGA, `TAG-N`, the two claims of the NEED certificate, and the bounded search, in about 3 s.
- The fifth prints `- flow: Ω may stand as an operator`.
- The last two print the counts of §7 and PASS, in about 8 and 4 minutes.

For the full run, make the census verdicts in a directory `$out`: for sizes 1 to 12 as in [template-iterates](template-iterates.md#commands), and for size 13 as in [census-13](census-13.md#commands). Then run:

```sh
for i in 0 1 2 3 4 5 6 7; do
  python3 -B experiments/small-census/tagneed.py --sizes 1-13 --shard $i/8 --out "$out/g-$i.tsv" &
done; wait
python3 -B experiments/small-census/tagneed.py --crosscheck "$out"/g-*.tsv \
  --verdicts "$out"/v1-11.tsv "$out"/v12-*.tsv "$out"/v13-*.tsv
python3 -B experiments/small-census/tagneed.py --refusals "$out"/g-*.tsv \
  --verdicts "$out"/v1-11.tsv "$out"/v12-*.tsv "$out"/v13-*.tsv
```

- The shards take 5 to 15 minutes each on ten cores. The refusal analysis prints one line per refused operator, the tallies of §6 and PASS, in about 1.5 minutes.
- The cross-check prints one line per size, route and table verdict, then one line per route and census status, the two tallies of the lists, the line count with the digest of §6, and PASS.
