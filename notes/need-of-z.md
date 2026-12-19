# The need of z

19 December 2026 · [Issue #165](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/165) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/165#issuecomment-7870800914) · base cdacc28 · [script](../experiments/small-census/need.py)

**Status: not reviewed.** Q001 stays open. The script imports `bindtime.py`, and through it the scripts that BT imports, all unchanged. [BT](binding-time-witness.md) and [WIT](witness-flow.md) also still await review.

## Result

[binding-time-witness §7](binding-time-witness.md#7-why-the-rest-fail) reduced 7 of the 9 open operators of #163, and all 10 remaining size-12 test cases, to the need of z: every reduct of Gⁿ z keeps z, for every n ≥ 1. This note proves need for all 9 open operators.

- **Theorem BT under need (§3).** Suppose need holds for G, and BT passes with the label (1, {0}) exempt, which is what `bindtime.py --assume-need` tests. Then G has countably infinitely many closed β-fixed classes. So the diagnostic of BT becomes a certificate once need is proved.
- **NEED (§1–2)** proves need by induction on the iterate. A certificate is a finite set of claims about the iterates Gᵏ w. Each claim has a base and an inductive step, which the script derives by head reduction. Together with BT under need, it settles 6 of the 7, all on F itself:

  ```text
  λx y z.y y (x (x (λu.y)))
  λx y z.y z (x (x (λu.y)))
  λx y.y y (x (λz.x (λu.y)))
  λx y.y (x (λz.x)) (x (λz.y))
  λx y.y (x x) (λz.x (λu.y))
  λx y.y (λz.x x) (x (λz.y))
  ```
- **The seventh by hand (§5).** The iterates of λx y.y (x (λz u.y)) (x x) contain terms without head normal form, where no derivation can reach w. A direct proof by standardization shows need. BT passes on F itself under need.
- So **31 of the 33 of #163 are settled.** The 2 left, λx y z.y (λu.y) (x (x z)) and λx y z.y y (x (x (λu.z))), fail BT even under need, at operands. NEED proves need for both as well (§7). Only hypothesis (b) of the injection is left for them: no operand of a reduct is closed. A bounded search finds no closed operand in about 30,000 reducts of each. *(19 December 2026: [iterate-normalization](iterate-normalization.md), #166, settles both another way. Fⁿ w has a normal form containing w for every n, so Lemma O of [small-census §4](small-census.md#4-the-two-operators-beyond-the-automated-certificates) applies, and hypothesis (b) is not needed. Not reviewed.)*
- **6 of the 10 remaining size-12 test cases are certified.** Hand proofs already settle all 14 ([passive-shapes §6](passive-shapes.md#6-census)).
- **Run through size 13 (§6).** NEED certifies 161 operators that the earlier routes leave: 128 that the census finds to have infinitely many classes, and 33 UNSETTLED. It certifies none of the 50,776 operators with one class. BT passes under need on 38,031 of these. For every target where it does, the script finds a reduct of some Gⁿ w without w, as the theorem requires.
- **Mutations (§4).** Of eight deliberate bugs, four each make the test certify an operator with one class. The other four certify none through size 13, and §4 says why the proof needs them all the same.
- **Replay (§8).** The replay finds 169 certificates for the 161 operators of the run: 161 on F itself and 8 on T-SELF targets. Checked on the actual iterates G_k for k ≤ 4, they give 1,724 checks of claims that pass, one skipped at its bounds, and none that fail.

## 1. Claims and certificates

Let G be closed and w a variable, with G₀ = w and G_k = G G_{k−1}. **Need** says that every reduct of G_n has w free, for every n ≥ 1. With z for w, it is hypothesis (a) of the injection of [unreadable-cycles §3](unreadable-cycles.md#3-a-stronger-injection-and-a-directional-consequence).

For a term M, write N(M) if every reduct of M has w free, and H(M) if M has a head normal form with the head w.

A **claim** is a pair (P, c) with c ∈ {N, H}. The free variables of P are g and *inert* variables. Write P_k = P[g := G_k]. The claim **holds** if c(P_k) for every k ≥ 0.

A **derivation** of c for a term t, whose free variables are g, w and inert variables, head-normalizes t to λx⃗.v M⃗, with g as a variable. It then goes on by the head v:
- **v = w.** The derivation ends.
- **v inert**, one of x⃗ or an inert variable of t. For c = N the derivation goes on with a derivation of N for one argument M_j, in which x⃗ are inert. For c = H there is no derivation.
- **v = g.** The derivation ends in a **leaf**. A leaf is the claim (g M′₁ … M′_j, H) for a prefix of the arguments. For c = N it may also be the claim (g M′₁ … M′_m, N) with all the arguments. Here M′_i is the normal form of M_i if the script finds one within its bounds, and M_i otherwise. A leaf is taken up to an injective renaming of its inert variables.

A **certificate** for G is a finite set of claims that contains the root (G g, N). Each claim (P, c) in it has:
- a **base**: a derivation of c for P[g := w] without leaves;
- a **step**: a derivation of c for P[g := G g] whose leaves lie in the set. A leaf (Q, N) is also met by (Q, H).

The script searches depth first for a certificate of at most 10 claims, each of size at most 150. It tries at most 60 derivations for a step and passes at most 6 inert heads in one derivation. Head normalization stops after 300 steps or at size 500. A miss is unknown.

**Example.** For G = λx y z.y y (x (x (λu.y))) the certificate has two claims.
- (G g, N). The base G w has the head normal form λy z.y y (w (w (λu.y))). The derivation passes the inert head y and ends at w. In the step, G (G g) has the head normal form λy z.y y (G g (G g (λu.y))). Its last argument head-normalizes to λz′.y (g (g (λu z.y))) (g (g (λu.…))), so the derivation passes y and ends in the leaf (g (g (λx y.α)), N).
- (g (g (λx y.α)), N). The base w (w (λx y.α)) has the head w. In the step, G g (G g (λx y.α)) has the head normal form λz.α (g (g (λu.G g (λx y.α)))). The argument of α has the head g, and G g (λx y.α) normalizes to λz.α. So the leaf is the claim itself.

## 2. Soundness

Inert variables, and the bound variables of a head normal form, are never substituted by a step of the term that they occur in.

**Lemma 1.** If M →* M′, then N(M) ⟺ N(M′) and H(M) ⟺ H(M′). Also H(M) implies N(M).

*Proof.* Every reduct of M′ is one of M. Conversely, let R be a reduct of M. By Church–Rosser, R and M′ have a common reduct R′. If N(M′), then w is free in R′, and so in R, since reduction creates no free variables. In the same way, if M →* λx⃗.w M⃗, then M′ and that term have a common reduct, which has the form λx⃗.w M⃗′. The converse for H is immediate. Finally, if H(M), every reduct R of M has a common reduct with λx⃗.w M⃗, of the form λx⃗.w M⃗′, so w is free in R. ∎

**Lemma 2.** Let k ≥ 1 and σ = [g := G_{k−1}]. Take a derivation of c for t such that every leaf (Q, c′) of it satisfies c′(Q_{k−1}). Then c(tσ).

*Proof.* By induction on the derivation. Since t →* λx⃗.v M⃗ with g a variable, tσ →* λx⃗.vσ M⃗σ. By Lemma 1 it suffices to show c for this term.
- **v = w.** It has the head w.
- **v inert, c = N.** By induction N(M_jσ). Every reduct of λx⃗.v M⃗σ has the form λx⃗.v R⃗ with M_jσ →* R_j, so it has w free.
- **v = g, leaf (Q, H)** with Q = g M′₁ … M′_j. A renaming of inert variables commutes with reduction, so H(Q_{k−1}) gives G_{k−1} M′₁σ … M′_jσ →* λy⃗.w N⃗. Since M_i →* M′_i, tσ →* λx⃗.(λy⃗.w N⃗) M_{j+1}σ … M_mσ. Its head reduction substitutes the remaining arguments for the first of y⃗ and keeps the head w.
- **v = g, leaf (Q, N)** with Q = g M′₁ … M′_m. Likewise tσ →* λx⃗.G_{k−1} M′₁σ … M′_mσ, which is λx⃗ over a renaming of Q_{k−1}. Every reduct of it is λx⃗.R with R a reduct of that renaming, so N(Q_{k−1}) gives the claim. ∎

**Theorem NEED.** If G has a certificate, then need holds for G.

*Proof.* We show by induction on k that every claim (P, c) of the certificate has c(P_k).
- **k = 0.** P_0 = P[g := w], and the base is a derivation of c for it without leaves. P_0 has no g, so Lemma 2 with k = 1 gives c(P_0).
- **k ≥ 1.** The step is a derivation of c for t = P[g := G g], and tσ = P[g := G G_{k−1}] = P_k. By induction every leaf (Q, c′) has c′(Q_{k−1}). A leaf (Q, N) met by (Q, H) has H(Q_{k−1}), hence N(Q_{k−1}) by Lemma 1. Lemma 2 gives c(P_k).

For the root this says N(G G_k) = N(G_{k+1}) for every k ≥ 0, which is need. ∎

The base matters only at k = 0, and the step uses each leaf one level down. So a claim may be its own leaf.

## 3. Need with BT

Lemma 3 of BT uses the sets A_E of [binding-time-witness §3](binding-time-witness.md#3-witnesses). Define A^N_E in the same way, except that the label (1, {0}) lies in every A^N_E with no condition. `bindtime.bt(G, assume_need=True)` computes BT with A^N in place of A: it leaves the killing sets of (1, {0}) empty.

**Lemma 3ᴺ.** If need holds for G, then Lemma 3 of BT holds with A^N_E in place of A_E.

*Proof.* As for Lemma 3, by induction on the size of the subterm at the node. There is one more case: a node u with label (1, {0}).
- Node 1 of G = λa.T is T. So u is the body of a copy of λa, and its status {0} says that this λa has fired.
- A copy of G stands only as the operator of an outer application. It is closed and normal, so it changes only when its λa fires, in a step G X′ → T[a := X′].
- The operand X′ has no free variable but z, so only steps inside it change it, and it is a reduct of some Gᵐ z. Hence the contractum, whose root has the label (1, {0}), is a reduct of G^{m+1} z with no free variable but z.
- Later steps change the subterm at such a node only from inside, and they copy it whole.

So the subterm at u is a reduct of G^{m+1} z, and by need it has z free. ∎

**Theorem BT under need.** Let G = λa.T be closed, and suppose need holds for G. Suppose also that cont(top) ⊆ A^N_∅, and cont(a, operand) ⊆ A^N_∅ for every application label a reached from the top, p\* included. Then G has countably infinitely many closed β-fixed classes.

*Proof.* As for [Theorem BT](binding-time-witness.md#theorem-bt), with Lemma 3ᴺ in place of Lemma 3.
- Need is a hypothesis.
- By Lemmas 2 and 3ᴺ, every operand of every reduct has a free variable, so no literal mixed call occurs.
- With H = I, unreadable-cycles §3 gives the injection. ∎

**Route NEED.** The script tries the targets of BT and WIT in the same order. If BT passes under need on a target G and NEED finds a certificate for G, the operator gets route NEED, and it inherits the classes of G as for BT. All 161 certificates of the run are on F itself.

## 4. Mutations

`need.py --mutations` runs the known cases and the controls with each deliberate bug. `--search` finds, for each bug, the first operator with one class, in order of size, that the mutated test certifies with BT under need:

| Mutation | First operator with one class it certifies |
| --- | --- |
| n-prefix: N of g applied to a proper prefix of its arguments gives N of the term | λx y.y y (x (λz.y)) |
| h-inert: H passes an inert head as N does | λx y.y y (x (λz.y)) |
| g-args: at the head g, N also follows from N of an argument | λx y z.y (x (z (λu.y)) x) |
| no-unfold: the step derives c for P instead of P[g := G g] | λx y.y (x (λz.y)) |
| g-inert: the head g is passed like an inert head, without leaves | None |
| h-as-n: a leaf (Q, H) is met by (Q, N) | None |
| h-from-n: at the head g, the claim N of the whole term also gives H | None |
| no-base: the base is not checked | None |

The operator for g-args joins the eleven controls of `bindtime.py` in the script. The other two operators are among those controls already.

The proof needs each rule that the last four drop.
- **g-inert and g-args.** G_{k−1} may discard its arguments. Lemma 2 passes an inert head only because every reduct keeps its arguments.
- **h-as-n and h-from-n.** N does not give the head w. The leaf case for H in Lemma 2 needs that head, to keep it under the remaining arguments.
- **no-base.** The base starts the induction. In this script it never decides, for two reasons. A claim other than the root has the head g, so its base has the head w. The base of the root, G w, fails only if G ignores its argument. Then G (G g) is the body of G, without g or w, and the step fails too.

## 5. λx y.y (x (λz u.y)) (x x) by hand

Let F be this operator, with the target F itself, so G_k = F G_{k−1}. Write D_j = G_j G_j and B_k = λy.y (G_{k−1} (λz u.y)) D_{k−1}. Five head reductions are used:
- (i) G_k →h B_k for k ≥ 1, in one step.
- (ii) B_k X Z⃗ →h X (G_{k−1} (λz u.X)) D_{k−1} Z⃗.
- (iii) For k ≥ 2, G_{k−1} (λz u.X) Z⃗ →h⁴ X Z⃗, and every term before X Z⃗ is an application. The steps are F G_{k−2} (λz u.X) Z⃗ → B_{k−1} (λz u.X) Z⃗ → (λz u.X) (G_{k−2} (λz u.λz u.X)) D_{k−2} Z⃗ → (λu.X) D_{k−2} Z⃗ → X Z⃗.
- (iv) D₁ has a head normal form with the head w.
- (v) G₁ = F w →h λy.y (w (λz u.y)) (w w), a normal form.

`need.py --hand` checks all five by head reduction, with G_{k−1}, G_{k−2}, X and two arguments Z as variables. With other arguments (iii) is the same, since every term on the way is an application.

**Lemma A.** For k ≥ 2, D_k has no head normal form. Every term of its head reduction from the third on is an application whose last argument is one copy of D_{k−1}, and no head step changes that copy.

*Proof.* Call X *good* if X →h⁺ B_k and every term before B_k is an application. Then X Z⃗ →h⁺ B_k Z⃗ by the same steps.
- By (i), G_k is good. By (iii), if X is good, so is X′ = G_{k−1} (λz u.X).
- By (ii), for good X, B_k X Z⃗ →h X X′ D_{k−1} Z⃗ →h⁺ B_k X′ D_{k−1} Z⃗.
- So D_k = G_k G_k →h B_k G_k →h G_k X′ D_{k−1} →h⁺ B_k X′ D_{k−1} →h …, and each round adds an argument D_{k−1}. The head reduction never ends, so D_k has no head normal form.

From the third term on, B_k always has at least two arguments. A head step either works inside a good term or consumes the first argument of B_k, so it never reaches the last argument. ∎

**Lemma B.** N(G_n) for every n ≥ 0, and N(D_k) for every k ≥ 1.

*Proof.* By induction.
- N(G₀) is trivial, N(G₁) holds by (v), and N(D₁) holds by (iv) and Lemma 1.
- For n ≥ 2, N(G_n) follows from N(D_{n−1}). By (i) G_n →h B_n, and every reduct of B_n has the form λy.y R R′ with D_{n−1} →* R′.
- Let k ≥ 2 and let R be a reduct of D_k. By the standardization theorem, D_k →h* Z and then Z reaches R by internal steps, which never contract the head redex.
  - If Z = D_k = (F G_{k−1}) G_k, internal steps leave the head redex F G_{k−1} in place, and F is normal. So R = (F M) M′ with G_{k−1} →* M, and N(G_{k−1}) puts w in M.
  - If Z = B_k G_k, a redex at the top, then R = (λy.y M R′) M′ with D_{k−1} →* R′, and N(D_{k−1}) puts w in R′.
  - Otherwise, by Lemma A, Z = Z₀ D_{k−1} with its head redex in Z₀. So R = Z₀′ R′ with D_{k−1} →* R′, and again w is free in R′.

For k ≥ 3 the induction gives N(G_{k−1}) from N(D_{k−2}), and for k = 2 it is N(G₁). ∎

So need holds for F. `need.py --operator 'λx y.y (x (λz u.y)) (x x)' --explain` shows that BT passes under need on F itself. By Theorem BT under need, F has countably infinitely many closed β-fixed classes.

NEED itself fails here, because the iterates contain the terms D_k without head normal form, and a derivation needs one at each node it passes.

## 6. Run through size 13

`need.py --sizes 1-13 --shard i/4 --out …`, for i = 0 to 3, writes one line for each closed normal operator of size up to 13, 186,642 in all. Each line names the first route that certifies the operator, or "-". The routes before NEED are those of `bindtime.py`, unchanged. Each shard takes 22 to 34 s.

| Size | Operators | Certified by NEED | Census status of those | UNSETTLED left without a certificate |
| --- | --- | --- | --- | --- |
| 2–9 | 1,065 | 0 | | 0 |
| 10 | 2,549 | 2 | INF | 0 |
| 11 | 9,254 | 3 | INF | 0 |
| 12 | 35,168 | 25 | 19 INF, 6 UNSETTLED | 4 |
| 13 | 138,606 | 131 | 104 INF, 27 UNSETTLED | 114 |

- NEED certifies no operator with one class. Of the 50,776 through size 13, BT passes under need on 38,031. On every target where it does, `need.py --search` finds a reduct of some Gⁿ w without w, with n ≤ 5. It uses the normal form of Gⁿ w where it finds one, and otherwise a bounded breadth-first search of the reducts. This is what Theorem BT under need requires: if need held on such a target, the operator would have infinitely many classes.
- These targets are the hardest test of NEED, since BT alone cannot reject them. For 26 of these operators, a breadth-first search of the reducts of G w, G² w and G³ w finds none without w within its bounds. Instead the normal form of G³ w, G⁴ w or G⁵ w lacks w. One of these is λx y z.y y (x z (λu.y)), with G⁵ w.
- The 6 of size 12 that are UNSETTLED are 6 of the 10 remaining test cases:

  ```text
  λx y.y (x (x (x (λz.y))))
  λx y.y (x (x (λz.y) x))
  λx y.y (x (x (λz.y)) x)
  λx y.y (x (λz.y)) (x y)
  λx y.y (x x) (x (λz.y))
  λx y.y y (x (x (λz.y)))
  ```
- Of the 27 UNSETTLED of size 13, 6 are on the list of 126: the six of the Result. The template certificate of #157 already settles the other 21, because the list of 126 is what `census.py` and `template.py` leave.
- The 126 listed operators now stand at 6 BT, 9 C002, 5 CYCLE, 51 INJ, 6 NEED, 17 WIT, 26 ZERO and 6 without a certificate. The 6 are:
  - the 2 open operators;
  - λx y.y (x (λz u.y)) (x x), settled by §5;
  - λx y.y (λz u.y z) (x x), settled by hand in [five-erasing-calls](five-erasing-calls.md);
  - the two controls of WIT with one class, λx y.y y (x (λz u.z z)) and λx y.y (λz u.z z) (x x) ([census-13](census-13.md)).

## 7. What NEED leaves

**The 2 open operators.** NEED proves need for both, although the run does not try it, since BT fails under need there. `need.py --operator … --explain` prints the certificates:
- λx y z.y (λu.y) (x (x z)): the root and (g (g α), N);
- λx y z.y y (x (x (λu.z))): the root and (g (g (λx.α)), N).

So hypothesis (a) holds for all 9 open operators of #163. For these two only hypothesis (b) is missing. BT finds a position where an operand may be closed, but a breadth-first search of the reducts of G w, G² w and G³ w finds none. It looks at 30,059 reducts for the first and 28,747 for the second, each of size at most 160.

**Claims that grow.** BT passes under need without a certificate of need on 33 operators: 9 INF and 24 UNSETTLED.
- The 24 are the 4 remaining test cases, λx y.y (x (λz u.y)) (x x) of §5, and 19 operators of size 13 that the template certificate settles.
- On the test cases the leaves grow at every step. For λx y.y (x (x (λz.y))) y the chain of N leaves is g (g (λx.α (λy.α))), then g (g (λx.α (λy.α) (λy.α (λz.α)))), and so on. Their sizes are 9, 15, 27, 51 and 99.
- For λx y.y (x (x (λz.y y))) the sizes are 12, 20, 36, 68 and 132.
- No finite set of fixed terms closes up here. The arguments that grow all have an inert head and contain neither g nor w.

## 8. Validation

| Check | Result |
| --- | --- |
| Known cases and the twelve controls (`need.py`) | PASS |
| `--mutations`: four mutations caught by controls, and four recorded as having none | PASS |
| `--search` through size 13 | the four operators of §4, and None for the other four; reducts without w found on all 38,031 targets; NEED unmutated certifies none of them |
| Full run through size 13, four shards | 186,642 lines |
| Cross-check against the census verdicts | PASS: every verdict has a line, and no operator with one class has a certificate |
| The 126 listed operators of size 13 | 6 BT, 9 C002, 5 CYCLE, 51 INJ, 6 NEED, 17 WIT, 26 ZERO, 6 without a certificate |
| The 37 listed operators of size 12 | 4 BT, 2 C002, 13 INJ, 6 NEED, 2 WIT, 6 ZERO, 4 without a certificate |
| `--replay --crosscheck` on the run | PASS: 169 certificates on 161 operators, 161 on F itself and 8 on T-SELF targets; 1,724 checks of claims pass, 1 is skipped, none fails; no reduct without w found |
| `--replay` on the known cases | PASS: 60 checks |
| `--hand` | PASS: the five head reductions of §5 |
| `--explain` on the 9 open operators, the 10 test cases and the two controls of WIT | done |
| `scripts/check.py` | infrastructure PASS, gate PASS; research experiments and formal NOT_RUN |
| `git diff --check` | PASS |
| `scripts/reproduce.py`, and a replay of the run from a clean export | see the issue thread |

`--replay` follows each claim on G_k for k = 0 to 4. It head-normalizes the actual term, with up to 4,000 steps and size 6,000, and decides N or H as in Lemma 2, through up to 200 inert heads. It reports SKIP when that is not enough. It also runs the search for a reduct without w of §6.

**Failed and repaired attempts.**
- The first search found no certificate for λx y z.y y (x (x (λu.y))). A leaf kept the unreduced argument λy.(G g) (λz u.α), so it missed the claim g (g (λx y.α)). Leaves now normalize their arguments, which Lemma 1 allows.
- The first replay of the run reported 250 failing checks. It stopped after 6 nested inert heads and called that a failure, but in G₃ and G₄ the w lies deeper. The replay now passes up to 200 inert heads and reports a check that it cannot finish as skipped. All 250 checks then pass.
- The first search for controls used the targets where a breadth-first search finds a reduct without w, through size 8. Of the five mutations then tried (g-inert, n-prefix, h-inert, h-as-n, no-base), none certified any of these 115 targets. The search now covers all operators with one class through size 13. It found controls for n-prefix and h-inert. The mutations g-args, no-unfold and h-from-n were added afterwards, and the first two have controls.

## 9. Limits

- NEED, BT and WIT are not reviewed. §2 and §5 are short ordinary proofs. Lemma 3ᴺ rests on the pointers of [binding-time-witness §1](binding-time-witness.md#1-instances-and-binder-pointers).
- §5 uses two standard theorems: standardization, and the fact that a term has a head normal form if and only if its head reduction ends.
- A certificate names finitely many fixed terms. It cannot follow leaves that grow at each step (§7), or iterates with parts that have no head normal form (§5).
- The search has bounds, and a miss is unknown.
- The run covers sizes 1 to 13. It certifies no operator with one class, which is evidence for the soundness of the script, not a proof. Four mutations have no control.
- The replay sees the iterates k ≤ 4 only.

## 10. Implications and next question

- The 33 of #163 now stand at 31 settled and 2 open. *(19 December 2026: all 33 settled after [iterate-normalization](iterate-normalization.md), none reviewed.)*
- Need, hypothesis (a), now holds for all 9 operators that were open, 8 by certificate and 1 by hand.
- With a proof of need, the diagnostic `--assume-need` of BT is a certificate. Need is a statement about the single family Gⁿ z, so a stronger NEED extends BT directly. Claims with a place for an argument that has an inert head would cover the growing leaves of §7.
- For the 2 left, only hypothesis (b) is missing: no closed operand in any reduct.
- *(19 December 2026: [tag-need](tag-need.md), #170, proves that need is equivalent to hypothesis (i) of the tag lemma of [redexes-13 §5](redexes-13.md#5-the-tag-lemma). A NEED certificate and a flow check on D D p, the route TAG-N, then give infinitely many classes without BT. It certifies both operators of #166 and 131,819 of the 186,642 normal operators through size 13. Not reviewed.)*

**Next question:** can it be proved that no reduct of Gⁿ z has a closed operand, for λx y z.y (λu.y) (x (x z)) and λx y z.y y (x (x (λu.z)))? A proof would settle both by the injection with H = I. A closed operand found instead would show that they need another route.

*Followed up in [iterate-normalization](iterate-normalization.md) (#166), which settles both operators without this question: Fⁿ w has a normal form containing w for every n, and Lemma O applies. The question itself stays open.*

## Commands

```sh
python3 -B experiments/small-census/need.py
python3 -B experiments/small-census/need.py --mutations
python3 -B experiments/small-census/need.py --operator 'λx y z.y y (x (x (λu.y)))' --explain
python3 -B experiments/small-census/need.py --operator 'λx y.y (x (λz u.y)) (x x)' --explain
python3 -B experiments/small-census/need.py --replay
python3 -B experiments/small-census/need.py --hand
```

- The first prints one line per known case and control, then PASS, in under a second.
- The second prints `caught` four times and `no control` four times, then PASS, in about 2 s.
- The third prints `NEED F itself` and the two claims of §1, each with its base and its step.
- The fourth prints `-` with the reasons, then `BT under need passes; need not shown`.
- The fifth prints one line per certificate of the known cases, then PASS.
- The sixth prints the five checks of §5, then PASS.

For the full run, make the census verdicts in a directory `$out` as in [abstraction-valued-selfcalls](abstraction-valued-selfcalls.md#commands), then run:

```sh
for i in 0 1 2 3; do
  python3 -B experiments/small-census/need.py --sizes 1-13 --shard $i/4 --out "$out/n-$i.tsv" &
done; wait
python3 -B experiments/small-census/need.py --crosscheck "$out"/n-*.tsv \
  --verdicts "$out"/v1-11.tsv "$out"/v12-*.tsv "$out"/v13-*.tsv \
  --open experiments/small-census/unsettled-13.txt --still-open "$out/still-13.txt"
python3 -B experiments/small-census/need.py --search --sizes 1-13 \
  --verdicts "$out"/v1-11.tsv "$out"/v12-*.tsv "$out"/v13-*.tsv
python3 -B experiments/small-census/need.py --replay --crosscheck "$out"/n-*.tsv
```

- The cross-check prints one line per size, census status, certificate status and route. It ends with `126 listed operators: 6 BT, 9 C002, 5 CYCLE, 51 INJ, 6 NEED, 17 WIT, 26 ZERO, 6 without a certificate` and PASS.
- The search prints the count of targets of §6, each mutation with the first operator with one class that it certifies or None, and `unmutated NEED certifies 0 of them`, in about 25 s.
- The replay prints one line per certificate, the totals of §8 and PASS, in about 40 s.
