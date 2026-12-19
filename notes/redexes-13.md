# Closed operators of size 13 with redexes

19 December 2026 · [Issue #168](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/168) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/168#issuecomment-7874067566) · base 8353d26 · [script](../experiments/small-census/redexes13.py)

**Status: not reviewed.** Q001 stays open. The result is a bounded census with a certificate for each term, plus three arguments by hand: Lemma 1 (§2), the tag lemma (§5) and its two grammars (§5). No Lean was written. Lean: NOT RUN. The script imports `check.py`, `eleven.py` and `twelve.py` of the [operator audit](../reviews/operator-twelve.md) unchanged. For two terms it also imports `witness.py`, unchanged.

## Result

**Theorem (bounded census, not reviewed).** Let F be a closed λ-term of size 13 with a redex. Then F has exactly one closed β-fixed class or countably infinitely many. Of the 441,860 such terms, 172,469 have one class and 269,391 have infinitely many.

- **Size bound.** [operator-twelve](../reviews/operator-twelve.md) (reviewed) settles every closed term of size at most 12. [census-13](census-13.md) and its follow-ups settle the 138,606 normal terms of size 13, by routes not yet reviewed. **If those routes and this note hold, every closed term with finitely many classes, at least two, has at least 14 nodes, and so has every term β-equal to it.** Before this note the bound for all representatives was 13 ([passive-shapes](passive-shapes.md)).
- **The verdicts here do not depend on census-13.** 377 terms reach a normal operator of size 13. Its verdict then comes from the tests of the reviewed audits (the simple tests and erasure), never from a later route.
- **How the terms divide.** Size counts variables, abstractions and applications.

  | Route | Terms | One class | Infinitely many | Where |
  | --- | ---: | ---: | ---: | --- |
  | developments reach a normal operator of size ≤ 13 | 441,038 | 172,166 | 268,872 | §1 |
  | λI ([C017](../research/claims/C017.md)) | 109 | | 109 | §1 |
  | erasure F z =β F I | 302 | 302 | | §1 |
  | normal form within the developments, first head or guard | 349 | | 349 | §1 |
  | weak head cycle ([Address.zeroFunction](../formal/FrontierResearch/Address.lean)) | 11 | | 11 | §2 |
  | route through inert operators ([Address.infinite](../formal/FrontierResearch/Address.lean)) | 10 | | 10 | §2 |
  | divergent pattern of `twelve.py` | 16 | | 16 | §2 |
  | first head after head reduction ([Head.firstArgument](../formal/FrontierResearch/Head.lean)) | 17 | | 17 | §3 |
  | normal form found by leftmost-outermost reduction | 3 | | 3 | §4 |
  | erasure at the second power | 1 | 1 | | §4 |
  | Theorem WIT ([witness-flow](witness-flow.md)) | 2 | | 2 | §6 |
  | the tag lemma | 2 | | 2 | §5 |
  | **all** | **441,860** | **172,469** | **269,391** | |

  The first four rows are the tests of [operator-twelve §2](../reviews/operator-twelve.md#2-operators-with-redexes) at size 13. They leave 62 terms, and the other rows settle those.
- **New arguments.** All three are proved by hand below and checked by the script on the terms where they are used.
  - **Lemma 1 (§2).** An operator whose weak head reduction cycles, or stops at a variable other than x, stays inert whatever term replaces x. It settles 11 terms as zero functions and 10 by protected routes.
  - **The tag lemma (§5).** The tagged fixed points of C017 work without λI if no reduct of D D p loses p or contains Ω. It settles (λx.x x) (λx y z.x x y) and (λx.x x) (λx y.x x (λz.y)). For these two, WIT and BT fail and every F X has the same Böhm tree.
  - **Two grammars (§5)** prove both hypotheses of the tag lemma for these two operators.
- **One term needs a second power.** F = λx y.(λz.z z) (y (x (λz.y))) has one class. Its normal form λx y.y (x (λz.y)) (y (x (λz.y))) has 15 nodes. F² X =β λy.y (y y) (y (y y)) for every X, so F² is constant and its value is the only fixed class.

## 1. Method

- **Enumeration.** `check.raw(13, 0)` gives the 580,466 closed terms of size 13. Of these, 138,606 are β-normal. They are the same set as `check.normal(13, 0)`, and census-13 counts the same number.
- **Transfer (441,038 terms).** Iterate complete developments, at most ten rounds and at most 250 nodes (`check.path`, as in operator-twelve §2), until a normal operator of size at most 13 appears.
  - The rounds give 379,520, 55,784, 5,218, 451, 44, 18, 2 and 1 terms.
  - The normal operator gets its verdict as in [twelve.py](../experiments/operator-audit/twelve.py), line 186:
    - one class: constant, or erasure Fᵏ z =β Fᵏ I at power k ≤ 3;
    - infinitely many: first head, Guard.Safe or active arguments.
  - 524 terms reach a normal operator that the tests leave: 27 at size 9, 496 at size 10 and 1 at size 12.
    - The audits give every operator of size at most 11 that the tests leave infinitely many classes.
    - At size 12 the audit tries erasure at the fourth power first. The operator reached fails that test, so it is infinite.
  - No term with a redex reaches a size-13 operator that the tests leave. The script checks this.
- **Routine tests (760 of the other 822 terms)** are those of operator-twelve §2:
  - λI terms ([C017](../research/claims/C017.md)): 109, infinitely many;
  - erasure F z =β F I: 302, one class;
  - a normal form of at most 82 nodes within the developments, with first head (299) or Guard.Safe (50): infinitely many.
- **New tests for the remaining 62 (§2–§6).** Each is a certificate: a found join, a found reduction or a checked syntactic condition. The bounds of the search can only leave a term unsettled, and none is.

## 2. Inert operators

`Inert m` in [Address.lean](../formal/FrontierResearch/Address.lean) says that no reduct of m is an abstraction. `At p t x` follows a route p into t, through binders and both arguments of applications, and asks that the operator of every application passed be inert. `Protected p b` asks that At p (b[X/x]) X hold for **every** term X, where x is the outer bound variable.

**Lemma 1.** Let m be a term and x a variable. Suppose weak head reduction of m either

- (a) reaches a weak head normal form y N₁ … Nₖ with y a variable other than x, or
- (b) reaches reducts sⱼ and sₖ, j < k, with sₖ = sⱼ P₁ … Pₗ for some l ≥ 0.

Then for every term X, no reduct of m[X/x] is an abstraction.

*Proof.*
- Before its end, every weak head reduct has an abstraction applied to an argument at its head. In case (a) the end has the head y ≠ x. So x is never the head on the way.
- A weak head step s → s′ gives s[X/x] → s′[X/x], also a weak head step, by the substitution lemma.
- Case (a): m[X/x] reduces by weak head steps to y N₁[X/x] … Nₖ[X/x]. This is a weak head normal form, and not an abstraction.
- Case (b): s → s′ gives s P → s′ P. So the steps from sⱼ to sₖ repeat forever with more arguments, and the weak head reduction of m[X/x] never ends.
- By standardization, a term with an abstraction reduct reaches an abstraction by weak head reduction. [WeakHead.factor](../formal/FrontierResearch/WeakHead.lean) is the factorization in Lean. Weak head reduction is deterministic. In case (a) it ends at a term that is not an abstraction, and in case (b) it never ends. ∎

**Cycles (11 terms).** For closed F, case (b) gives Inert F, and Address.zeroFunction gives infinitely many classes. Example: F = (λx.x x) A with A = λx.x x (λy z.z). Here F → A A → A A (λy z.z), and the second reduct is the first one applied to one argument. The script finds the cycle by comparing each weak head reduct, and each of its operator prefixes, with all earlier reducts.

**Routes (10 terms).** The script follows head reduction of F, and leftmost-outermost reduction to a normal form when one exists. For each reduct λx.b it looks for a route to x. The route may pass binders and applications whose operator satisfies Lemma 1 with the current index of x. Then Protected p b holds, and Address.infinite gives infinitely many classes, since F =β λx.b. Every route found passes a self-application:

- Six terms reach λx y.(λz.z z) (λz.z z) x or λx y.(λz.z z x) (λz.z z x) x, among them λx y.(λz.z z) (λz.z z) x itself. The route is [body, right]: x is the argument of an operator whose weak head reduction cycles.
- Four terms reach λx.(λy.y y) (λy.y y) (λy.x) or λx.(λy.y y (λz.x)) (λy.y y (λz.x)) (λy.x). The route is [right, body]: through λy.x, the argument of a cycling operator.

**Patterns (16 terms).** `twelve.divergent` is from the reviewed audit. It finds a common reduct with Ω (`Address.omegaInert`) or with one of six other inert patterns, and Address.zeroFunction applies. All 16 here match Ω.

## 3. First heads by head reduction

Head.firstArgument needs only F =β λx y₁ … yₖ.x M₁ … Mₙ. It needs no normal form, and the arguments are arbitrary. Head reduction finds such a head normal form for 17 terms whose normal forms, if any, lie beyond the bounds. Example: λx y.(λz.z z) (λz.x (z z)) reduces by head reduction to λx y.x ((λz.x (z z)) (λz.x (z z))).

## 4. Normal forms outside the developments

Leftmost-outermost reduction runs for at most 3,000 steps and 3,000 nodes. It finds normal forms that ten complete developments miss.

- **(λx.x x) (λx.x (λy.x) (λy.x))** reduces to λx.x (λy.x) (λy.x), of 8 nodes. With A for this normal form and Kⁿ = λy₁ … yₙ.A:
  - A A → A K¹ K¹ → K¹ K² K² K¹ → A K² K¹;
  - then → K² K³ K³ K¹ →* A K¹ → K¹ K² K² → A K² → K² K³ K³ →* A.
  - A has a first head, so the term has infinitely many classes.
- **λx y.(λz.z z) (y x (λz.y))** and **λx y.(λz.z z) (y (λz.y) x)** have normal forms of 15 nodes: λx y.y x (λz.y) (y x (λz.y)) and λx y.y (λz.y) x (y (λz.y) x). In both, x is an argument of the variable head y, a protected route of `twelve.protected`. So Address.infinite gives infinitely many classes.
- **λx y.(λz.z z) (y (x (λz.y)))** has the normal form G = λx y.y (x (λz.y)) (y (x (λz.y))), of 15 nodes.
  - G X = λy.y (X (λz.y)) (y (X (λz.y))).
  - So G (G X) contains G X (λz.y), which reduces to (λz.y) (…) ((λz.y) (…)) and then to y y.
  - Hence G (G X) =β λy.y (y y) (y (y y)) =: c, whatever X is.
  - A fixed point X satisfies X = G (G X) = c, and G c = G (G (G c)) = c. So c is the only fixed class.
  - The script finds the join F² z =β F² I with `check.meet`.

## 5. The tag lemma

[C017](../research/claims/C017.md) builds fixed points of a λI operator with a tag inside. Its proof needs only two facts about the tag, and the λI condition is one way to get them.

**Tag lemma.** Let F be closed and D = λd p.F (d d p). Let Pᵢ = Ω (λz.eᵢ), where the eᵢ are distinct closed normal terms without Ω, and let Xᵢ = D D Pᵢ. Suppose that for a variable p:

- (i) every reduct of D D p contains p free;
- (ii) no reduct of D D p contains Ω as a subterm.

Then the Xᵢ are pairwise β-distinct fixed points of F, so F has infinitely many closed fixed classes.

*Proof.*
- **Fixed points.** Xᵢ → (λp.F (D D p)) Pᵢ → F Xᵢ.
- **Lifting.**
  - Pᵢ is no abstraction, and its only reduct is Pᵢ itself, since Ω → Ω.
  - Take a redex of R[Pᵢ/p] outside the copies of Pᵢ. Its operator cannot be a copy of Pᵢ, so it is (λy.A[Pᵢ/p]) B[Pᵢ/p] for a redex (λy.A) B of R.
  - Its contractum is (A[B/y])[Pᵢ/p].
  - So every reduct of Xᵢ is R[Pᵢ/p] for some reduct R of D D p.
- **Ω marks the copies.**
  - Suppose Ω occurs in R[Pᵢ/p] at a position π of R. Then R|π is no p, since Pᵢ ≠ Ω.
  - If R|π contained p at a position ρ, then Ω|ρ = Pᵢ. That is impossible: Pᵢ has more nodes than Ω.
  - So R|π[Pᵢ/p] = R|π = Ω, against (ii).
  - Hence Ω occurs in R[Pᵢ/p] exactly at σ·left for each position σ of p in R.
- **Conclusion.**
  - Suppose Xᵢ =β Xⱼ. By Church–Rosser they have a common reduct R[Pᵢ/p] = R′[Pⱼ/p].
  - By (i), R contains p. So Ω occurs in this term, at σ·left say.
  - By the previous step, σ is a position of p in both R and R′. The subterm at σ is Pᵢ and also Pⱼ. So i = j. ∎

For a λI operator, C017 gets (i) because λI reduction keeps free variables. It marks the copies by the vacuous binder of λz.eᵢ, which no other abstraction of a λI reduct has. The two operators below are not λI, so Ω marks the copies instead, by (ii).

*(19 December 2026: [tag-need](tag-need.md), #170, proves that (i) holds if and only if F has need, and that (ii) can be weakened to: no reduct of D D p has Ω as an operator. A flow analysis on D D p checks the weaker condition. With a NEED certificate for need, this route, TAG-N, certifies 131,819 of the 186,642 normal operators through size 13, and none with one class. For the two operators below, NEED gives no certificate, and the grammars remain the proof of (i). Not reviewed.)*

**The two operators.** Let δ = λx.x x and F = δ B with

    B₃ = λx y z.x x y      (F → B₃ B₃ → λy z.B₃ B₃ y)
    B₄ = λx y.x x (λz.y)   (F → B₄ B₄ → λy.B₄ B₄ (λz.y))

- So F X =β λz.F X in the first case, and F X =β F (λz.X) in the second.
- The Böhm tree of F X is the same for every X: λz₁ z₂ z₃ … in the first case, and unsolvable in the second. So no argument through Böhm trees can separate fixed points.
- [binding-time-witness](binding-time-witness.md) (BT) and WIT give no certificate. Their head reducts have the closed operand B in B B.

**Grammars.** Write C[·] for a context of the shape:

    case 3:  C ::= R [·] | λz.C              (λz⃗.R [·])
    case 4:  C ::= R (λz₁ … zₖ.[·]),  k ≥ 0

Here R ranges over

    ℛ    ::= F | B B | λy.C[y]
    𝒟    ::= λd q.C[d d q]
    𝒢(v) ::= D D′ v  |  (λq.C[G]) v with G ∈ 𝒢(q)  |  C[G] with G ∈ 𝒢(v)

with D, D′ ∈ 𝒟 and v a variable. The binders of C capture nothing in the hole.

**Claim.** ℛ and 𝒟 consist of closed terms, and 𝒢(v) of terms whose only free variable is v. None contains Ω. Each set is closed under reduction. Since D D p ∈ 𝒢(p), with D = λd q.F (d d q) ∈ 𝒟, hypotheses (i) and (ii) hold.

*Proof.*
- **Free variables.** Every member of ℛ and of 𝒟 is closed. The members of 𝒢(v) have exactly the free variable v, by induction on the grammar.
- **No Ω.** An occurrence of Ω = δ δ needs an application with δ on both sides. The operators in these terms are R, D D′, λq.C[G] and D. None is δ: R is closed, so C[y] ≠ y y; D has two binders; C[G] ≠ q q. The operands are B, d d q, v, G, λz⃗.G, the terms D′ and the variables y. None is δ.
- **Redexes.** A redex lies inside an R, inside a D, inside a G, or at one of these places:
  - **F → B B**, and B B → λy.C[y] with C = λz.B B [·] in case 3 and C = B B (λz.[·]) in case 4.
  - **R a → C′[a] for R = λy.C′[y].** In case 3, λz⃗.R a becomes λz⃗.C′[a], again of the shape λz⃗.R′ [·]. In case 4, R (λz⃗.a) becomes C′[λz⃗.a] = R′ (λz⃗′ z⃗.a). The argument a is never an operator.
  - **D D′ → λq.C[D′ D′ q]** for D = λd q.C[d d q]. Then (λq.C[D′ D′ q]) v is a term of the second kind, since D′ D′ q ∈ 𝒢(q).
  - **(λq.C[G]) v → C[G[v/q]]**, and G[v/q] ∈ 𝒢(v) after renaming.
  - In each case the result lies in the same set. ∎

**Checks (`--tags`).** For both operators:

- D D p ∈ 𝒢(p).
- A breadth-first search through reducts of at most 100 nodes finds 132,063 of them. It stops after the level at which 100,000 terms are passed. All are members.
- 2,000 random members, from seed 168 and depth budget 4, and all 13,179 of their one-step reducts are members.
- All of these terms contain p and no Ω.
- Each recognizer rejects the D D p of the other operator.
- **Controls:**
  - Without the alternative λy.C[y] in ℛ, closure fails for both grammars.
  - For λx.(λy z.z) (x x) and λx y.(λz.z z) (y (x (λz.y))), which have one class, the search finds a reduct of D D p without p.

## 6. Theorem WIT

`witness.py` certifies λx.(λy.y y) (λy z.y y x) and λx.(λy.y (λz.y)) (λy.y x y) with Theorem WIT applied to F itself.

- Theorem WIT assumes only that G = λa.T is closed.
- Its flow Φ holds under arbitrary β-reduction ([witness-flow §1](witness-flow.md#1-labels-and-the-flow-φ)), so redexes in G are allowed.
- Theorem WIT is not reviewed.

## 7. Validation

At base 8353d26 plus this change, Python 3.13 on macOS:

| Command | Result | Time |
| --- | --- | ---: |
| `redexes13.py` | PASS: counts, rounds, certificates, verdicts and the digest of all 441,860 verdicts | 30 s |
| `redexes13.py --every` | PASS: every test on the 822 direct terms, and the six INF tests other than WIT, tag and patterns on the 172,166 transferred terms with one class, give no term both verdicts | 281 s |
| `redexes13.py --controls` | PASS: three wrong tests are each caught by a conflict: every operator inert, any head normal form a first head, a repeated head a cycle | 10 s |
| `redexes13.py --tags` | PASS: the checks and controls of §5 | 84 s |

The digest is f1ad5f99…3a97ec. `scripts/check.py`, `git diff --check` and `scripts/reproduce.py` from a clean committed checkout are recorded on the issue.

## 8. Failed and repaired attempts

- **First check of the tag lemma.** A breadth-first search of the reducts of D D p, capped at 60 nodes, passed for both operators. But it passed without content: the first contraction of D D already gives 62 nodes, and the control with one class also passed. The grammars of §5 replace it.
- **First control of the cycle test.** The control treated an exhausted step budget as a cycle. No direct term exhausts the budget, so the control was not caught. The control now compares heads only, and the consistency run includes the transferred terms with one class. That control is caught.
- **WIT and BT** fail on the two operators of §5. `template.py` gives no certificate for the term with one class in §4 ("no p").
- **A first estimate** put 43 terms among the zero functions outside the patterns of `twelve.py`. The 43 divergent terms outside the patterns split instead as follows: 17 first heads, 11 cycles, 10 routes, 2 WIT, 2 tag and 1 late normal form.

## 9. Limits

- The verdicts rest on the Python implementations, on three arguments by hand (Lemma 1, the tag lemma, the grammars), and on Theorem WIT for two terms. None of these is reviewed.
- The size bound 14 also needs the unreviewed routes of census-13 for the normal operators of size 13.
- The routine certificates come from the audits through size 12. Those audits are reviewed, but their Lean files were not built here.
- All searches are bounded. The counts per route depend on the bounds, and the verdicts do not.
- Terms of size 14 and the general finite case of [C006](../research/claims/C006.md) are not covered.

## 10. Implications and next question

- With census-13, every closed term of size at most 13 has one or infinitely many fixed classes, if the unreviewed routes hold. So a finite counterexample above one needs 14 nodes in every representative.
- The tag lemma separates fixed points that agree on their Böhm trees. Its hypotheses ask only that the tag survive and stay recognizable. They concern the reducts of one term, D D p, rather than of all Fⁿ z.

**Next question.** Does the tag lemma, with hypotheses (i) and (ii) checked by a grammar or by a flow analysis like WIT, settle operators that WIT, BT and NEED leave, at size 13 and in the families of §2?

## Commands

    python3 experiments/small-census/redexes13.py            # 30 s
    python3 experiments/small-census/redexes13.py --every    # 281 s
    python3 experiments/small-census/redexes13.py --controls # 10 s
    python3 experiments/small-census/redexes13.py --tags     # 84 s
    python3 experiments/small-census/redexes13.py --list     # also print the 760 routine terms
