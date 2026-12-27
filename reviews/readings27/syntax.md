> Read the [compiler and web supplement](../../notes/readings27/history.md) for the response and later replay.

# Independent syntax audit of the complete-history argument

## Verdict

**Conditional pass for the finite-stage lambda algebra; not a verified complete theorem.**
I found no counterexample to the displayed `C_n/M(r,n)` identities or to the first-hit diagonal. The construction is plausible once the totalizer/recursion compiler is made an explicit lemma. The semantic conclusion (and therefore the claimed observation-equivalence theorem) remains `PENDING`: its web projection, truth-token transfer, and cited uniform-power result are ordinary dependencies, not established by the two checked Lean inputs in this wave.

This review is independent of the existing wave-27 reviews. I inspected the base `dde4abed7877944bdc96303978318f77dbe41b08`, the bridge report, its `indices.md` and `support.md`, `A019`, `A111`, `common-output`, `multiple-arrows`, `erasure-counts`, and the cited archived `uniformPower` source at `abc3ba860f815bdf83188b12b8b1b582d5745e5c`.

## Syntax and computability checks

1. With `u = λz.z K(W) I`, `T = K(K(u))`, and
   `C_n = λv.F ((v T^n J) (v T^n H))`, the two finite replies are correct:

   - `M_n = K^n [C_(n+1), M_(n+1)]` gives
     `C_n M_n =β F (C_(n+1) M_(n+1))`.
   - `M_n = K^n [K(v), I]` gives `C_n M_n =β F v =β v` when `F v =β v`.
   - Every extra `T` past the `n` binders sends the pair to `u`, and
     `u J =β K(W)`, so the oversupply equation used by `Carry` follows.

   These are exactly the checked `ordinary`, `halt`, and `overflow` lemmas in
   `notes/wave27/bridge/Stage.md`; `StageFirst.md` is an expected failed
   experiment and is not evidence.

2. The intended compiler can be made total on each numerical address. For a
   proposed index `e`, define `G(e,(r,n))` by finite arithmetic on the first
   `n` edges, finite construction of all needed totalizer terms
   `h(s(e,a))`, and bounded enumeration of beta-conversion traces. This does
   not execute an unbounded evaluator. Kleene's recursion theorem supplies
   one `e` with `φ_e = G(e,·)`, as in `A019`/`A111`. Since the search at a
   fixed address is bounded, the resulting address program halts and the
   totalizer term is beta-equal to its returned finite syntax.

   This is a sound route, but the bridge does not state this compiler as a
   standalone totality/equation lemma. The recursion-theorem citation alone
   is therefore not a formal verification of the full family.

3. Beta equality is c.e.: enumerate finite conversion sequences. Hence every
   hit test is finite at a fixed stage and every actual forbidden equality is
   eventually tested. `r_n` is computable from the first `n` enumerated edges,
   and `r_(n+1)(r_n(i)) = r_(n+1)(i)` gives the required address extension.

4. The first-hit induction is correct. At the first hit at depth `n`, for
   `t ≥ -n`, the entry is `F^(n+t)` of the depth-`n` reply. A distinct-root
   equality is then assigned `m` and `a`; an equality to `v ∈ S` is assigned
   a different member of `S`. Since both assigned values are fixed, the
   certified equality contradicts the distinct list. A later merger cannot
   repair this finite contradiction. Conversely, an eventual unwanted
   equality has a finite witness and appears at a stage where the relevant
   roots are still distinct/nonzero. This establishes the syntactic claims
   about E-related rows and avoidance of `S`, assuming the compiler lemma.

5. The program-index extension in `indices.md` correctly identifies a needed
   repair: freeze the first hit's root assignment forever. Without freezing,
   later E-mergers can make the earlier constant assignment inconsistent.
   With freezing, a hit in the third test makes the selected row beta-equal
   at every time to the literal constant-history program `c(v)`, so finite
   traces plus finite beta certificates contradict the procedure's two
   assumptions. The result is only for the explicitly quantified uniformly
   enumerable list of procedures and exhaustive finite `S`; it is not a
   universal return theorem.

## Semantic dependencies still pending

- `Carry.md` proves only the abstract `Stage.cut` implication from the
  supplied monotonicity, stage, and finite-orbit hypotheses. It does not
  prove that the lambda web supplies those hypotheses.
- `support.md` follows the finite-core argument, but the projection claim in
  `notes/resolution/multiple-arrows.md` is not formalized. In particular, a
  complete proof must explicitly preserve/reflect all clauses at selected
  nonatoms and justify the abstraction case when fresh single-clause tokens
  project to an original web. The report's phrase “the completion preserves
  this witness” is not by itself enough.
- Equality of interpretations with `Z = ⋃_k f^k(Σ)` is plausible: arbitrary
  closed prehistories give `Z ⊆ ⟦X⟧`, and the finite-pool cut gives the reverse
  inclusion token-by-token. But the arbitrary-web projection and the exact
  union/fixedness argument remain ordinary proof obligations.
- Observation transfer uses the converse truth-token lemma from
  `erasure-counts.md` for arbitrary contexts/binders. The report's final
  sentence about abstracting extra names is only a sketch. The forward
  transfer also relies on the archived `uniformPower` theorem from commit
  `abc3ba8`; I did not treat that external source as independently replayed
  in this base tree.

Thus the bridge is a strong conditional obstruction to recovering fixedness
from the advertised observations, but it does not yet establish the theorem
as a self-contained proof on the approved problem. It also explicitly does
not imply infinitely many beta-distinct fixed points: the histories can all
remain nonfixed.

## Evidence and reproducibility

- Base audited: `dde4abed7877944bdc96303978318f77dbe41b08` (parent/base
  `2d6fe3160a8816a06a16f183d0a870122a509a89`).
- Checked source statements: `notes/wave27/bridge/report.md` §§construction,
  first hit, support, and limits; `indices.md` §§freezing and limits;
  `support.md` §§finite support/projection; `Stage.md`; `Carry.md`.
- The checked Lean snippets report no `sorryAx` in `Stage.md` or `Carry.md`;
  the intentionally failed `StageFirst.md` was excluded.
- No files in the audit tree were modified. This review is the only file
  written, at the requested external path.
