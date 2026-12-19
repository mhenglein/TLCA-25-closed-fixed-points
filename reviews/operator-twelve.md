# Every closed operator of size at most twelve

19 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/153#issuecomment-7863597274) · [Totals](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/153#issuecomment-7863680609) · [Hand proof review](passive-shapes-12.md) · [Replay](../experiments/operator-audit/twelve.py) · Base `f4607a798e874822c1b6a0e4e7ef882df46822f8`

**Any counterexample with finitely many fixed classes above one needs at least 13 nodes in every representative.** A node is one variable occurrence, abstraction or application. The count of fixed points is modulo pure β for arbitrary closed inputs, including divergent ones. Operator counts below distinguish syntax up to renaming, even within one β-class.

| Syntax | One fixed class | Countably infinite | Total |
|---|---:|---:|---:|
| [Through 11](operator-eleven.md) | 15,189 | 26,083 | 41,272 |
| Size 12, normal | 9,747 | 25,421 | 35,168 |
| Size 12, with redexes | 38,549 | 58,453 | 97,002 |
| **Through 12** | **63,485** | **109,957** | **173,442** |

The normal totals agree with the [census on the branch](../notes/passive-shapes.md#6-census). The enumeration here uses separate syntax and derives the verdicts without reading its results. The evidence combines exhaustive finite computation, ordinary proofs and individual Lean statements. The unrestricted [question](../research/problem.md) remains open.

## 1. Normal operators

Use the [size-ten generator](operator-audit.md#3-the-remaining-normal-operators) by a full binder prefix, one head and the list of operands with their application costs charged. For each size-twelve tree use the first successful rule. The tests for 0 occurrences, first head, [Guard.Safe](../research/claims/C023.md) and [active arguments](operator-audit.md#2-which-arguments-can-be-applied) give 9,254 constants, 14,268 first heads, 8,353 guards and 2,418 active passes. A constant gives one class. The other three give infinitely many. For 457 further rows the second power and for 35 the third power satisfy Fⁿ z =β Fⁿ I openly. Substitution of every fixed input for z gives uniqueness.

**The remaining 383.** A fourth power equality gives one more unique case, λx y.y y y (x K(y)) where K(V) = λz.V. The other 382 have infinitely many fixed classes.

* For 89 take an occurrence of x protected by a path through binders and inert applications, using [Address.infinite](../formal/FrontierResearch/Address.lean#L253). A head bound locally remains inert after filling x by any term, including under further binders. Both left and right edges require this check on the operator of the application. No condition is imposed on other occurrences of x.
* For 270 the first transfer is [separation into two equations](operator-eleven.md#separating-one-equation-into-two), and for two it is inclusion via a mixed body. Three further separations use r x = x x. They pass through terms above the small search's size limit of 82. The proof generator uses explicit rotations there. In every case the kernel checks the two open equations, the leaf proof and the resulting infinite count. It does not require correctness of a proposed syntactic abstraction to be taken on trust.
* The exact [18 listed terms](../experiments/operator-audit/twelve.py#L15) have ordinary proofs in the [hand review](passive-shapes-12.md#the-hand-cases). They comprise the eight divergent cases, the eight substitutions and the first and fifth of the first five multiple-call cases. The membership check precedes only the last three explicit rotations. A missing or unexpected name fails the set or cardinality check or requires a checked proof.

For use as a table in §2 the same generator records the smaller-size verdicts, using the earlier audits at [ten](operator-audit.md) and [eleven](operator-eleven.md). Every smaller normal case left by the simple rules has an infinite count there. The table has 48,036 distinct normal expressions.

## 2. Operators with redexes

Use the independent [raw grammar](../experiments/operator-audit/check.py#L331) of variables in scope, one binder, or an application at each size split. The three constructors are disjoint and exhaust syntax. At a variable with d surrounding binders there are d choices. The script checks closure, size, absence of duplicates and exact agreement of the normal subset with the preceding table.

Take successive complete parallel developments until a first hit in the table, up to ten presentations, stopping expansion above 250 nodes or at a syntactically stationary development. β-equivalence gives equality of the fixed sets. The hit counts at rounds zero through seven are respectively

    35,168    84,316    11,532    942    61    3    2    1.

The **145** without a hit have separate proofs. There are 66 [λI](../research/claims/C017.md) proofs, 34 conversions to a first head, one conversion to a safe guard and 29 open erasures F z =β F I. This leaves 15 which convert to operators with no abstraction reduct. All 15 give infinitely many fixed classes by [Address.zeroFunction](../formal/FrontierResearch/Address.lean#L321).

### The changing argument

Here are the individual targets used for the last 15, with K as above and δ = λv.v v. Nine convert to Ω = δ δ and one to Ω K(δ). For the other five write

    A = λv.v K(v v)        B = λv.v (v K(v))         C = λv.v v K(v)
    D = λv.v K(v) v        E = λv.v v v.

Each of the following reductions takes one or more weak head steps. The completed paths for four of the operators are

    A A         →⁺ A A
    C C         →  C C K(C)
    D K(D) D    →⁺ D K(D) D
    E K(E)      →⁺ E K(E).

For B B the argument changes. Suppose t reaches B by weak head steps. Then

    B t → t (t K(t)) →* B (t K(t)),
    t K(t) →* B K(t) → K(t) (K(t) K(K(t))) → t →* B.

Thus each new argument again reaches B. Starting with t=B gives arbitrarily long weak head paths. Equivalently the second line holds for **any** t with this property. A repeated literal spelling is unnecessary. In every case [weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284) and determinism exclude an abstraction reduct. The Lean proof uses exactly this implication and then transfers the count by a supplied conversion to the target.

## 3. Checks and limits

From the repository root run

```sh
python3.12 -B experiments/operator-audit/twelve.py
cd formal
python3.12 -B ../experiments/operator-audit/twelve.py --stdin | LEAN_NUM_THREADS=1 lake env lean --stdin
```

* The first command checks the counts and reports a digest of the ordered rows of size 12, pairing raw syntax and verdict. The digest is `140fd3515a229978ff41931ba3cc723df8a997b057349c42bf02fa1986cc7821`.
* The second emits 365 individual normal proofs and 145 additional proofs on the original terms. All 510 `at12_` results reported just propext and Quot.sound with the pinned toolchain. Each conclusion is [Infinite or Unique](../formal/FrontierResearch.lean#L268) on closed inputs. Imported generator helpers also print their own axiom reports. No full library build is needed in the provisioned checkout.
* A separate review obtained both enumeration counts by independent recurrences and matched all 110,826 development steps of the raw search with a named-environment implementation. It checked the hand set against the proofs and obtained the same totals. This was a review-time cross-check. The retained replay uses the published de Bruijn implementation of the earlier audits.
* The kernel statements do not cover enumeration completeness, the preliminary simple tests, the 18 hand proofs, or every reduction leading into the table. The separate [symbolic replay](passive-shapes-12.md#symbolic-replay) checks open reductions used in the companion census. A search cutoff is never used to infer absence of a normal form.

No restriction on fixed point representatives is part of this exclusion. It does not show that a larger operator has any finite count above one. A subsequent unrestricted test would have to handle an old input moving between different applications under substitution, where a fixed protected path as in §1 can fail.
