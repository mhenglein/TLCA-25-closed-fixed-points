# Review of two independent inputs

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7845490641) · [First obstruction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7845609158) · [Split test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7845765131) · [Private names](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7845799209) · [Cancellation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7846013139) · [Products](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7846082742) · [Order](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7846160953) · [Duplication](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7846521842) · [Two covers](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7846886160) · [Proofs](../notes/mixed-arguments.md)

Worker `codex/tlca25-captured-arguments-20261217` from e060f5b5, main b93cc680. Compared with
[open inputs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/1c31db190e629a9cdbd044d6e100b61daac419a1/notes/paired-inputs.md)
and [the table obstruction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/1c31db190e629a9cdbd044d6e100b61daac419a1/notes/axes.md).
The latter includes actual histories failing to give a closed table of
solutions. This investigation asks what would be required to have a
return at two **open** independent solutions, even for a specially
chosen table.

## Tests and corrections

1. **An open neutral head.** One reviewer proposed H z=z z with
   fixed abstraction I₀. It is indeed invalid to infer that all
   solutions of an arbitrary H with H z a zero must be zeros.
   The proof first shows this only for the chosen driver, by a
   finite cut past all pending releases. The two open axes with
   a closed zero centre then exclude a neutral head of H z. The
   general statement specifies a closed fixed zero as centre.
   Under finite count it is supplied by the collision.
2. **Survival at every right field.** Separate names for each
   surviving copy would not suffice. The common endpoint has the
   same two global private names on both arms. Every right field
   is itself a reduct of the mixed zero needing both. Every one
   of its private names is therefore covered by the opposite
   records. A one-colour region cannot contain the entire field.
   Projection retains the opposite covers inside each individual
   field. Need of both colours after the edit follows by restoring
   the generic solutions. This is an argument along two forward
   histories and uses no inverse lookup through the five-step
   counterexample. After a further review challenge the actual
   two-cover implication was checked by Lean. See below.
3. **One site and one equation.** No assumption about a single
   globally distinguished branch. Erase dead sites jointly only
   at the chosen endpoint, retaining all its live sites. The generic
   driver is used with its own four pending forms. In particular an
   equation at the two private letters is transported to prescribed
   solutions by reading the calls at the shared positions. Merely
   applying the result about the different A140 syntax, or asserting
   agreement on all closed solutions, would leave a gap. Read both
   histories first at a common depth, then substitute the two
   solutions even if this creates extra redexes. Pruning retains
   an outer C[ ] with C[z]=H^n z. The input N of (3) is the
   surviving field, not the entire C[N]. For (4)
   the surviving generations i,j need not bound the generations at
   erased calls. The corrected cut depths are i+t,j+t for one
   sufficiently large t. The argument for each colour has its own t.
4. **Stationarity.** A map a↦a, b↦a, c↦c is already invertible
   on its stable image and fails to be injective on the whole set.
   The extra corollary in §3 assumes global injectivity for a
   contradiction. Then cancel the common prefix of powers on the
   closed identity. The one-copy example in §8 has a proper stable
   image and an inverse there, yet distinct open powers.
5. **Attempt to remove the width bound.** A single surviving field
   cannot be chosen when the two slots move through different powers
   at a turn. The example in §4 defeats that extension even on an
   injection. A two-binder base code from early testing did not
   make the arity test on A immediate. In the tested version the
   base starts at seven, U at six, the tag at eight. The other six
   in a U turn and the six and seven in a tag turn have too many
   leading binders to match D. The first turn in the tag code closes
   the inert argument over the five unused binders without capture.
6. **Partial heads and transient points.** A reviewer noted that
   comparing only the exponents would not exclude an input entering
   a cycle or merging after one step. The pure comparison `force`
   is proved by strict descent on a finite pure display, before
   cancellation. `reveal` uses a decreasing finite head trace when
   passing to the next full turn. At an arbitrary degree-zero term
   the comparison stops with a β-equation. No shape is imposed
   inside it. The two displacements must be combined first on the
   same orbit and then on two different orbits. This gives (8)
   for all indices, not just a claim about eventual overlaps.
7. **Recovering the label.** The initial argument used four fields
   and fixed inputs. Dropping tests on the last two gives ordered
   recovery even if the first two are nonfixed. Retaining the
   information from the last two separately gives (9)–(10).
   Neither the axes nor injectivity by itself would supply a second
   fixed solution. The independent eight-argument restart gives
   actual atoms and distinguishes them from products. Iterating
   the same product on a single atom now gives infinitely many.

8. **F versus G.** A review questioned whether F itself fixes
   Z(t). The literal path `zRed : Red (Z t) (F (Z t))` proves
   that by symmetry in β. The composed theorem `zFixed` concerns G,
   as does `many`. The stronger atom claim uses the actual Z term.
9. **One-copy control.** The cofinal family in §8 extends full
   development because the generators are normal and only the
   initial D₁ D₁ is exposed outside the fields. Any duplication of
   x before reaching a complete turn would have to survive to
   a display by the use of every binder. The path value is needed
   only there. This part is an ordinary proof independent of the
   stdin test.

## Replay

Use Python 3.12 and Lean 4.33.1 from the branch root.

```sh
set -eo pipefail
python3.12 -B experiments/captured-arguments/mixed_check.py | diff -u results/captured-arguments/mixed.json -
cd formal
LEAN_NUM_THREADS=2 lake build FrontierResearch.Stages FrontierResearch.FastestPoint.Development
python3.12 -B ../experiments/captured-arguments/mixed_lean.py | LEAN_NUM_THREADS=1 lake env lean --stdin
```

The [finite trace](../experiments/captured-arguments/mixed_check.py)
verifies the three literal head computations by de Bruijn substitution.
It uses five payloads including divergence and a captured argument
under an inner binder. On F with a free input it finds 2, 10 and 68
live uses at the first three displays. It checks 6,561 arithmetic
splits, of which 228 would lose the displacement by using only
the first child. A separately specified tree evaluator tests all
3,873 ordered trees with up to five leaves on three labels. It
selects ten individual turns per tree, with a fixed pseudorandom seed,
and reads the tree again at every step. Of 38,730 turns, 7,729 are at
the root. The other two fields are also eligible for changes.
No exhaustive assertion about reduction orders follows from this
test. The [JSON](../results/captured-arguments/mixed.json) records
the checks and the pending head arities.

The [Lean test](../experiments/captured-arguments/mixed_lean.py)
asks five questions about the actual λ-terms. All 25 axiom reports
pass. Only `allMixed` uses Classical.choice, for the two case splits
at A. The rest use only propext and Quot.sound.

* `noLambda`, `reveal`, `force`, `reduce`, `cancelAll` and
  `realInjective` test arbitrary timing, unequal displacements,
  and cancellation for the closed G. The arity and trace calculations
  are checked on D, I, J, U and the tag half L.
* `axes`, `mixed`, `realMixed`, `readBack`, `combine`, `recover`
  check the unit laws, closure, and ordered recovery.
* `rows`, `oneLayer`, `twoLayers`, `allMixed`, `oneFixed` check the
  necessary alignments and exact fixedness tests. The converse of
  (9) and the periodic interpretation are ordinary consequences.
* `zFixed`, `zNotA`, `zInj`, `atom`, `many` give the fixed atoms,
  disjointness and a theorem `Infinite op` for the particular closed
  operator of §4. The entry for the closed label injection follows
  by abstracting the one input in the displayed term.
* `Covers.project`, `Covers.separate`, `Covers.twoCovers` address
  the challenged support argument in (2). The alphabet at the
  root is Bool. In `Cover`, `reg` excludes both private names,
  `mark` lifts a whole filling without binder dependencies, and
  `ap` and `abs` follow the syntax. Zero prevents a mark from
  supplying the binder of an outer redex. Forbid a left mark
  over a structural right portion by comparing supports. At
  each right mark, `restrict` removes ambient binders from the
  left template, `origin` recovers both letters, and `restoreTop`
  restores the left fillings by a forward path. No test on the
  concrete G is used here. The hypotheses are zeros, single
  or double support of all respective reducts and the β-equation.

**Limits.** The bounded-width obstruction in §§1–3, the infinite
order control in §8, and the general counting application in §9
are ordinary proofs. Freeze any attempt to remove the width bound
using just a return and injectivity. The next question is how
finite count could force, or forbid, a separation law on the
closed solutions of an arbitrary operator. This checkpoint does
not assert that every collision realizes a product of this kind.

SHA-256

```text
e5040a9f937c116926b196d871707b6fde5640f50762219c523ffa0f95d8528c  mixed_check.py
2cd12d3ac4306dd814b5ad16dc06da86dea47780ecb3b0ef91517b55d0c02c6e  mixed_lean.py
c1b52df8a37f36876eb0f5380d85f0f421a96aeaa2a5bbbfe0dba51c94b2092b  mixed.json
```
