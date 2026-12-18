# Review of one external argument

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7828607546) · [Proof](../notes/external-arguments.md) · [Failed diagnostic](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7828718305) · [Quantifiers](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7829108583) · branch `codex/tlca25-captured-arguments-20261217` in the revision containing this file, after [64cae481](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/64cae481c3f110c44ea0517bbd5da85edfd6d555/notes/tower-arguments.md). Main base b93cc680.

## What changed

For a given c.e. family of external erasure tests with real losses, a single zero separates the tagged forward orbits through all the tests and avoids any given c.e. list of nonlosing answers. Reversing the quantifiers fails even with a single written path through one operator to a single external name. In the proof of this counterexample, the exact criterion for retention is checked on the actual λ-terms. Neither direction constructs an arbitrary F-fixed point with a separated label.

## Attempts to break it

* **Only compare matching pushes.** The two ends of the chain move oppositely. The listed programs can be arbitrary divergent zeros, or programs with initial binders. The whole common reduct contains the same chain despite the difference at the original site. No use of the withdrawn backwards alignment or of a bound on dynamic copies.
* **Infer need from a restart law.** The algebra has a constant model. An independent reader requested a check at every finite approximant and after actual specialization of the numeral. The program under test has normal halves. At V V c and V V e the first full development commits precisely one call. The four remaining head steps expose the row *before* the index. The two further contractions handle the actual index and final argument. The term at index i+1 uses the Scott successor literally, including in an unevaluated branch. The induction is on approximation depth and quantifies over the index. Any additional redexes in Pᵢ or its inputs are covered by ordinary β. The equations do not by themselves imply this induction.
* **Treat every program preserving a variable as strict on substitutions.** For P = λu.u (λv.I), the term P a needs a but P (λk.k a) loses it. The term in that argument position in the proof is always inert before application of P. This is exactly where the induction uses the second property, including at depth zero.
* **Identify residuals by syntax.** A reviewer used t = W u. An additional identical occurrence in a label or ambient code cannot be recognized as a designated mark. Only the initial sites and their actual descendants count. At a comparison the operators of the outermost sites advance independently. If a t mark now lies inside a u label, a t spine going out of that label would have to exit across a right edge. A guarding spine ending above that u mark is therefore impossible. Closedness excludes the external name inside a label. No inference of β-equality from a finite view, nor a converse to a forward projection, is required.
* **One operand is insufficient for the guard.** Even z a (λw.w a) needs an eraser working beyond the first operand. The code uses a term with no finite maximum arity for erasure. The occurrence at free a is restored through Ω by inert projection, independently of the masking path at an arbitrary supplied eraser. These are two different arguments.
* **Choose a universal waiting term or a complete computable list of erasures.** A true c.e. family of nonlosses is an input to the construction. One cannot wait for arbitrary true nonlosses. The list installed in the counterexample can be chosen after any purported universal choice of W. Likewise, on the diagnostic in §5, both the preserver and the eraser occur in one computable fixed family. With the preservation assumption, testing the latter behavior on that family computes halting. At a finite fixed count no effective choice of representatives is asserted.
* **Count a wrong equation.** In §5 the operator is exactly two-sided composition, so the stronger injection and the constant case already have independent arguments. A single infinite family in the non-erasing case suffices. In the other case the constant classes are counted by G. The external test alone does not classify the fixed set of an arbitrary G.

## Reproduction

Use Python 3.12.5 and Lean 4.33.1 from the repository root.

```sh
set -eo pipefail
python3.12 -B experiments/captured-arguments/external_check.py | diff -u results/captured-arguments/external.json -
cd formal
LEAN_NUM_THREADS=2 lake build FrontierResearch.FiniteSections.Live FrontierResearch.Order FrontierResearch.OpenLabels.Fill FrontierResearch.JoinCost.Expose
python3.12 -B ../experiments/captured-arguments/external_lean.py | LEAN_NUM_THREADS=1 lake env lean --stdin
```

[Bounded test](../experiments/captured-arguments/external_check.py) · [output](../results/captured-arguments/external.json). The script writes the normal two-recursion half with de Bruijn indices, performs the indicated forward head steps at the specified disjoint or nested addresses and compares the full terms. It checks four programs through index 12 with 52 joins and 9,464 total selected steps on their two arms. It also changes the first bad entry through indices 0 to 12 and actually loses the external a in 12+10i steps. The first test budget for the Scott selector allowed two steps per successor. The recursive case consumes three, so the script now allows three and checks the literal answer. No conclusion is drawn from a timeout. Finally the eraser is checked on spines of lengths 1–64 with occurrences under nested binders.

[Lean stdin](../experiments/captured-arguments/external_lean.py) · 27 dependency reports, at most propext, Classical.choice and Quot.sound.

* `extreme` proves the single-eraser step for a mask with one designated free head and closed filled reading, under arbitrary binders. `allLeft`, `allRight` and `absorb` do the expansion algebra at arbitrary indices.
* `strict` proves preservation of need of a single free variable under substitution of an inert term needing it. `wave`, `liftCost`, `liftLive` prove the implication from all finite readings for any two supplied row bodies satisfying the development test. `everyLayer`, `everyWord` and `allEqualAndNeeded` apply this to the two indexed recurrences with the indicated action on numerals.
* `Concrete.ready`, `computes` and `terminal` verify the actual half, the index and application calculations, and the Ω start. `Concrete.programmed` quantifies over normal closed Q, the promise of need at all entries and arbitrary i. It gives (3) and retention for that input. `Concrete.needIff` assumes only normality of the closed code and proves the equivalence of 1 and 2 of §2. No axiom about recursion or a λ-model is supplied.
* Coding arbitrary enumerations, the metatheoretic diagonal search in §3, cleaning both records, the orbit consequence and the diagnostic in §5 are ordinary arguments. No new formal module or publication change.

SHA-256 hashes follow.

```text
81992a5d95258f980685abf227516661e449108c6fe5bfc11b21e040dda9dd15  external_check.py
9198b05a1eb4a70d999b3c0f990aa910a5004a434a70f8d907042112a941c5a0  external_lean.py
229ebe57d1e942d2ed9293c5922075aa944feb792c95b6a3e1a9bf0ab1b275a7  external.json
```
