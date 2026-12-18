# Checking the lower bound on immediate children

18 December 2026 · [Note](../notes/forced-children.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7850521598) · [Checkpoint](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7850727070)

Base 159c44be8df2d932e18f7f7562f2daababf9cdc7 on `codex/tlca-25-20261214`. The claims are ordinary proof sketches. The question was whether width growth can be forced without assuming a uniform bound on the states in [the earlier test](../notes/neutral-address.md#8-changing-state-at-every-return). [Release balance §6](../notes/release-balance.md#6-fixed-points-storing-more-children-at-each-return) already supplies the prepared children, and [Growing inputs](../notes/growing-inputs.md) supplies directed price and tag arguments on a different installation. The main new conclusions are (16) at a single input without a time bound on the controller and (17) simultaneously for every ancestor of one input.

## Challenges to the proofs

* One independent reviewer checked §§1–2 including retention of the last operand at an application, identification at a smallest join, and the strict loss at a new slot. It matters which fields receive whole blocks in a wave. Recurse only through the fields of the original prescription. Even a fresh print with ten literal fields must receive just one full development in each later wave. The revised text makes this explicit. The index convention there takes the minimum on normalized births and assumes their forward decoding. No price for reversing normalization was granted.
* Another reviewer checked §§3–4 including the independent arguments of the driver, the three-choice transfer and the possibility of marks inside the tail argument. Restore the marks before assuming that a tail is convertible to the ordinary one. Even an arbitrary tail allows the old wrapper to be read on the other arm, since the header keeps the required operator. At depth n the mark in the old wrapper contributes one group in addition to the rn distinct immediate children. It suffices for a payload to lack the particular free name, even if other names are in scope.
* A third reviewer checked the two lifts in §5, including the replay of an old tail with two free variables. The first draft used the coded exponent N as the total raw padding. Including the ten fields outside the code changes the positive link to exponent N+11 and the admission bound to N ≥ i+9. The unconditional back gives the history equations before special inputs are known to be fixed. Fixedness for them now follows by choosing a sufficiently late **single** address. The diagonal uses one spelling literally listed at some finite proof, and includes every possible closed parameter v. It yields disjoint histories with no periodic point, so cannot be a fixed-point construction.
* The example with the all-fixedness printer is a check against a stronger conclusion. Even exact slopes at all depths, and even lower bounds valid for every ancestor, do not force different classes without an assumption on the instructions. An earlier failed idea was to use the first proof with an arbitrary forward reduction to the printed spelling. Its price in the opposite direction can use up all of the margin at a fresh exit. The second proof uses the explicit side arguments to avoid that cost.

## Reproduction

Run from the repository root with Python 3.12.4. There are no random inputs.

```sh
python3.12 -B experiments/forced-children/replay.py
```

The [control](../experiments/forced-children/replay.py) uses the interned capture-checking syntax of [Crossing costs](../experiments/crossing-costs/trace.py). Both generators in this finite example print the same literal-return term. The tests checked 144 openings for rates 1, 2, 5, 11, four closed arguments including stuttering ones and depths 0 through 8. A first replay left one identity contraction pending in the guard. The corrected test checks the literal back child as well as all 52 Church tails on direct and successor terms. The independent tree count tried each insertion at every position through four steps from a seven-node tree. All 20,986 moves preserved the ordered nonempty groups of original labels. There were 6,006 final trees. These checks concern the stated finite traces only.

With pinned Lean 4.33.1, one thread, run

```sh
cd formal
export LEAN_NUM_THREADS=1
python3.12 -B ../experiments/forced-children/replay.py --stdin | lake env lean --stdin
```

Question for Lean was whether the **bare** suffix u u q suffices to advance the tail, pass the other parameter unchanged and recover the recursive call. `ReturnChecks.decodeTail` gives the exact forward decoding for arbitrary closed F. `ReturnChecks.openTail` checks the active argument order and update for arbitrary closed E, P, k, v with the operator λk v d.E k (d (P v k) v). It uses the compiler and [the traversal test](../experiments/nested-cuts/trace.py). The first experiment needed the closed lifting rules from FrontierResearch.Bohm. After that import it passed with no warnings and dependencies propext and Quot.sound only. Neither the width theorem nor an unrestricted count is certified by this test.

SHA-256 of the replay script is `1311903acadb76c3f8dfedd6bcfbbb0c3d2948578a15bef78c94c4d66082b8f6`.

**Resume.** Arbitrary changing-state comparisons exposing literal fields can be admitted along with the closed probe trials and still leave countably many classes. To use an unprinted second class one must address the arbitrary movement of an activated slot in a closed comparison. In particular a selected branch need not be the one continuing a given fixedness proof. The obstruction is for these lists, not general F. TLCA 25 is open.
