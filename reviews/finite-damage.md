# Review of the first failure after changing one copy

18 December 2026 · [Argument](../notes/finite-damage.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7849106040) · Base `658ad2b6fcafb7b8340b5fc0c76eb60284691cde`

## Independent proof checks

* **One operator, §§1–3.** A separate reviewer checked the guarded programs at free variables, the reference to the installed syntax in the numerical program, the odd-address exhaustion including divergence, and the first affected level in (4). Pass. The diagonal also works with the positive-period test adjoined. The fixed ancestor in this part strengthens [Earlier releases](../notes/earlier-releases.md), where the program varied.
* **First success, §§4–5.** Another reviewer checked (5), the positive schedule, tag separation before a success, the single literal site and the actual shortest display. Pass. The text now spells out the extra F in R required by the change to the stream, and limits the offered auxiliary proofs to the original inputs.
* For the two directions of (1), changing the register is allowed only at the chosen site. The generators stay literal. A full-depth witness can be completed after joining the exhibited field, carrying every old wrapper and adding only genuine prints with the unchanged program. Reading a shortest display has the extra requirement of reaching a particular application before exposing a binder. The depth computation alone would not give the lower bound on that separate problem. Section 4 therefore uses the earlier pending-argument checks for its exact list.

## Checks on finite terms

From the checkout use Python 3.12.4 with no random input.

```sh
python3.12 -B experiments/finite-damage/replay.py
```

[Source](../experiments/finite-damage/replay.py) SHA-256 `396e7d2fbd453abcf0a8a5427631ba407bb4aaf98d19d6a3063a451557d0b913`. The replay passed with 1,582 contractions. The imported reducers check every contraction by de Bruijn substitution and independently with fresh names. This is a test of the two registers at finite tables with the given successful addresses hardwired. It omits the numerical recursion theorem, general proof checking, arbitrary joins and the undecidable claims.

* The stationary controls use address 0 reading entry 1 and address 2 reading entry 0. Check the two reductions at the free successor and the continuation of the whole field. Expose the cells from the original ancestor and change the selected entry or either available neighboring control. With levels numbered from 0, the two consecutive paths reaching the missing entry cost 2,3 and 4,5 respectively. No control entry gave Ω in the inspected slots.
* At k=1 and u=5 verify the single source P. For the next three available successful slots, the costs of reaching the original or damaged value through the prescribed F layers are 8,4,5. The shortest cost is 4 in both cases.

## Lean question

Does scanning the successive continuations at threshold n require just the first n simultaneous slot tests? Given those tests, do the remaining inequalities give (4) and (5) for every finite d(q), including the equality boundary?

```sh
export LEAN_NUM_THREADS=1
cd formal
python3.12 -B ../experiments/finite-damage/replay.py --stdin | lake env lean --stdin
```

Lean 4.33.1, stdin SHA-256 `570ce227a485268c90f14e59bf198a01ddbd4d597f0a4c75d8cc31beb51a79c3`. Only Std is imported. Damage.scan uses propext, Classical.choice and Quot.sound. Damage.stationary and Damage.growing use propext and Quot.sound. No new axioms. The latter works already at u > 1. The argument at a field and the λ programs remain ordinary proofs. There is no formalization of the whole construction or claim about the unrestricted spectrum.
