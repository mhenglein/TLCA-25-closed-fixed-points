# Review of packet updates

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7797934997) · [Proof](../notes/updated-calls.md) · base `8b5fd533b2d555df90cc0efbed9751af7661765d`

## Questions tested

* Can a later contraction make different marks meet? Yes. Merely checking their positions once would be inadequate. The independent review of the two-colour argument verified that a closed zero inside another mark can reach its root only if freezing the inner occurrence gives a reduction to the variable. Thus the earlier marked subterms are already comparable by deterministic weak head. The witness must have no unmarked free z and can have empty sets of marks. The proof for arbitrary zero-valued F uses **normal** tags and one class containing a collision. Nonerasure of the open F z and [C002](../research/claims/C002.md) are both used. At §5 the actual head shapes permit arbitrary closed tags.
* Is the use of a common continuation free? The open readings in §§1–3 can be advanced successively. For the price deduction only the locations **before** advancing supply charged paths. A separate review confirmed the copied operand and unprinted field rules, including the possibility that the old field has a normal operand. With external parameters the wrapper letter must still be fresh. For path recovery, independent review checked that the two marks remain inside the loose positions at a literal target by the root bit argument of [Observable answers](../notes/observable-answers.md#reading-a-path). No assumption of normal code is used there. In the consequence for tables require C closed except for its input.
* Could the proof charge the opposite arm for restoring a changed program? Section 4 reads at a common time, allowing different programs. Keep **both** budgets until the recursive comparison is finished. Restoring the original changes, including the copies of U under every layer, costs the maximum of the parallel prices on that same side. A separate check of §§4–6 confirmed that the rigid heads preserve the selected U, and that projection for a nested tree uses the same smaller sum at every call. The comparison with a fixed target uses [A129 §5](../notes/join-cost.md#5-a-fixed-target-iteration-and-a-limit-of-the-test) only for genuine operators. One A is chosen before B. The two existence proofs for A need not select the same class.
* Is β-injectivity of the update decisive? Two injective examples have opposite counts. The all-normalizable list case uses persistence and the old field, the contractive case uses [elimination](../notes/separate-inputs.md#1-finite-elimination) on closed inputs only. The grammar does not allow bodies that communicate with an arbitrary local binder. In the example returning a classifier on the answer, it is the **unguarded** list that gives infinitely many classes, even though every actual fixed point gives equal inputs to the update. No general converse to the diagonal equation has been proved.

## Replays

From the checkout root with Python 3.12.4 and the pinned Lean 4.33.1, no random inputs or new formal files.

```sh
set -o pipefail
python3.12 experiments/updated-calls/trace.py | diff - results/updated-calls/check.json
export ELAN_HOME="/Users/marcushenglein/Documents/ChatGPT/Research/TLCA/.tools/elan"
export PATH="$ELAN_HOME/bin:$PATH" LEAN_NUM_THREADS=1
python3.12 experiments/updated-calls/trace.py --stdin | (cd formal && lake env lean --stdin)
```

The [driver](../experiments/updated-calls/trace.py) checks the displayed head paths by both de Bruijn substitution and fresh names. It enumerates all parallel steps including nested choices and idling on two small families. At each contraction the independent check uses names again. The [output](../results/updated-calls/check.json) has 12 general and 24 updated drivers. The self-update test compares all 36 ordered input pairs at all 25 budgets from 0 through 4 per arm. All 300 hits and 600 misses agree with direct comparison of the inputs within those budgets. The changing code test checks four program/packet combinations at budgets 0 through 3 on each arm, with 112 hits, including 48 comparing syntactically different programs. Eight further explicit joins erase unequal packets and keep a copy of the program.

A first expected value put the copied operand's loose argument in the output of the **leading** front. The failing trace led to separate checks of the first and second blocks. An attempt through budget eight on the changing code was stopped to limit memory. Unenumerated cases are unknown by computation. A bounded miss never implies β-inequivalence.

**Lean stdin.** With [parallel rounds](../formal/FrontierResearch/Directed/Budget.lean), `Updated.projectBoth` gives a joint comparison from reductions to comparable endpoints under the explicit one-round transport and stable reading hypotheses. `Updated.late` proves both budget bounds for all n ≥ min(i,j), assuming the one-round update law `Stable` and the two cases `Exposure` for the calls. Its recurrence uses literal function iteration, with programs allowed to change. These are abstract implications. The concrete syntax checks of those hypotheses, the marking proof, the threshold argument and the counts are ordinary mathematics. Lean reports `propext` and `Quot.sound` for the first result, also `Classical.choice` for the second. No new axiom. Full build not run.

Driver SHA-256 is `864f9920572fe3eb887f7e28e176a48844013675c012547fbba7fd1737d05f17`. Output SHA-256 is `ee79db9e91c596eb32341333477bf51c67b7160eef1db82b8d654a058971f3e8`.

**Resume.** In a list with nonnormal prints, test whether the required two readings can exist at all sufficiently late packets while two different classes still return. A print can prevent reading the old operand. It does not by itself give uniqueness or even another solution.
