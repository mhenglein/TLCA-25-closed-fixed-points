# Review of the final operand

19 December 2026 · [Proof](../notes/final-operand.md) · [Replay](../experiments/final-operand/replay.py) · [Issue](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7860536984)

Branch `codex/tlca-25-20261214` at base `60d100b2b97d5fe84e5bc439c969ccf9d7874b9a`. Main was `b93cc680`. Before committing I took the intervening disjoint census update `9fa21073` by fast-forward. The unrestricted count is open.

## Argument

Two independent readbacks covered the call and the transfer to the schedule, and the recovery from crossings, respectively.

* A proposed two-choice bound with any barrier below the root was **false**. The reviewer found that a barrier at the whole left body moves to the root in one contraction. Those two sites are now treated together throughout §§2–4. The traversal claim is about the operator **before** the last operand, with H_L,Q_L demanded. The other H,Q are supplied in ignored positions at the first call. The normal tag forces the last operand to be completely intact on the fixed promise.
* When blocked before consuming the operand we use open confluence with the last name free. Internal work under the compiler binders can precede the last application. The proof does not require postponing this work by assumption. A successful internal canonical opening, even with a damaged tag, installs a front spine which cannot normalize. The control with a barrier on the final right variable shows why the internal normal form condition matters for improving the bound from two to one.
* The recovered plain occurrence is traced across **crossings only** after the projection. It misses every new boundary. An applied occurrence cannot lose its argument in this trace. The independent check confirmed that tracking a mark at the root gives the same component on further internal reduction. A crossing consuming a marked abstraction loses the mark on both paths. Crossing work cannot start inside a plain closed copy. One must allow other copies of a fresh variable to be restored to the closed term when needed as operators.
* The substitution in §4 must be the same on both sides of a pair. Otherwise take the identical variable on both sides and substitute P versus Ω. Fresh z in §3 is also fresh for the supplied arguments. The unboxed subtree is entirely in the open component.
* The first two head contractions give the distinct binder readings required by the prefix proof. Both occur before the decoder has any choice. The rigid tag travels from the last D by completing the operator with its last variable free. The extra generator argument is passed to recursive calls. It changes block lengths to seven and five. At an old match the wrapper mark gives **zero** loss, while a normalization of competing pieces can cost one. The code application uses two parallel rounds costing at most one together. This gives L+8 and the lower bound N+k+9 in §5.
* The operator T T storing a last argument always has two initial binders available. Thus its one-argument stop cannot be P. The cost of the stored term alone does not imply any cost increase. This control leaves open whether a minimizing *usable* copy can survive all the actual approvals.

## Reproduction

From this checkout, with the pinned toolchain and existing imports available, run

```sh
python3.12 -B experiments/final-operand/replay.py
export LEAN_NUM_THREADS=1
cd formal
set -o pipefail
python3.12 -B ../experiments/final-operand/replay.py --stdin | lake env lean --stdin
```

**PASS** on Python 3.12.4 and Lean 4.33.1, arm64, no randomized inputs. The weak head machine has a 5000-step limit. The operator replay has a 2000-contraction limit per opening. Exceeding either raises an error.

```
{"code_nodes": 157, "early_stop": 1, "late_stop": 2, "sites": {"before first": 212, "last left": 1, "last right": 1, "outer": 2, "second": 203}, "steps": [288, 288]}
```

The small closed field is λa.a d (a x). The census tests one barrier at each of 419 syntax positions, including the two exceptional sites. It uses a closure machine. Independently, the indicated openings, stop examples and backtrace of the tag are replayed by contractions with de Bruijn substitution checked against fresh names. The small field can normalize internally at a blocked next call. The actual stage cannot, so this computation tests the calls and the two positions of the stops only.

Lean checks the general projection `postpone`, `Many.complete`, the restoration square `Restore.slide` and `Follow.persistent` with `propext` and `Quot.sound` in the axiom readback. The last implication assumes a trace already exists and that every internal reduct of the marked output retains a bare occurrence. It does not certify that the field supplies those hypotheses. The terminal, list, estimates, coverage and nonseparation question are ordinary mathematics.

SHA-256 of the local inputs

```
760f14c7d354922ead9a28d18105f2f779f955fcc6c279a54c21fff68cb5956c  notes/final-operand.md
f2d798ab166da35cfd00eca544969d80577e377688397d0f4ad75ba25c7ceb16  experiments/final-operand/replay.py
82213354dcab8cc7971c4b3d72b5da84f48ff529abf033099f55f9bf74702516  experiments/meeting-prefix/trace.py
dbe16c10318388e253e75800c611aad3e7d166b094f65cb67ef0d77ed36f1fc1  experiments/normal-inputs/trace.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  experiments/regular-separation/probe.py
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  experiments/fixed-descent/control.py
```
