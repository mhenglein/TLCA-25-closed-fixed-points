# Adversarial checks on simultaneous edits

18 December 2026 · [Argument](../notes/cross-readings.md) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7827440740) · branch `codex/tlca-25-20261214` from `c1e4fef6657134ed0efb58d2b33fa9c49e0e95fe`

## Proof review

* The classifier assumption motivated the test. The actual obstruction drops it. Only §1 identifies the full periodic action with that of the supplied F. The separate example H₀ in §5 has infinitely many fixed classes over a **single** first coordinate.
* One independent review checked the open score, branch induction, inactive groups and graph argument. A first proposed rule for overlapping sets incorrectly made every unselected singleton constant already at its outer right field. The two-step example in §4 refutes this. An inactive chain may change any of its left fields. Retaining its full depth makes the score induction work even at a child with **only** inactive groups. Inactive length zero requires ordinary perpendicularity. There is at least one group.
* Another independent review checked one-history splitting, all three families of recursive calls and the ancestry calculation. A151 requires attaching Wₛ to Zₛ. Independent renaming after duplication is justified by replay from the actual open term to a finished chain, since the renaming cannot create β-redexes. A label merely injective on classes would be insufficient. For example a duplicating label x ↦ ⟨x,x⟩ would give two incompatible individual variables at the same depth. A123 moves the old wrapped input once.
* The sharper clause (4) was checked separately. Track **bodies** under arbitrary substitutions of receivers. The finite sorts prevent the old field from becoming the whole body. The only full stage on the target path with the same index is the root in that layer. Forwarded normal generators and the two Ω diagonals identify the receiver. This is before closing local names for D. The proof uses no general cancellation with arbitrary receivers.
* A third review checked the two literal paths, the arities and de Bruijn indices, the cofinal extensions at old leaves and the obstruction by a negative coefficient. The extra tests replacing a terminal by a fresh variable or one of three other calls were incorporated into the script.
* Unfolding a formal letter is allowed only for the hypothesis of §§7–8. Its two paths to a join are cut independently. Arbitrary closed fixedness proofs need not have this form. A single selected self-loop, or an arbitrary operation on the first component, escapes the proposed global use. Q001 remains open.

## Executed checks

The [script](../experiments/cross-readings/trace.py) is deterministic, without a search cutoff or random seed. In the dedicated branch checkout use

```sh
python3.12 -B experiments/cross-readings/trace.py | cmp - results/cross-readings/check.json
export ELAN_HOME="/Users/marcushenglein/Documents/ChatGPT/Research/TLCA/.tools/elan"
export PATH="$ELAN_HOME/bin:$PATH" LEAN_NUM_THREADS=1
cd formal
python3.12 -B ../experiments/cross-readings/trace.py --stdin | lake env lean --stdin
```

**Python 3.12.4, PASS.** The 24- and 26-step paths in the [record](../results/cross-readings/check.json) converge to the same 23,158-node term. The empty string denotes the root. A binder edge and an operator edge are 0, an operand edge is 1. Every β-step is checked both by de Bruijn substitution and by fresh names. The five tested calls expose H₀ applied to the original call after nine steps. Both arms after the first contraction also work with a free terminal or U₂,U₃,U₄, at the root payload on one side and the child on the other. All 25 choices of ordered replacements match the independently assembled expression with the specified two payloads. The computation does not test inequivalence by a bounded search. That conclusion uses the ordinary cofinality and score proofs.

**Lean 4.33.1, PASS on stdin.** The question was whether arbitrary branching, including inactive-only subtrees, invalidates selection at a fixed answer. `CrossReadings.Read` is a tree of readings with arbitrary terminal values, inactive leaves valued P and the positive off-P coefficients of (3) at each node. `select` proves that for a root P or Q, whenever their scores are those of fixed points away from P, the list of active leaves has the same multiplicity at every symbol other than P as the singleton root. This suffices to recover the fixed-output conclusion. A decidable equality parameter serves only to count a finite list, and may be classical. The printed dependencies are `propext` and `Quot.sound`. The tree interpretation, λ arguments, other image depths, overlaps and degree bound are ordinary proofs.

SHA-256 values at the test

```text
7067a4c5c915c5ec47a2ab72e523d57e0f325b308d52a69e57a23537e7228061  experiments/cross-readings/trace.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  experiments/regular-separation/probe.py
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  experiments/fixed-descent/control.py
7bc282fa483716c5329537aacf6ff41f427772948cc87dd40cb39fc51ccd8249  results/cross-readings/check.json
```
