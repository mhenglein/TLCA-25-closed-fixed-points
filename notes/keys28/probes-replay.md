# Replay the two closed probes

28 December 2026 · [Argument](probes.md) · [Lean input](ClosedKeys.md) · [Review](../../reviews/keys28/probes.md)

Use the checkout containing these files. Base 2d6fe3160a8816a06a16f183d0a870122a509a89, parent f0402154e32e6290b03abc5a483b5d773884ba6e, formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. The test machine used Lean 4.33.1 at 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 and Python 3.12.5. The proof and all inputs are deterministic. No seed, elapsed-time assumption or external service is involved.

From the repository root run

```sh
export LEAN_NUM_THREADS=1
python3.12 -IB experiments/keys28/probeschecks.py --build
python3.12 -B -m unittest discover -s tests -v
python3.12 -B scripts/check.py
```

For just the final input after the dependency build run

```sh
python3.12 -IB experiments/keys28/probeschecks.py --extract ClosedKeys |
  (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
```

Use [the manifest](../../results/keys28/probes/checksums.tsv) for other input names and both hashes. [The runner](../../experiments/keys28/probeschecks.py) reads the fenced inputs and regenerates earlier states from [the exact line edits](../../results/keys28/probes/trials.json). Each regenerated input and each transcript must agree bytewise. A transcript with significant trailing whitespace is stored as a JSON string and decoded before comparing the bytes. The canonical transcripts are strictly the output of the command on stdin. The controls were rerun in the same environment as the final source. For kernel checks the runner also writes each file to an isolated temporary directory, compiles it, compares stdout again and calls leanchecker on the resulting module.

The first complete replay matched 58 inputs. Of these, 10 passed stdin, file compilation and the kernel check, 26 more passed stdin, and 22 reproduced the required diagnostic with exit status one. The diagnostics are earlier attempts, never proof premises. No test treats a failed elaboration as a mathematical refutation. Some successful controls need no output, so their recorded transcript is empty. The normal repository reproduction command `python3.12 -B scripts/reproduce.py` is a separate check on the registered experiments. Use the clean committed checkout as recorded on [the issue](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).

## Reading order

1. [ClosedKeys](ClosedKeys.md) is the only full theorem input. Its SHA-256 is `e79bbd9dbb91b11374dc8f6f11ea8e156e83b2611d8d7aee7e51a6aacc6d292b`. [The 33 axiom readbacks](../../results/keys28/probes/ClosedKeys.txt) include the top-level `Conclusion.closedProbes` with propext, Classical.choice and Quot.sound. The 1-based line numbers below count source only.
2. Lines 1–529 prove whole-key replay and compare two literal lists. Lines 530–905 transfer the size bound and descend through every reduct. Lines 906–1086 reflect equality and embed transitions. Lines 1087–1190 count under explicit link hypotheses.
3. Lines 1191–1480 realize the link with a free parameter and then specialize both keys. Lines 1481–1545 prove the statement for every period. Lines 1546–1792 build and verify the actual self-indexed program. Lines 1793–1881 state and derive the unconditional result.
4. `TowerFirst` uses an extra assumption on all reducts. `ThroughEnd2` keeps a separate size bound on the old argument. `InstalledFirst` still takes the program table as a hypothesis. `LoomNum` is the [preliminary version](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8164285717) with numerical obligations. It and earlier versions used literal syntax coverage. The final compiler supplies β coverage and the final argument accepts precisely that weaker premise. Intermediate claims are superseded where the assumptions differ.
5. The independent controls are [PShape4](PShape4.md), [ShapeGap2](ShapeGap2.md), [SameBad](SameBad.md), [Scott3](Scott3.md) and [Printer4](Printer4.md). The earlier variants retain the same family names in the manifest.

The exploration marker stays in place. The runner changes no library declaration. The kernel checks prove exactly the displayed statements and the repository checks cover structure and regression tests.
