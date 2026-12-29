# Replaying the word, loop and printer tests

28 December 2026 · [Plan](letters-plan.md) · [Words](letters.md) · [Loops](loop.md) · [Review](../../reviews/interior28/letters.md)

Base main `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent draft #196 `ce0931d7d34fbdabefdc4058fd58a726d6223605`. Deterministic work with Python 3.12.5 and Lean 4.33.1. From the repository root run

```sh
LEAN_NUM_THREADS=1 python3.12 -IB experiments/interior28/letterchecks.py --build
python3.12 -IB experiments/interior28/letterchecks.py --extract TagWords
```

[Runner](../../experiments/interior28/letterchecks.py) · [Manifest](../../results/interior28/letters/checksums.tsv) · [Transcripts](../../results/interior28/letters) · [Earlier inputs as edits](../../results/interior28/letters/trials.json)

The file checks every hash and exact output. The three fenced sources are [combined compiler](ListsPrescribe2.md), [absorbers](TripAll2.md) and [independent loop test](TripRootVerified.md). One whitespace-only line in TripAll2 is restored by the runner. TestAll's diagnostic with a space-only line is stored as a JSON string. The other inputs are recovered from the edit sequences with byte-for-byte checks. The extra command extracts one input for inspection. Each trial runs via strict single-threaded Lean stdin. Six also compile and run through leanchecker in a temporary directory, including TagWords, SpinIdentity and TestAll2. The quoted loops and absorber test inputs use the same definitions without necessarily printing an axiom report. No library files are added.

| Trials | Results and changes |
| --- | --- |
| TagCore, TagCore2, TagBlocks | A path induction hypothesis already had the fixed source. Correcting its use gives the cycle rotation, then the block equivalence. |
| TagTie, TagTie2, TagRun, TagWords | Expose application before rewriting under the pair. Then tie one classifier, compare all inputs, and prove coverage for arbitrary words. |
| SpinLoop, SpinNest, SpinNest2 | Weak head paths for R, then descent for tags. The first recursive proof needed a fully specified decreasing endpoint. |
| SpinRun, SpinWords, SpinIdentity | One step, then arbitrary words, the link criterion and the positive identity test. |
| TestAgree, TestAll, TestAll2 | The agreement equivalence alone, then the two constructions with a shared policy. An ambiguous declaration in the combined statement was qualified. |
| TripcounterexampleTheta, Triptower, Tripdirectpair, Tripparttest, Tripresidual | Absorption and the first tower pass. The last three have diagnostics, including missing namespace, a subterm proof and dependent eliminations. No claim follows from those failures. |
| TripFix, TripAll, TripAll2 | Repair with cofinality. Two misoriented or mismatched β steps in the extra tests were corrected. |
| TripRoot, TripRootVerified | Constant nonidentity and independent test of the quantifier over zero operators. |
| Lists, Lists2 | The actual selector, fallback and universal rows, then the ι pair constructor and β script checker. |
| ListsWalk, ListsWalk2, ListsDots | Disambiguate code and use the path induction hypothesis at its fixed source. Construct all admissible rows, including unbounded finite nonempty walks. |
| ListsThree, ListsPrescribe, ListsPrescribe2 | Two unconditional lists, one policy list. Correct the congruence signature for disjunction, then obtain the simultaneous comparison and searchable binary case. |

34 inputs in total, 24 successful including 6 kernel checks, 10 expected diagnostics. Some transcripts for rejected attempts contain Lean's error recovery axioms. No successful check permits those. The proofs use the actual β definitions. The general correspondence of machine-enumerable predicates to finite verifiers and the interpretation of the promise test as an algorithm are ordinary mathematical arguments. The repository checks establish neither a new count nor a coverage argument for the original open problem.
