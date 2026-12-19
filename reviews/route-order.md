# Checking the order and the stationary comparisons

19 December 2026 · [Note](../notes/route-order.md) · [Issue](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7858658940) · `codex/tlca-25-20261214` at base `b7c21c4873294563d0911a1544cb40ef56ea4124`

## Independent checks on the arguments

* The first reader checked the finite-family iff, simultaneous labelled completion and the use of displays for infinite routes. At a prefix exposed before forward projection the literal terminal cannot replace an exposed binder. Reflection identifies precisely the selected slots, so the projected terminal can be used inside each remaining group. The reader raised the size of the family as a limitation. There are uncountably many assignments of two different continuations to distinct back children but only countably many conversions. Section 5 now gives a computable obstruction even without those continuations. The same reader checked the strengthened conclusion, including the passage to a labelled join and the new children after the last old back.
* A second reader reviewed the frame construction, the cuts and both directions of the two-slot test. The checks included fresh local names at distinct levels, closure by joining with S, the untouched argument at B[z], the identical square composites and preservation of the back in Z. We now schedule root fronts before that back. The two positions in §4 suffice for an actual change. No minimum number of β steps is claimed.
* The dependency on [Meeting prefix](../notes/meeting-prefix.md) is its normal syntax, coverage, certificate rules and exclusion of the infinite repeated display. The [earlier projection](../notes/release-balance.md#1-the-terms-and-the-paths) and [labelled transport](../notes/key-feedback.md#4-routes-under-a-directed-bound) are used with the same hypotheses. Section 3 constructs the data independently of separation. Its reverse implication uses the actual enumeration of all these trials. Section 4 does not infer P =β S from having the data on other members of S. No earlier count changes.

## Replay

Run [replay.py](../experiments/route-order/replay.py) from the repository root, with no random inputs.

```sh
python3.12 -B experiments/route-order/replay.py
```

Python 3.12.4 and 3.13.13 agreed. SHA-256 of the script is `e97b382ab3236509467f94a3c76c78f3682e88341cf646b57db9a37bbf06e265`.

* For one to three distinct marks on all ordered trees of at most four tokens the program checked 11,753 unordered pairs of distinct marked inputs. The gap test accepted 1,150. Direct enumeration to **six** tokens found 1,100 matches and no false positives. Those 50 missing matches illustrate the cost of a cutoff. All 1,150 matched constructively with 4,982 total moves. A separate flat address update replays every alignment from the initial nodes. The program also aligned each of the 73 full groups of inputs with identical records at a given arity, and the first 1 through 12 pairs of §5.
* The λ control has the same D, numeral convention and tagged f,g blocks. It uses a **different normal Q**. In the notation of the note take K = λx y.x, Q = λj c k i.k K I R I, where R is λe x.Bₑ[x] with i inserted before each of the two generator heads. Then Q J I I I returns I and Q J C₁ K I returns the guarded R with i set to I, where C₁ is the S combinator. At index t use W(t) = t I D D Q. The back gives B[W(t)]. The front is t K K K I (t I A A I) W(t), A = λl v.B[l l v]. These are normal templates at the free parameters. At zero the front reduces to P and at one to S. At one the back reduces to B[P]. The link there gives a merger, checked at a literal common reduct in 94 contractions in total. Thus this control has an unfiltered source of P. It does not implement the negative schedule, the SKI gate test or its upper bound.
* The exact open, P and Z arms in §4 take 18, 29 and 9 contractions in the control. With k from 0 through 3 the replay checks the comparison arms with the same U, the literal return and early fields leading to the unchanged Z. It constructs 512 contractions including the first merge and replays paths again for the comparisons. Each contracted redex is checked by de Bruijn and independent fresh-name substitution. The first run checked whole ambient terms. The recorded version checks the redex with its local free indices and puts it back at the specified position. The counts agree.

With the pinned Lean 4.33.1 and one thread use

```sh
cd formal
python3.12 -B ../experiments/route-order/replay.py --stdin | lake env lean --stdin
```

The optional RotatingSeeds object was absent locally. The stdin check uses the [substitution argument](../formal/FrontierResearch/RotatingSeeds/Pending.lean#L57) directly over the loaded core. PASS on `advance`, `split`, `comparison`, `offsets`, printing only `propext` and `Quot.sound`. These check iteration, the two comparison reductions conditional on the three arms and opening, and translation of index vectors. The hypotheses use the repository's Red on λ-terms. The labelled routes, actual three arms, early cuts and negative test are ordinary proofs.

**Status.** This settles the finite order test and refutes its extension to arbitrary countable families. The main gap is whether one can force a single impossible infinite match, or exclude a first merger some other way, for the schedule with no seed.
