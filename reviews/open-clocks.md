# Review of finite agreement and the delayed stream

18 December 2026 · [Proof](../notes/open-clocks.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7839222873) · [Selection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7839695481) · base `c9e5bf16f2a37c1ca6f0c8534ec5e19a3b6c9df8`.

## Claims checked

* The unrestricted fixed problem is still open. A single shift sees every finite activation, including ones that merge designated answers. We checked that the proof uses equality with the clock variable free. At a closed clock it gives no such upper bound. Conversely infinitely many different values at one closed clock suffice for the lower bound.
* An independent review found the need to minimize also over reducts of the operator. Otherwise reductions in its argument during the charged initial rounds can change the syntax of the next probe. This is incorporated into §3. Taking cofinal waves with X,z free saves the literal old input. Using that input after an unrestricted advance under a **closed** substitution instead could cost extra. The later argument with an unsupplied d in §7 has the same issue. The reviewer separately checked the simultaneous choices, the tag proof and the seven-argument version including the two directed estimates.
* Another independent review checked the finite tail, including t convertible to the counter and the case of a stream without any fixed print. An arbitrary fixed spelling alone need not be the recovered literal target, so §5 minimizes over its additional literal representatives. If the total cost were below the compulsory delay, even reaching the binder target would be impossible. Each use of the minimum fixes the proposed value before h is varied.
* A further independent review sharpened an initial recursion-theorem argument against a computable selector to the halting bound of §6. The common centre I removes all dependence on the output procedure. We checked that the simulation is bounded at each stage, the finite block is folded with an actual finite tail, the continuation case never needs an infinite β equation, and the bound works even for guesses containing nonfixed terms. An infinite enumeration with no certified finite cutoff evades this argument. So does a task supplied with two distinct witnesses, since the maximum of their codes already bounds the halting time in this family.
* The lower bound needs the counter to occur in the outputs of the block even though at the closed specialization this dependence need no longer be visible. Agreement §2 for code choices without invariance is on a particular spelling. An arbitrary algorithm may change its answer on transfer to the folded stream. In §4 the last-argument and strict-subterm arguments are used at the actual join. A mere equality of classes on the next calls would give no descent. The step from a function join to a body comparison in §3 allows the extra round.

## Reproduction

Python 3.12.4 and Lean 4.33.1, pinned toolchain on PATH. [Driver](../experiments/open-clocks/trace.py) · [Finite counts](../results/open-clocks/trace.json). From the repository root

```sh
set -e -o pipefail
python3.12 -B experiments/open-clocks/trace.py | diff -u results/open-clocks/trace.json -
cd formal
export LEAN_NUM_THREADS=1
python3.12 -B ../experiments/open-clocks/trace.py --stdin | lake env lean --stdin
```

The stdin test in `FrontierResearch.OpenClocks` asks whether the full directed budget survives contracting the projections on the right. `Waiting` records that all head stops until a binder have the same pending operand t. `Passes` records a prescribed head path with every pending operand incompatible with t. `freeRight` uses factorization and a join with its **same endpoint**. `clock` deduces the needed projection result at every address from `Waiting`, β equality of t to a Scott successor, and `Presents`, the actual head paths from each cell to a triple with the next tail. `repeats` supplies those paths for R itself. For a finite prefix prepend literal triples. No reduction of a chosen payload is required. The prints for `clock`, `recover`, `freeRight`, `front` and `back` report just propext and Quot.sound, and `repeats` reports no axioms. The application of the waiting hypothesis to probes, forest reading, cost descent, agreement, computability arguments and count conclusions remain ordinary proofs.

The finite driver checks 2,088 contractions by indices and fresh names, covering 21 local joins at raw indices, 42 projections to entries including Ω, 72 unfoldings with delays 0–8 and four clock positions, four plain links and 48 plain unfoldings with delays 0–11. It checks positions before consuming the clock or last half and literal recursive syntax afterwards. These are controls on the constructions. No negative or unbounded claim rests on a finite sample.

SHA-256

```
8b6a3b2584115dfbb20abd4a3697413338bd8d257ea2519c85fe32b20c71d874  experiments/open-clocks/trace.py
4306952a144fd2ff42e81c4aafc91b0f0644631288803e2425146e9f3e35b160  results/open-clocks/trace.json
e62d7d4b390747940e8e8c83ff791a240dc4af310f1f03cf097c853c98a7231d  experiments/printed-answers/trace.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  experiments/regular-separation/probe.py
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  experiments/fixed-descent/control.py
71a9830a12c36a0dc8beba55920aae4018e40a431ac22c7d2e1672c20cf93aa1  formal/FrontierResearch/WeakHead.lean
54767652de8932e37b28e34a1646ff5370267550b82cd3d0df89358eedad3bfc  formal/FrontierResearch/Directed/Budget.lean
```
