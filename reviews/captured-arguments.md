# Audit of the captured argument test

17 December 2026 · [Claim and proof](../notes/captured-arguments.md) · [Coordination](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7811767210) · [Base clarification](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7811799300)

Research branch `codex/tlca25-captured-arguments-20261217` from main `b93cc680c04d4a13bb734b0ee6239fb62a97c00c`. Source-pinned receipts and status are reported on #149. This is a proof audit with bounded and conditional checks. There is no complete proof of Problem 25.

## Scope of the result

The [earlier theorem](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/8743c016b6c7dbbb9f01adf308d9d18506f9424b/notes/returning-supplies.md) counts copies of one given starting cone. The present result allows a different type of start. For every fixed base it forces a family of that size at one return with the same actual recipient, a common allocating event and pairwise different captured terms after opening. The lower bound holds separately for every integer base, with an additive offset depending on that base. It imposes no numerical bound at shallow level. The injection uses the gated fixed terms if the required family is absent. It does not install the separated operands in a fixed point.

## Attempts to break the reasoning

* **The starting graph.** Re-derived the two supply rules by following tokens on roots through pending applications. The top frame at a lookup is decisive. Moving a token from an entire application to its operator would incorrectly create extra edges. The first receiver of a result token at a variable can also be an insertion receiver. No exclusion of this overlap is needed.
* **Backward matching.** The [five-step control](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/8743c016b6c7dbbb9f01adf308d9d18506f9424b/notes/returning-supplies.md#6-why-not-align-an-incoming-supplier-directly) separates high incoming sources of an aligned pop. We preserve the pending frame and follow the marked **outgoing** incidence from retained binders. Only an exterior event, or an event determined from aligned ones by their actual paired pushes, uses or pending frames, is asserted to align. Even high rank guarantees only survival.
* **Erasure and substitution.** A deleted binder may disappear together with its entire use list. One cannot simply abstract its value in the common reduct. For a surviving binder its uses, with their allocated identity, all survive. Work backwards only through this exact list. New steps between corresponding uses can come from the other projection. The equations on opened operands are proved by running the ordinary source between its own uses. They do not assume that a common β-component retains its old free variables.
* **Static protection.** A high first setup binder still belongs to its closed half. Its head prefix and update syntax cannot be reduced independently of the first parameter, except inside unused tags. In choosing a protected update use i strictly greater than c, since the update itself came from setup i−1. A low setup may be changed by the comparison. Its exclusions use β-classes, not intact syntax. The first K of a high visit has an incompatible actual tag at any administrative K in the other source, including updates. This excludes all extra high ordinary visits inside the matched interval.
* **Weak head versus normal form.** At two opened names the terminal is the fresh variable z, not the term originally bound to Z. At one opened name in the first interval the terminal reduces to the identity by a separate forced pop and lookup. Both are normal forms. A divergent terminal in the second interval without any further condition would invalidate the Ω test. For example take Q fixed by λq.Ω q. Then every Ω power on Q is Q modulo β. This was raised on independent review. The direct-return proof explicitly requires consumption of the next frame or a display. The extra interval has a forced consumer even in a divergent segment. Only in this extra interval is the terminal I established with no condition.
* **Width and rank.** The constant stream in §6 keeps one fixed level, one rank bound on the initial relays and one recipient while giving unbounded diversity. The context selects a different stage each time. This invalidates any uniform bound from those quantities alone. A real contradiction would need to use the progression through levels. It is incorrect to conclude that no bound exists under that extra hypothesis.
* **Invisible histories.** The list and waiting-name examples in §6 apply earlier results to test a stronger collapse premise. The programs construct syntax of their own applications, never inspect an arbitrary argument's syntax. The first certificate would force unequal iterates of a missed point. This works for histories, whose entries need not be periodic. The counterexample uses exactly one fixed class. It does not disprove collapse on the fixed part.

Two independent readers were asked to falsify steps, including the scope of the survival assertion and the terminal condition. The audit records the objections and the argument used here. Neither the reviews nor the controls below certify the general λ-calculus proof.

## Focused checks

The question for Lean is whether suffix-free runs ending at the next open use or the specified terminal suffice, by actual β reduction and confluence, for separation, collapse at the restored binding and separation even with a divergent closed filling.

```sh
set -e -o pipefail
python3.12 experiments/captured-arguments/trace.py | diff -u results/captured-arguments/check.json -
cd formal
lake build FrontierResearch
python3.12 ../experiments/captured-arguments/lean_check.py | LEAN_NUM_THREADS=1 lake env lean --stdin
```

[Trace](../experiments/captured-arguments/trace.py), Python 3.12.5, deterministic. On I as operator, run the actual gated calculation through j+1 user pops at two different tags, I and Ω. This tests finite prefixes, without asserting a collision. Independently, at the constant stream, compare the retained visits with and without all b+1 alias redexes in the template. Check dynamic allocation, stack heights, pairing, relay counts, selected ranks in the gated trace, and common recipients where promised. On lists through size 81 explicitly substitute the inlined operands and compare the stopped head runs with the actual next operands. Inserted free names here are disjoint from every binder. This test interpreter is not a general capture-avoiding library. Run caps are 500,000 visits and 100,000 explicit head iterations. Hitting a cap fails the test.

[Output](../results/captured-arguments/check.json) matched. For bases 2, 3, 5 the largest j were 7, 5, 4 respectively. Across 174 intervals the tests selected 5,190 relay occurrences, with 162 intervals also checked by explicit substitution. The maximum numbers of uses of the initial w at the stream were 128, 243 and 625. Counts may reuse a trace. No negative search result is inferred.

[Lean input generator](../experiments/captured-arguments/lean_check.py) imports the existing core `FrontierResearch`. Lean 4.33.1, revision `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The inductive run uses the repository terms with binding, an explicit pending list and capture-avoiding substitution. `Capture.sound` depends on no axioms. `twoNames`, `oneName`, `separate`, `restore`, `closedSeparation` and `noBinder` use only propext and Quot.sound. PASS. The chain hypothesis already gives the stopped runs after environment expansion and suffix removal. The last term is required to reduce to the specified endpoint. Projection, the existence of the chains, the live terminal argument at an arbitrary P, and fixed-point counting are outside this Lean check.

The following SHA-256 sums cover the three files.

```text
8e0b3bdb8cba1cffc3297b2cb4740e1f2ede776cb104d1394492eb2de1571457  trace.py
b2ced6f95c4a22c6d529cd6406764eb2b5d767c89bb49f644ca8dc3c8fdfadf8  check.json
7ff9968d4b211297545abbc891f9c25e5c8039d72cb90cbecfb90f2818a451fc  lean_check.py
```

Separately replayed the earlier traces for continuing-query, returning-supplies, fresh-guards and free-substitutions at [2814db68](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/2814db686a2ed6cbe7afd20aafdc1a5a0cd69277). All matched their recorded JSON. The returning-supplies test includes 27 sizes of the five-step row, 500 random trials and 28 permanent descents. Replayed the two query and return stdin checks. The positive construction's replacement budgets are not assumed here. No library change, full formal build or publication work.

## Second audit, rank and actual closed arguments

The update in [§7](../notes/captured-arguments.md#7-how-much-width-is-possible-in-one-closed-calculation) tests an upper bound as a function of receiver rank. A separate falsification calculation suggested iterating a doubling numeral with a continuation. A two-pass version was required to exhibit a common **actual** return and a forced I endpoint. The two passes use the same old numeral but fresh step applications. The new numeral is stored at s in the first pass. Replacing the second pass's identity consumer by the selector in §7 gives the closed-input control.

* **Upper bound.** In a complete development contract each static redex once, children before parent. An operator which becomes a lambda through substitution does not count as an old literal lambda. Each positive rank loses exactly one and its paired interval survives. Using one fewer wave than in a bound that erases the recipient gives a final interval of length two. The argument fixes the entire finite term for this bound. No bounded size of arbitrary unrollings is inferred.
* **Rank and order.** The crucial fact in the lower bound is the frame at each g lookup. The continuation has two parameters waiting. Incoming aliases reach the p pop and never raise the next numeral f by chaining across calls. Within an invocation, the d x redex of the numeral is literally D applied to an operand. The d aliases of the numeral are distinct from c of the outer program. A maximum over the first pass alone would not suffice.
* **Closed control.** The pair argument at the new q has a first projection recovering the numeral, and the ignored operand at v has the inert Ω head. The latter is not alleged to be invisible under all descents. A direct insertion edge cannot exhibit the variation of the restored operands, since the operand reduces to the recipient binder. The differing inputs occur on direct result edges.
* **True levels.** In [§8](../notes/captured-arguments.md#8-a-different-cost-for-genuine-returns) the chosen pop's own frame is still present at the tall interval. Its ordinary partner is determined from a retained lookup. The chain of pops to that partner uses the maximum number of simultaneously pending frames above it. It can be appended to the specified outgoing path because the partner's entire cone is matched. This bounds the difference between receiver rank and path length, not the rank difference between the two given events.

From the root, after the core build in the first audit, run

```sh
set -e -o pipefail
python3.12 -B experiments/captured-arguments/tower.py | diff -u results/captured-arguments/tower.json -
cd formal
python3.12 ../experiments/captured-arguments/tower_lean.py | LEAN_NUM_THREADS=1 lake env lean --stdin
```

[Streaming check](../experiments/captured-arguments/tower.py) and [output](../results/captured-arguments/tower.json). Python 3.12.5, no random inputs. The run stops at the fifth common pop or fails at 8,000,000 visits. Every edge contributes to the incremental rank and the source kind of every edge is checked against the table separately for result and insertion. Both deliveries of each selected call must reach the identical frame. PASS with 1, 2, 4, 16 and 65,536 calls, maximum ranks 7, 12, 17, 22 and 27. The last round used 5,636,107 visits. The separate full-trace machine with explicit substitution rechecks the first four rounds, including opening the actual e and comparing the next operand. For the two-pass variant carrying pairs, it also checks the literal first fields and Ω operands of the first four rounds. It does not attempt to traverse the next tower or infer the general result from this prefix.

[Lean stdin](../experiments/captured-arguments/tower_lean.py) asks whether one parallel reduction can outrun the exponential size bound on the project's syntax, and checks the cost recurrence used in (5). PASS on `Tower.growth`, `cost`, `duration`, `next` with propext and Quot.sound. The proof of growth applies to arbitrary parallel reduction including capture-avoiding substitution under binders. The wave count assumes a bound by current size on the single steps of each round, and the duration theorem assumes the projection bound. The check of next is numeric. The edge table, trace projection and iteration of the numeral are ordinary proofs.

```text
e6d7dffbba737c2ef09c955b2580567e7d5c715837a4b198fa3d2e41c33199f3  tower.py
bc8a00049fd79bdf8cad846fa7c8687deaaf66d8457d923b408407f9670604a3  tower.json
edafe911280079504df6c0ce70f518e7294610e2e5cf835504b23ae5f6648378  tower_lean.py
```
