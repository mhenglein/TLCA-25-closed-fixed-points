# Review of the last segment and the word obstruction

15 December 2026 · [Argument](../notes/delayed-openings.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7746278034) · Base `54c66c90d42f7495723a9b00dbe5cdf70d1ed288`. Local revision and fresh checkout checks on #149.

## Readings

* The two paths follow from a join with f free. Even an x in operator position cannot use f x as an abstraction. Only the initial head-x case could lift a whole root f back to x. Independent reading checked the terminal identity at n = 1 and at copied occurrences, including projections to subtrees which are then discarded. The regular language at §3 must use all original U letters. A lookup in U can expand to a word containing non-lookups in T. Shortening before expansion would make the recurrence unreliable.
* A reviewer queried whether prices must also be monotone on the **terminal** transition. A separate bound on b(w) at that transition suffices. These are exactly the words reaching the last f. Condition 2 takes that bound, rejecting a potentially infinite language rather than assuming a maximum. No claim that a bounded sequence of words is automatically periodic is used.
* The same reader suggested allowing branching if all internal paths have bounded increases of address length. A second review confirmed the closure with tests for all possible next words at every vertex. The cycle condition concerns paths **within** one component. Large increases on exits need no control because an infinite path changes components only finitely often. This is a sufficient test. A positive cycle may be impossible on the actual environments.
* The first abstract construction used three-letter blocks in the tape arithmetic and a separate terminal marker. Independent review suggested adding blanks more slowly and consuming one cell at a time. Using the right end itself as a push gets the terminal block down to two letters too. A further review checked odd lengths during cleanup and the unique-parent obstruction. A tape waiting at its first cell uses a persistent flag and is not allowed to move past the left end. The construction is an ordinary proof about a relaxation. There is no lifting theorem.
* An attempt to hide the delay in a changing part of a fixed expression alone runs into [§28 of the coupled construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/cc679a99962b4c97c72a9224f852c05c855596fd/notes/overnight-coupled-r2.md#28-following-one-input-in-each-field). When the version with that part replaced by an inert marker remains deep, a protected display transfers to the other fillings. Also, if an entire closed family is fixed at a finite count, its class cannot depend on a closed parameter by [finite avoidance](../notes/demanded-seeds.md#2-two-unused-arguments). This does not exclude variation of the actual supporting proof. A single redex under a binder taking arbitrarily long words does not supply a family of fixed solutions.

## Tests

For §2 the question put to Lean was whether a closed set of pullback tests valid initially suffices to get validity at **all** repetitions, and whether pulling back a universally valid test gives one again. Use a total transition next on states S and tests P. The local assumption is

    holds (next s) p ↔ match pull p with
                        | none => True
                        | some q => holds s q.

Here none is literal success. One may use an always-false test for literal failure. Guard a partial operation by its own domain tests when applying the argument. In a Lean 4.33.1 stdin probe importing Init, Itinerary.sound used closure under the some edges and initial validity to infer validity at every natural iteration by induction. Itinerary.needed specialized the universal assumption at n+1 and used the displayed local equivalence. Both reported only propext. The command in formal/ was `lake env lean --stdin` with the specified ELAN_HOME, its bin first on PATH and LEAN_NUM_THREADS=1. This tests just the logical induction. The machine transition, addresses, word theorem and stopping reduction are ordinary arguments. No library build or formal replay.

From the repository root run `python3.12 -B experiments/delayed-openings/trace.py`. Python 3.12.4, no packages or random input. See the [source](../experiments/delayed-openings/trace.py) and [fixture](../results/delayed-openings/trace.json).

* The script computes both expansions from literal reduction paths with de Bruijn indices and fresh-name cross-checks on the 108 contractions. It compares (3) with a direct closure interpreter on 13 terminating examples through depth 13 with copying and dropping, and the first 40 links on the changing register. All 131 links and all 13 terminal identities agree. Deleting lookup visits agrees with explicit alias chasing for these traces.
* On the register, the long trace begins with lengths 6,7,8,9,10,11 and the shortened one stays at 6. Using actual periods of lengths 1,2,3,6 after each of 2 through 14 layers, the implemented pullback test accepted all 52 short repeats and rejected the corresponding long ones. The test implementation receives blocks from actual executions of this fixture, so arity checks for arbitrary proposed words are not being tested here.
* A tape scans to a 1 and returns to the first cell, flipping bits along the way. The first 1 was at offsets 1 through 23. The all-zero tape gives a separate nonhalting control tested through 160 passes. For 2,351 distinct rules the script checks source uniqueness, prefix freedom and both length bounds. In 5,196 passes it compares against a direct tape interpreter at instruction boundaries with 592 moves in total and checks the terminal words. This does not decide the general abstract problem. No finite automaton search over arbitrary proof graphs is claimed.

SHA-256 of the script and fixture

    99a9cd27579c82723c00df55900b4e884a150367e97929b6a763aae0829f3d3a
    e4e079e0c4ccce037356231772751767026b4ce1e9f97861f41dd5102fa1c12d

The two unchanged helpers regular-separation/probe.py and fixed-descent/control.py have the [preceding hashes](erasing-observations.md). The original [count](../research/questions/Q001.md) remains open.
