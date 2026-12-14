# A common fixed point for two different identities

14 December 2026 · [Issue 136](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/136) · base `bec5e6324015b2217d057599708d05353779ccd4`

## Plan before implementation

Test [C016](../research/claims/C016.md) at n = 1 for arbitrary closed classifiers realizing the exact kernel in [pure β](../research/problem.md). Seek a contradiction of the return laws or a construction satisfying both. Keep [Q001](../research/questions/Q001.md) separate.

1. In the [A098 response test](../research/approaches/A098.md#a-test-that-does-not-assume-the-list) a common left zero can make all answers constant. Try to enforce a specific answer at an identity of the operation by changing the operation **after** determining a fixed class. Derive the necessary free-variable equations from [A062](open-labels.md#7-consequences-and-controls). Check syntactic β under the fixed point operator. Equality on closed arguments alone is insufficient.
2. Test both orientations and both fixed data. Examine the two raw probes with and without distinct projections. Seek a parameter choice that forces a response away from every exceptional block, and impose any consequences of a single choice at different targets. Try to force a contradiction by varying the operation or target, including the case of an absorbing element.
3. Check constant and projection controls, the original unmodified test, data versus all closed fixed inputs and the case of a proper two-cycle. Prove stable statements in Lean using one worker. Check statements, axioms, replay and reproduction. Separate ordinary results, conditional Lean results and any bounded UNKNOWN. Record failures and the remaining step.

## Draft checkpoint · paused

**C016 at n = 1 remains open.** No classifier or general contradiction is claimed. These are conditional lemmas in pure closed β. They do not count the fixed classes for a new candidate or settle Q001.

* [Protection](../formal/FrontierResearch/DefaultAction/Protection.lean) constructs a probe p for either distinguished a from the exact kernel. Call x active if it is data and equating a with x generates the same applicative congruence as equating a with p. An active x differs from its reversal L x. One guard protects this inequality for every active x.
* [Machines](../formal/FrontierResearch/DefaultAction/Machines.lean) assumes a retraction R onto the data. With the exact kernel, one distinguished a occurs as the fixed point of the padded identity test at arbitrarily large lengths. Choose a before choosing M. The extra premise `UnitAt` requires a closed operation on the data, both unit laws at a, and the β equality `push R M a = blank R` under both binders.
* [Trace](../formal/FrontierResearch/DefaultAction/Trace.lean) proves `build` given the retraction, `UnitAt` and that recurrence. For each finite word, one padding length works for all assignments. Its response q respects congruences on the named inputs, always lands in the data and returns a on the all-a assignment. For data inputs, successive applications of M starting at q end at L q.

### Resume here

1. Check the missing bridge from the return laws to `UnitAt`. Use the two open interactions of A062 at a, assemble the outputs, then apply R. Substitute the open slot R(f x) before abstracting. Pointwise neutrality on closed inputs would leave a gap.
2. In a word without repeated indices, switch one named input from a to p. The proposed argument gives x = q on this assignment and M x p = L x. Reset gives x congruent to a when a = p. Conversely setting x = a forces p = a by the left unit and L a = a. Formalize activity and transfer through the guard to separate states before and after each switch. Test the constant and projection controls and the original A098 test separately.
3. Even successful separation would still need a contradiction or a classifier obeying both laws. No bounded search result is claimed.

### Checks at pause

One worker built Protection and Machines with Lake. The first Trace build failed on two indentation errors. After correcting them, direct `lean -j1 FrontierResearch/DefaultAction/Trace.lean` in `formal` with `LEAN_PATH=.lake/build/lib/lean` passed. The full Lake target, statement and axiom audit, clean kernel replay, reproduction and controls remain pending. Resume with `LEAN_NUM_THREADS=1 lake build +FrontierResearch.DefaultAction.Trace` in `formal`. No shared import was changed.
