# Review of the normal decoder test

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7792448202) · [Proof](../notes/normal-programs.md) · base `6cdd57da675e6139275df60b865b0f0f8b4e43b5`

**Outcome.** One closed injective list F identifies every call of the two specified families at every correct normal decoder. A nonnormal recursive half gives disjoint injections. This is a counterexample to a proposed general test for inequivalent fixed points. The unrestricted spectrum remains open.

## Adversarial checks

* The [earlier decoder proof](../notes/fixed-changes.md#1-a-list-printing-tagged-calls) used literal forward decoding. With only open conversion a join can have disturbed new prints. An unranked appeal to confluence would leave a recursive obligation. Two independent attempts gave the address bound and the equivalent strategy of certifying comparison to a given number of forest waves. We use the former. The crucial bound is simultaneous for every row of a system and every local level inside a tower.
* Independent review of the generalization checked that an instance stays in the same certified system even when the next tuple has repeated arguments or makes new applications. The next **row** still accepts independent fillings. Forward printing and verification only require computing syntax. No validity check inspects future enumerator outputs.
* An adversarial check of the escape found that the halves must advance too. The proof allows arbitrary reducts under the two halves in a tracked path, and completes both at the cofinal stops on the other side. It needs no uniqueness of the old slot at intermediate steps. Final independent readings checked this argument including arity zero, closed edits under binders and the folding of changed towers, and checked the finite tests of §§1–2 and §4. No material error was found.
* The initial head tests alone and their finite-horizon extensions fail by the guarded spelling in §4. Thus one cannot use this release to count all possible classes of any proposed example with a finite upper bound.

## Replay

Python 3.12.4 with no random choices. From the repository root run

    python3.12 experiments/normal-programs/trace.py | diff - results/normal-programs/check.json

The [control](../experiments/normal-programs/trace.py) uses a small operator F z → I (λa.a z), with the **reduced** operator coded for both decoder tests. At arities zero through seven, 40 mixed rows and 40 pairs of recursive halves check the literal restart after Δ, including the reduced halves and changed labels. There are 25 bare comparisons and five hidden calls with the unreduced F. Inputs include an external variable, Ω, a reducible argument and nested halves. A first test reduced too far in the decoder of the hidden call. Restricting development to the inserted guards recovers the literal unreduced F. All 3,276 contractions were checked with both de Bruijn indices and fresh names. The control checks local equations only. It does not simulate the self-referential printer or test inequivalence by a reduction bound.

**Lean stdin question.** Does full development commute with substitution when variable operators stay non-abstractions, including below binders? Run from `formal/` with the pinned toolchain and one worker

    python3.12 ../experiments/normal-programs/trace.py --stdin | lake env lean --stdin

Lean 4.33.1 accepted `FrontierResearch.Test.developSub`, with axioms `propext` and `Quot.sound`. Its recursive safety hypothesis forbids creating a root redex at an operator variable through the substitution, using lifted substitutions under binders. The condition in §1 implies this for every filling. The theorem uses [dev](../formal/FrontierResearch/FastestPoint/Development.lean#L11) and proves literal equality with the substitution of the developed arguments into the developed term. The remainder, including the induction on ranks and the escape argument, is ordinary mathematics. No formal library changes or full build.

SHA-256

    53c9d05a363611de7a0fc1f59f320f3fdaa04d60f3167028a2c93eed4e4070ea  experiments/normal-programs/trace.py
    1c663293fde8b8a6af46c2ead9259089c51a549f5642984c5d533c7901cd945c  formal/FrontierResearch/FastestPoint/Development.lean
    4bca91753fb0aa03879440894cd4eb3d32e1e490255854e05d4ffded0e07cb08  results/normal-programs/check.json
