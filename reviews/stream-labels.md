# Review of varying operators in the stream test

15 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7720290612) · [Proof](../notes/stream-labels.md) · [Trace](../experiments/stream-labels/trace.py) · [Result](../results/stream-labels/trace.json)

## Scope and independent checks

* A reader checked the transition argument. On the promise of an arbitrary stream solving s = ⟨x,s⟩ one cannot assume a presentation with a single transition. The narrower promise permits positive search and the comparison at a fresh variable. No classifier is asserted on the whole stream promise. An attempted test using the origins of later digits gave no termination proof on arbitrary presentations.
* An independent review of the choice argument supplied the simultaneous pair, arity bound and example varying two maps. In §1 the classifier must be total on the **whole** domain specified there. In §2 the pulled-back label is total there by hypothesis (2) and true exhaustion of the solution set. The chosen pair may depend on F. The constancy is a restriction on the calculations, compatible with an outside classifier separating the pair.
* Another reviewer checked all positive periods, including stripping a nonempty prefix at a periodic point. The first draft assumed normal digits. The reviewer found the recursive digit defeating an unconditional erasure claim and checked the positions in the experiment. In particular a possible term inside an arbitrary digit is essential.
* Independent proof review showed that the pending operators would meet only if V(J,I) were fixed, eliminating the normality hypothesis at that step. The same reader checked the stronger decoder criterion. Both tests have to use the same input for the single comparison. Restoring A leaves any copies inside E_A in their original positions. The open equation then gives one decoder for all the prescribed inputs. A decoder supplies the converse on every closed operator by a fixed stream, even when the digit diverges.

The argument uses the comparison of [marked answers](../notes/marked-answers.md) and the projection of [forcing a power](../notes/forcing-power.md). The new conclusion in §4 concerns separating two roles of an operator, with only one off-diagonal periodicity witness. It makes no assertion that the dependent calculation V is constant at a hypothetical finite count. Ordinary proof only. No Lean or TeX changes.

## Finite controls

Run `python3.12 -B experiments/stream-labels/trace.py` in the dedicated checkout. Python 3.12.4, no random input or packages. SHA-256 of source `7d6368344d1221cfc178173d704d214da9afd513dc063a89358b03385054535b`. Result SHA-256 `870c5c626afd354160def7b19e0c380f3d5f9703f71a350e4f6e806c8acac084`.

The [E004](../experiments/regular-separation/probe.py) routine checks 77 individual contractions by index and fresh-name substitution. These include four open unfoldings, three full rounds with the extra head steps on each normal digit I,K and the recursive digit reducing to its own encoding. For the latter the test only checks self-application and its occurrence in V. The period and open survival arguments are in the proof.

At depths n = 0,1,2,3 and m = 2n choose each suffix of the state as a protected input and replace any subset of the remaining literal Ω's by Ω Ω. The script checks the predicted shape against direct edits at all 4,620 placements. It expands the resulting head words as tuples of actual terms to a common depth n+r+1 for r from 1 to 4. On the state side the shorter word gets r trailing Ω's at the Ω-fixed point. Each of 18,480 comparisons has a mismatch of zero heads, either outside V or inside the state. These are finite controls using cancellation. They assume the specified placements, without deciding the existence of histories producing them.
