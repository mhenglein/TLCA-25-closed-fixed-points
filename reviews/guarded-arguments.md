# Review of branching recursion with arguments

15 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7719985019) · [Proof](../notes/guarded-arguments.md) · [Trace](../experiments/guarded-arguments/trace.py) · [Result](../results/guarded-arguments/trace.json)

## Proof checks

* One independent reader checked the free-variable reading of the marked calls. The head v in an arm is bound outside the arm. The still partial call v v cⱼ r can move, disappear or be copied. Its interior has no redex. Under fresh binders this gives a substitution instance of a reduct of the original arm body. A full round completes the old redex before the new selector. Extra reductions after the full round cost no additional steps on the competing path by diamond. Independent substitutions of the surplus powers give the required different exponents. In particular, this does not charge any reduction to just one of several simultaneous events.
* A second reader checked the strict decreases. After state consumption one has a literal abstraction. A pending state argument still supplies a smaller comparison at the pure call. Restart with a fresh state only on a suffix. If loss were possible on that suffix one could substitute the earlier state. The end alternative in [A139](../notes/fixed-traces.md#2-two-positions-inside-one-output) is excluded by the separate least closed reduct argument. Neither normal forms nor finite time to divergence are required.
* A third reader checked use of [A149](../notes/congruence-feedback.md) on the system with the state deleted. It applies to the packed tuple there, even with repeated edges and empty rows. The same reader identified the general corollary in §2. Equality at closed arguments alone would not prove it. No uniqueness statement is made for the state-free system with arbitrary lists.
* The proof uses the literal classifier output. A function with the same kernel on closed terms need not preserve an open payload comparison. Nor is there a transfer from arbitrary preprocessing of the tuple. This leaves the original problem open.

## Finite checks

Run `python3.12 -B experiments/guarded-arguments/trace.py` in the dedicated checkout. Python 3.12.4, deterministic, no packages. Source SHA-256 `5fb411633405a69e84b2440252b856048da5a75252f745ce3e236b7df725e189`. Result SHA-256 `dbc0154d3702f2c7d5f7ada3c9f06a8cbfe50a13315d8dc30256228a1665c7c4`.

[E004's dual substitution check](../experiments/regular-separation/probe.py) verifies 95 β contractions. A separate source inspection compared the stage with [Stages.lean](../formal/FrontierResearch/Stages.lean) and checked the eight head steps, four tagged equations at I and Ω and erasure at open inputs after two iterations. Updates are inlined. The all-I parameters check stage syntax only. They do not implement the one-block kernel.

An early trace tried to consume a selector one application too deep. The redex check rejected it. The next version passed 93 steps, but independent review found that taking two identical halves could mask a provenance error. Now the first half starts one development ahead of the second. They remain different after a round. At both selector choices the two copied calls must insert the developed second half at both v positions. The two extra contractions check the initial difference. These finite tests illustrate the proof. There is no new formal verification.
