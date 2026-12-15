# Review of predecessor depths and returns

15 December 2026 · [Argument](../notes/orbit-returns.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7745079059) · Local base `62d872d101ef9d409ebfd4134eeb67b4ca464c19`. Exact local commit and clean reproduction to be reported on #149.

## Readings

* An independent analysis of extensions gave the same one-sided A113 construction and the test at an offset smaller than a witnessed target depth. Checking just meetings would not ensure backward closure. The embedding can be chosen off the periodic part. A predetermined embedding with extra predecessors need not admit a return, even when there is a return on all periodic inputs.
* Independent challenge to (2)–(6) confirmed the last-argument induction including the history of first fields. It suggested working on the equal-time quotient and using the waiting parameter for the least-period promise. A shorter return can occur at a mixed parameter even if it occurs at neither endpoint. Thus directly composing a classifier defined just at exact period with the interpolation need not be total. The first-event argument accounts for this.
* In a second check I replaced the cancellation of offsets using membership in the two alternatives of (2) by the direct free-variable test in §3. A finite graph with an edge into a cycle does **not** model this feature of g. A term a with no binder reduct cannot satisfy a(z Iᵈ) = a z for d positive. Every reduction keeps the outer application, and the two last arguments are different normal forms. For a with a binder reduct abstraction recovers a by β.
* The first delay proof used tuple dilation from [A106](../notes/visible-recursion.md). A separate reviewer supplied the direct seed with dummy binders, then checked the additional argument generating any chosen Z, including under an unopened binder. The generation bound counts the h compulsory steps in each lineage. It never charges a sibling branch for a delay. The reviewer also pointed out that using C007 and the directed comparison from K to K₀ avoids requiring witnesses to nongeneration in the algorithm.
* For the finite-list consequence added in §4 I checked the endpoints directly. At the earliest cutoff n−m the pending stages in the last field have residual budgets e ≥ 0. At the latest cutoff n−1 their budgets have all increased by m−1. Cancellation reads the fields in **reverse** order as the budget increases. Pending marks in a first field preclude transferring that field as a fixed constant. No restriction forbids a first field from containing marks in this argument.
* Additional review of the open-input countertest found that tracking just outermost occurrences suffices under nesting by substitution. An erasure of the whole hidden computation replays on a missed point. The closed graph construction of [A115](../notes/represented-actions.md) supplies a closed forward injection, with inverse by search. No closed inverse follows. The induced action on the source need only be computable.

## Tests

The Lean question was whether the two positive admission conditions permit a spurious predecessor after the counter comparison and cancellation for the original injection. A Lean 4.33.1 stdin probe in `formal/` with the specified ELAN_HOME, its bin prepended to PATH and LEAN_NUM_THREADS=1 used `lake env lean --stdin`, importing only Init. The successful declaration was OrbitTest.exactHit. Here run f x n iterates f from x.

    a : X → Nat → A
    f injective
    a (f x) (k+1) = a x k
    a x k = a y k → ∃i, run f x i = run f y i

    ((∃y, a x k = a (f y) 0) ∨ (∃d, a x (k+d+1) = a x k))
      ↔ ∃y, x = run f y (k+1)

Initial induction had an index rewrite and extra dependent hypotheses. After fixing the induction, `#print axioms` reported no axioms. This is only the stated implication. The comparison of distinct operators and the λ-calculus, classifier and computability arguments are ordinary proofs. No new Lean source, full formalization or kernel replay.

Run `python3.12 -B experiments/orbit-returns/trace.py` with Python 3.12.4 from the project root. No random seed or external input. The [script](../experiments/orbit-returns/trace.py) uses the two existing implementations of contraction with de Bruijn indices and with fresh names. It compares with the [fixture](../results/orbit-returns/trace.json). There are 2,127 contractions across 48 delayed seeds (1 ≤ h ≤ 12 and four targets), 27 counter, stream and interpolation checks and 48 offset tests with free names. The actual classifier is left as a free variable. The trace also checks 100 cases of the counter equation on a successor ray, with both hits and misses.

A separate finite-state control takes all 288 maps on 1 through 4 named states and all return exponents from 1 through the size. Testing a guard for periodic states gives 4,356 matches. Accepting everything gives 1,594 false returns through transient states. These are controls on the general stream reasoning. They give no such failure at g, and none of the finite tests count arbitrary closed solutions.

SHA-256 of the trace and fixture, respectively

    3fe6c5d8ffc52d7294c3f4c76f9af98fb9b184ff35351ab5f5783a22ec9bec99
    66ef93be19e0282f41b9f5538d068f75a4cc5fd50b2169739b05e16773110341

The two helper sources are unchanged from the stated base. Their hashes in order for regular-separation/probe.py and fixed-descent/control.py are

    d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b
    1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f

The original [count](../research/questions/Q001.md) is open. A universal closed action and a finite exact count on a closed range do not implement the induced action by application to the raw input.
