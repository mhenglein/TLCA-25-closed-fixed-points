# Checking the first-query calculation

17 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7802949220) · [Argument](../notes/matched-calls.md) · base `7f5c0642c97ae1c9cf9fca0d12577823266025ce`

## Proof review

* The proposed quick separation at the first marked event fails. A different event can have the same binder and leading operands. The last example of §5 checks this directly. A join would have to supply a whole family of matches.
* An early proposal used only one initial operator and duplicated that work. Its binder marks need not survive. A version with the operator free in the initial action would have assumed equality of its first and b-fold powers. The actual construction installs a fresh use via h at each setup and needs only the closed equality Gᵢ =β I. A changing numerical counter for computing arbitrary group sizes would also lose the fixedness proof.
* Independent review checked both directions of comparing the two projected prefixes. They end in the same segment because the two raw prefixes have exactly the same earlier displays. The prefixes can have different lengths. Comparing from the shorter projection is sufficient, since no matched event used for the test can be in the final setup on the longer side. No termination at a closed answer was used.
* In a matched setup the h pop also supplies the next g pop. Its result token cannot account for any of the reported projection uses. A copied first operand can be duplicated and forwarded, yet until the first external pop its interior is unchanged except for its own head computation. This gives the literal agreement. A projection use from update j has all the earlier D marks as well as the latest one.
* Two independent readings checked the exact cutoff. Pending calls of generation n can still occur in a record, so allowing c rounds starting with zero labels would not justify this cutoff. Each component path comes from projecting the fixed comparison, with a bound on **inherited** ranks. The finite expansion replaces the marked pair before supplying any variables, so it does not simplify a free h prematurely. The endpoints used for this purpose are normal.
* This result constrains every first query separately. A large amount of repeated low-rank work could be built into F. Neither uniqueness of a matched position nor a uniform bound on query depths is established.

## Reproduce

From the root run

```sh
python3.12 experiments/matched-calls/trace.py | diff - results/matched-calls/check.json
```

**PASS.** The [closure machine](../experiments/matched-calls/trace.py) evaluates the marked calls against F from §5 with I and Ω tags, tuple lengths 1, 2 and 4, bases 2, 3 and 5, depths 1 through 4 and two exterior stack sizes. It checks the actual event ranks and arities, the setup and use incidences, and the comparison of ordinary events with the unmarked open prefix. All 144 cases and 4,368 first pops at H agreed with the predicted groups. The second control has 2, 16 and 512 rank-zero projections. [Record](../results/matched-calls/check.json). The experiment checks trace identities on known terms. It does not assume or produce a collision.

With the pinned Lean environment active, from `formal/` run

```sh
python3.12 ../experiments/matched-calls/trace.py --stdin | lake env lean --stdin
```

**PASS.** Uses.countGroups proves the multiplicity at each index for the abstract lists of §2. Uses.rankBounds checks the inequalities along the transported chain. A first arithmetic rewrite had to use the simplified truncated difference. Both use propext, Classical.choice and Quot.sound. The β comparison, supplies and transfer are ordinary proofs. No full formal build.

## Resume

Read [§1](../notes/matched-calls.md#1-the-test) and [§4](../notes/matched-calls.md#4-transfer-to-the-actual-open-iterate) together. Can the same F embed the required long sequences of normalizable binders in every first-query prefix at unbounded n, including the exponential groups at bounded rank? A construction meeting just these tests would still need a collision, and a finite example would also need separation and exhaustion. The unrestricted problem is open.
