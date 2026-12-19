# Review of the closed test and reversible images

19 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7859324302) · [Argument](../notes/linear-images.md) · [Replay](../experiments/linear-images/replay.py) · Base ddb404e0d5acdd4867bdb8c570481ccc6699439f

**Status.** Ordinary proofs with specific Lean and finite checks. The test is exact for expressions on the stated leaves. The general problem remains **open**. The first family at d = 2 already shows that having infinitely many fixed classes does not imply any expression in the tested family is fixed.

## Proof audit

An independent reviewer checked the operator argument and the binary test, then the arity extension. Another checked the algebra and display arguments in both families. The proof uses finite syntax, confluence, substitution, the [three-argument obstruction](../notes/selector-blocks.md#1-four-waiting-programs), the [clean wait](../notes/binder-return.md#a-waiting-program-with-a-specified-failure-path), parallel development, [weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284) and the [nonerasing theorem](../formal/FrontierResearch/Relevant.lean#L271). The example at [74a2f837](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/74a2f837c938edfd1f9506a2e58f885ac4c78b4d/notes/mixed-arguments.md) suggested the question and first syntax. Its mixed-return implication is only used to identify an application of the criterion. No merging of the two branches is required to run the tests.

* In §§1–2, equality is at the closed expressions with one and the same T. Neither cleanliness of arbitrary zero operators nor an ω-rule would follow. Keeping the immediate operand for the test of equality of labels is essential. Opposite operators can occur strictly inside one another's operands. The erasure comparison therefore restores whole calls **after** replaying the projected exterior erasure on separate variables for the remaining operators. Only the shared calls are removed from both histories at once at the end.
* The use of width in §3 is justified by the actual retraction and inverse identities. The inverse is a closed program on the image, not just a set-theoretic inverse. No boundedness of the product code with arguments of arbitrary reducibility is assumed. At the identity exception the one-leaf construction suffices.
* One early reading of the nonbinary argument used invariance of the original tree under the permutation. Noncrossing alone is insufficient there. The two four-leaf hierarchies in §3 refute that shortcut. Use the union of the permuted clusters and the fact that each is an actual subtree in one spelling. The cycle power used for changing k to gcd(k,d) must be coprime to the child cycle length. The proof includes this choice. No test of inequivalence or termination is included in the graph.
* At arity two the sufficiency works both with the b,b entry equal to a and with it equal to b, or with any other value. Evaluating that one corner or an arbitrary closed table on fixed inputs does not by itself give the exchange identity.
* In §§4–5 the normal half B has an application B B that can reach a binder. It cannot serve as an opaque marked A. The same check applies to all incomplete applications of the constructor, including those with arguments that diverge. The weight in the rotating example is measured only up to the first branching with at least two occupied children. Counting all visible children before dropping empty ones would give the wrong invariant. At d composite, even a sequence of operations of smaller arity fails that test.

## Replays

From the checkout root, with the pinned Lean environment on PATH, run

```sh
python3.12 -B experiments/linear-images/replay.py
python3.13 -B experiments/linear-images/replay.py
cd formal
export LEAN_NUM_THREADS=1
python3.12 -B ../experiments/linear-images/replay.py --stdin | lake env lean --stdin
```

Python 3.12.4 and 3.13.13 gave the same output. These runs are deterministic and use no seed.

```text
11 templates, 110 checked beta steps
9 rotation templates, 129 checked beta steps, 62919 sets and prefix weights
9504 cycle relabellings
626 ordered shapes, 3911 automorphisms
80 actions and palettes, 19 have a witness of size <= 8
```

The first family is tested at parameters 0,1,2,3,4,5,6,8,9,15 and the binary rotation separately. The first two parameters check the unchanged weight and trivial order boundaries. Rotation arities are 2,3,4,5,6,7,8,10,12. The script checks the literal normal generators and the two head paths, including the extra head of full arity. Every contraction goes through [labelled substitution](../experiments/labelled-cut/trace.py), checked against plain de Bruijn and fresh-name substitution. During test development the two positions in the binary rotation weight array were interchanged. The literal path check caught this. For higher arities it also caught a hardcoded four-operand head test, now parameterized by the arity.

The arity test covers orders 1 through 24, shifts 1 through 36 and child cycles 2 through 12. The shape test uses all ordered full binary trees up to eight leaves. It enumerates unordered tree automorphisms by matching individual subtrees and then propagates labels around each vertex orbit. Leaf exponents increment, and at internal vertices the operation advances under the conjugation action and may be transposed. The synthetic actions use orders 1 through 16 and all subsets of the available half turns of lengths 1,2,4, with or without a commutative operation fixed by conjugation. A pair of full cycles interchanged by transposition is always available. These are finite actions, with no assertion they all arise from λ-terms. The predicted positive cases also construct an explicit tree and compare its two canonical forms. In that construction the right subtree must transform its operations as well as its leaf exponents.

Lean 4.33.1 checked the algebraic power law in (9) for arbitrary functions satisfying the two identities for V,L. It also checked shortening a sequence of squared actions by the binary recursion, its reading at equal leaves and the two response tests. Axiom reports for `cycle`, `folded`, `constant` are empty. Those for `tested` and `arms` use only `propext`. These checks do not formalize the generic test T, the classification of trees, or the ordinary reduction argument for the examples.

SHA-256 for the argument is `210658111596178893012226ff500c985cbff1d490b7e46752347795388ff7a6` and for the replay `2c4cd604423a45240d17d737058daff0d7f9514ac051f81e8295f13b04159cb4`.
