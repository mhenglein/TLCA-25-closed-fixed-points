# Review of the history and tree tests

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7848032025) · [Proof](../notes/forcing-histories.md) · branch `codex/tlca-25-20261214` from `b1320af5e7c220e3f54daf8d47fdc82dbda2b0a8`

**Status.** Ordinary proofs of the tree and oracle bounds. The single-operator constructions preserve the fixed count of F exactly. A finite fixed set of size greater than one for that F remains a hypothesis. TLCA 25 is open.

## Proof audit

* The proposed shrinking sequence fails. Every computably chosen sequence of maps with the same two fixed points admits separated histories. Choosing the map from a submitted spelling also fails by a different waiting argument. Searching for two anchors fixed by the output suffices even when they are allowed to vary. With a single injective action, taking longer and longer powers retains every point of every complete orbit. Adding an unchanging first projection with arbitrary computably varying second-field programs also cannot force a test on the first field. For each chosen first value the second-field equations have a history by the program recursion theorem.
* [A104 §5](../notes/two-images.md#5-why-visits-to-both-images-cannot-suffice) already gives the equivalence between avoidance by one complete orbit and a miss in the intersection of the power images. The argument here combines that test with [separated histories](../notes/binder-return.md#3-a-single-family-of-complete-histories), including different maps, all closed labels and unrelated observers. For the power test an alternative starts directly from a forward orbit missing the level. In an exceptional slot return its start as the constant value. Only the earlier positions determine the exponent.
* A pair of injections from [A104](../notes/two-images.md) suffices to test the tree at two anchors. [A105](../notes/joint-images.md) covers arbitrary c.e. blocks. The maps (3) used for the decision problems have a simpler first projection. They need unique decoding only for nonanchor outputs. A nonanchor input can go to an anchor. The condition preserved by each letter off the exceptional fibres is L x outside P.
* An independent review checked the two oracle lower bounds before the final text, including the terminal pair with second field Ω. The E links cannot join different B classes since each E class has only one possible neighbour among the B classes. The same J works in the halting family with those links already added. A separate reader checked the final argument including the nonuniform finite cutoff in §5. Both readers confirmed (4). This exact formula prevents any oracle calculation on complete orbits alone from increasing the fixed count.
* For the external computability facts see [the totality reduction](https://www.math.uni-hamburg.de/spag/ml/Lehre/RT-WS2122-VIII.pdf#page=16) and [Panagiotopoulos, Computability II, Theorem 31](https://www.mat.univie.ac.at/~panagiotopoulos/Computability%20II.pdf#page=20). The particular recursive tree and the reductions to the two level problems are given explicitly. No novelty claim.

## Reproduction

Use Python 3.12.4 at the repository root and the pinned Lean 4.33.1 with one thread.

```sh
python3.12 -B experiments/forcing-histories/control.py
cd formal
python3.12 -B ../experiments/forcing-histories/control.py --stdin | lake env lean --stdin
```

[Control](../experiments/forcing-histories/control.py) has SHA-256 `0719b6ac7bd60a386dc252803fd10cdfae1a5e9770f4fa7ea9c6304b638627ae`.

```
{"kernel_pairs": 2916, "projection_cases": 124, "simulated_widths": [1, 1, 1, 2, 2, 2, 4, 8, 4, 4, 2]}
'Prefix.terminal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Prefix.transport' does not depend on any axioms
'Prefix.fixed' does not depend on any axioms
```

**Finite controls PASS.** In 124 cases two substitution implementations check the Church projections and the insertion of a computed second field, with an inert payload in place of the classifier. For the abstract link test, finite graph components implement the two sorts of links on a sample of tags. All 2,916 ordered B pairs satisfy the proposed kernel, and the links from E outside the selected fibres give exactly the intended second letters. Synthetic bounded traces test the tree rule to depth ten. These are finite controls only. They do not implement the complete classifier or decide divergence.

**Focused Lean stdin PASS.** Can a word ending at a term with no predecessor under either letter secretly decode to greater depth? `Prefix.terminal` excludes this under stability and cancellation off the exceptional fibres, using `A x` there for L x in P. Does the passage to H preserve the intersection when different powers use unrelated preimages? `Prefix.transport` proves the equality using only L(W y) = y. `Prefix.fixed` proves the corresponding fixed-point identity. These abstract checks take the hypotheses on the quotient as given. The construction of the maps, varying histories and computability assertions are outside the probe.

**Remaining question.** Can a finite proof of H x = x enforce a change of letter unavailable on unrestricted histories? The second-field tests in the note deliberately leave every possible first-coordinate return intact.
