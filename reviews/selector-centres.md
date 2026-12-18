# Review of selector centres and row counts

18 December 2026 · [Note](../notes/selector-centres.md) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7828555219) · base `e6b7ede04a6254414037887324e965652763b293`

## Independent readings

* The readback of §§1–3 and §6 checked both directions of the pair construction, the orientation B,A for a singleton A below the original A, and the swap in the other singleton case. The recursive test in Lean also tests the same starting node at smaller depths. This is equivalent to requiring all nodes of depth < n. In the variant involving J, only the input a needs to be a tree node.
* A separate reader reconstructed the mask proof including the case where a hidden operator supplies a binder. The code must guard each application to local variables, and the two copies of the key may take different reducts. At a seed contraction the new self-application comes from the right half, while the left code copy supplies an argument. The reading uses β-equivalence of these keys. Reducing e only adds leading unused binders. The remaining inner redex D D cannot equal the protected seed with its three-binder halves. The readback of the simultaneous cut checked disjointness across distinct closed normal tags, the exponent and the case in which a group disappears entirely.
* The review of §§4–5 required **open** erasure in the argument at e and λ-definability of both probes in the transient test. I made both requirements explicit. The final two-end test proposed in review uses closed instances only. I checked that the tags there collide separately at each of the two normal codes, before using finite range on any broader family. A total classifier on the promised union can be composed with the resulting closed family without deciding membership in the union.
* An independent graph calculation used tree counts (a,b) by absence or presence of the root. Joining a rooted child with counts (c,d) gives (a(c+d),bc). On cycles use the trace of the product of the matrices with rows (a,b),(a,0). All eight connected lists agree with the direct subset enumeration, including all 8,660 insertion orders on eight vertices. A separate check of the minimal nonfaces confirmed that testing just the fixed supports would leave the converse unproved.

## Reproduction

With Python 3.12.4 at the repository root, no external packages or random choices,

```sh
python3.12 -B experiments/selector-centres/trace.py | diff -u results/selector-centres/trace.json -
shasum -a 256 experiments/selector-centres/trace.py results/selector-centres/trace.json
python3.12 -B experiments/selector-centres/trace.py --stdin | shasum -a 256
```

The [source](../experiments/selector-centres/trace.py), [result](../results/selector-centres/trace.json) and generated stdin have the following SHA-256 values in order.

```
d3c6c218c41fe4758bc0e2e0e3f65ffa5fd6a2b445c6a5fb9e66557de0037a72
2156623d749dd37eb64d452e291a3884e661dc0cf87b3727feac83911ba2a01e
e6d7292111a1a5e33df8ad1a31f2a0cfd2cffb0839d1d81606bf1dab36d56fbb
```

The binary control explicitly lists the abstract solutions through depth eight for all admissible targets and three starting states, 1,533 tests. In particular the lower step uses fresh answer names in different states. The downset control constructs the sets for targets 1 through 256. These bounded computations supply no λ-operator with an unknown count.

With Lean 4.33.1 and one thread in `formal/`, using the pinned imports,

```sh
python3.12 -B ../experiments/selector-centres/trace.py --stdin | lake env lean --stdin
```

The stdin includes the tracked [Forests](../formal/FrontierResearch/Forests.lean) source unchanged. Its imports and Flexible were available. The 16 new dependency reports passed, with at most `propext`, `Classical.choice` and `Quot.sound`. No proof holes or new axioms were added.

* `binaryTree`, `belowSpectrum` and `anyTwo` use the original syntax, β, Fixed and Exactly. Exactly requires pairwise inequivalence and coverage in both directions for **every closed input**. The tested states need no normality and no common representatives of the two solutions. The conclusion AllCounts concerns all positive integers.
* `simultaneous` uses the original Mask and Church–Rosser. To erase t after one specialization, use a renaming whose image excludes z and t, as d is closed. The result gives a convertible representative with variables in that image. Confluence supplies an actual reduct there.
* `pinned` and `conclude` verify the finite-range and swap argument. The collision-to-axes premise of `conclude` is proved by the ordinary code and seed argument in §3. These checks do not formalize that construction, the graph argument, or §6.

The scoped issue records clean reproduction at the committed revision. No full formal build or publication build was run. Neither test supplies the first unrestricted operator with two fixed classes.
