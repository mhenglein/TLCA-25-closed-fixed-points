# Review of the finite-depth test for applied zeros

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7829328270) · [Proof](../notes/zero-heads.md) · [Initial approach](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7829916624) · [Correction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7829944325) · [Three readings](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7829972180) · [Sharper estimate](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7830246517) · [Lower bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7830110992) · branch `codex/tlca25-captured-arguments-20261217` in the revision containing this file, after [b74122c3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b74122c338a627953c98f05fa825c2e43473cab6/notes/retained-arguments.md). Base b93cc680.

## Main checks and objections

* **A long wait can spoil an increasing-chain argument.** Earlier I compared a chain starting from the visible tree filled by Ω with the target shape. A consecutive repetition at a smaller shape would give a delay d to reach it openly. For an actual infinite history this is usable. For a finite input the available depth might be less than d. The proof now uses two projections to the exact prescribed shape first. It never compares d with that depth.
* **No alignment through a join.** The two given-value calculations use two separate reductions anew and need agree only on the layout. The transition uses the *same* R,L,H,O, giving an equality of classes from F R=R L. The next argument follows only the F arm of a new join and replaces its surviving marks. The five-step projection problem with aligning a particular binder or supplier across arms does not arise.
* **Closure is tested at the actual position.** A mark cannot swallow a nonempty coefficient prefix only after compression. For T=c₁ I this is false before compression. For λs.c₁ s it holds because s remains in the first operand. A marked open piece Ω s can absorb this whole application, even though it has no weak head at any substitution. Abstraction after the replay records such dependencies in full. A name hidden in a record need not be absent at the output.
* **Weak head versus open zero.** As a reader noted, x I has no abstraction reduct with x free, but substituting a suitable closed constant for x gives a binder. The bracket premise is blockedness. The first reading uses a term that accepts arbitrary stacks. Its role is to exclude a whole left spine as a path between brackets. The identity alone would give a weaker height estimate.
* **Survival is optional.** Another reader challenged the statement with H(X,s)=Ω((λa.Ω)(X s)). The bottom can disappear completely. That means no difference remains there to measure. This term already displays a permanent application, so root activity would be too strong a description. We now include the actual erasing test. Likewise, (λu.u)(Ω x) loses its outer application, but a surviving x still has a right edge above it. The proof tracks the number of edges above a difference, never the persistence of original wrapper nodes.
* **Rotating one row.** The [unchanged-coordinate convention](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7830381141) matters even for two independent rows. In the decomposition L=ρ u the unaffected second component of u must compute the second component of L. A temporarily unsplit leaf can represent an entire as yet unseen visible branch. Count those leaves separately by charging each to one unseen visible node. Empty arities and the empty final system are permitted.
* **What is a local head?** A reader challenged the depth argument with F y=y I … I and a hit at Ω. At arity zero there is no local head to split. The unknown y with extra operands gives a head arrow to its own row. The cycle gives the injection. Conversely F=λx.Ω starts at F Y and so does not split the binder on x. We have made these conventions, the cancellation induction and the scope of cycle dispatch explicit following review of [948e26ab](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/948e26ab15a802134c0261571bf9a6f724745a3d/notes/zero-heads.md).
* **Threshold versus delay.** The register example forces a lower bound of order mq for seeing a layout that suffices for the theorem. It has a constant power, so cannot furnish the injection. A separate [test for the open shift delay](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7830368775) is independent of this proof. No effective search time for that delay or for recognizing blocked pieces is used here.
* **What remains.** Arbitrary local dependencies inside a zero need not be visible at a finite layout. Even a successful map to a single zero-valued equation may retain the entire problem there. Finiteness of the count, and detection of a layout by itself, do not identify the coefficients by β.

## Tests

From the repository root with Python 3.12.5 and Lean 4.33.1.

```sh
set -eo pipefail
python3.12 -B experiments/captured-arguments/heads_check.py | diff -u results/captured-arguments/heads.json -
cd formal
LEAN_NUM_THREADS=2 lake build FrontierResearch.Relevant FrontierResearch.FiniteSections.Live FrontierResearch.OpenLabels.Fill
python3.12 -B ../experiments/captured-arguments/heads_lean.py | LEAN_NUM_THREADS=1 lake env lean --stdin
```

[Finite test](../experiments/captured-arguments/heads_check.py) · [output](../results/captured-arguments/heads.json). The de Bruijn check uses a private marker below Ω and computes the entire one-step graph on each side in the stated range. It tests every alternate reading by literal membership in the independently computed second graph. It checks shortest right-edge distances without consulting the Lean relation. The 52 starts give 1,608 actual states and 17,240 contractions, counting self-steps. Of these states 44 have no surviving marker. In the 52 endpoints normal outside self-steps, all 32 at or below budget preserve the layout. The remaining 20 change layout, as permitted. The shortest distances seen at powers 0 through 3 are exactly 0 through 3.

An initial larger enumeration exceeded the 40,000-state limit. The two branching families run through power 2 in the final test. The others run through power 3. A larger raw substitution test for the shift registers was interrupted during expansion. The checked range is 1≤k≤5, 1≤m≤6. For each k the recorded row lists k, the two ranks and the numbers of leftmost contractions outside literal Ω in the two unary power calculations. The third test verifies both recorded identities at free variables. It compares different hidden lists even though the visible coefficients agree. Neither the limit nor the interruption is evidence about larger instances.

[Lean stdin](../experiments/captured-arguments/heads_lean.py) · 38 axiom reports, at most propext, Classical.choice and Quot.sound.

* `Paint` has three readings and a minimum credit. `substitute`, `binder`, `follow` and `path` use the actual syntax, parallel step and reflexive transitive closure. `depth` pays only right edges by a stronger induction with a defeating stack. `allRows` covers arbitrary simultaneous substitution, application contexts and mixed prefix lengths. No saturation premise is assumed in that lemma.
* `Cut.blocks` and `Cut.reflect` compare blockedness. `Cut.names` forbids gaining free names at Ω cuts. `sameLayout` allows arbitrary syntax with all right edges counted. `exactRank` allows free applications when the whole application is unblocked, and charges only operands with blocked operators. In particular these last clauses cover the two kinds of applications in a normal layout with closed zeros.
* The layout theorems are about forward endpoints. Passage from equality to an endpoint by confluence, the extraction of G,B, the rotation, simultaneous erasure, injection, bound and conclusions on histories remain ordinary arguments. No formal project or publication files changed.

SHA-256 hashes follow.

```text
c6ae434acda2e15787dd8645bb1151d59dcd0cd7206e7d45447e167440ae4ced  heads_check.py
de770d9a7ad36912e6ec5f2230ca0867e69c93d1069158ba90417608d39556f8  heads_lean.py
36bbaa88619752b0d5a37ee2d4c95b707f780e64717482bf0305b36e2b43b65d  heads.json
```
