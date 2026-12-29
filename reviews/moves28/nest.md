# Independent checks on selecting twice

29 December 2026 · [Proof](../../notes/moves28/nest.md) · [Lean fragment](../../notes/moves28/Nest6.md) · [Replay](../../notes/moves28/nest-replay.md)

Input SHA-256 `ca522917771b9bb6f2eb0522a84cc5b01e8b9f28896179e956d0df53219c7a16`. PASS within the indicated scope. Two reviewers checked the argument and the integrator checked the definitions and specializations.

## Reading the operator

The [representation review](../../results/moves28/nest/Represent-archive.json) initially marked the interpolation question unknown. On reading Nest6 it revised that verdict to refuted for the exact template. The integrator checked that `fresh` really is λa.Ω a L(z,a,a), with L the same `FreshLink.ring` as W34, and that `operator h` substitutes exactly this template under the new binder. The general representation conjecture for this H fails for every h satisfying Chooses. The Curry example witnesses that this assumption has instances.

## Reading the endpoint

The [endpoint review](../../results/moves28/nest/Outer-archive.json) checked the arbitrary two-argument Ω layer, lifting of the packet and the operator, the forced path below the binder and the strictly smaller endpoint in `descend`. The two independent parameters of a W34 raw term may be arbitrary. In the archived review a special choice of printed parameter is displayed. The actual choice to check for U(k,z,t) is `Arc.give false z k (box I t)`. Since `excluded` quantifies over each of these arguments, the specialization follows without relating k to h or setting the print to a particular Z.

The `Chain` induction needs both Stream hypotheses at a top member. Only the closed selection law is used to introduce g f and h f. No statement about all solutions follows from the construction of g H_h. The stronger rejection of every stream representation uses `generic`, while fixedness of the selected anchor uses the full selector law on g. The argument proves infinitude of the F fixed set without claiming all fixed points lie in the image.
