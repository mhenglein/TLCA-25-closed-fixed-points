# Review of the two input computations

15 December 2026 · [Proof](../notes/paired-inputs.md) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7726797393) · base `77f869e232659d4fc5b4485731370b33f4d334b2`

## Independent checks and boundaries

* One reader checked the comparison of the two mixed computations. Suspensions ask for one constructor before the environment is applied. A bottom answer must be excluded **before** using permanent frames of that segment. Literal evaluation at a bottom answer could add its own frames. This ordering and the finite stack argument for infinitely many leading lambdas were checked explicitly.
* A second reader checked the written §§1–4, the graph products, cost constants and the trace controls. The input name is now explicitly fresh. For multiplication a query starts and completes in the same output segment. It may leave an argument that is popped and stored for later use. The child then carries the original environment with the corresponding external bindings. The row powers need no uniform cutoff over all previously considered nodes.
* An independent search also gave a warning about assuming just (1). With K = λa b.a, E x = λp.p x I take U = I, F t = λx.t (E x) K and M(t,u) = λx.t (u (E x)) K. Both axes give F t and F I = I, yet Fᵏ z has z under one binder with k+1 arguments. Every positive iterate on Ω misses the head variable at I. As in [A126](../notes/first-uses.md#a-counterexample-to-using-just-the-axes), this center lacks the required finite approximation.
* A third reader found a missing alias cost in the first estimate of the delay. There are mₐ calls to I but Eₐ has an additional factor of order a+1. Each inner computation pays one new lookup per identity call. The version with a single binder in B fell under [C017](../research/claims/C017.md). Adding an unused binder and a second argument at every query leaves the delay recurrence unchanged. That reader rechecked the revised §5 and the code, including the cost i+13, the body cost 3, the 2k frames, survival of the tag and the unused binder argument.
* The open cut follows the C012 construction with a normal code of F. Only the explicit open proof is used for the two projections. The periodic comparison uses [the weighted visit result](../notes/pointed-tests.md#4-what-a-finite-list-forces) for available segments. The example uses the [long push result](../notes/long-arguments.md#1-a-configuration-preserved-by-conversion) and [precompleteness](../notes/marked-answers.md#2-what-a-classifier-can-see). No assumption that a hypothetical finite set consists of chosen recursive solutions enters the proofs.

The example satisfies the query and cost constraints, with no assertion that it admits the two open equations at its ordinary fixed point. Its infinite count leaves the crucial implication from actual finite exhaustion open. All new arguments are ordinary. No kernel check was run.

## Direct trace checks

Run `python3.12 -B experiments/paired-inputs/trace.py` in the checkout with Python 3.12.4. The [program](../experiments/paired-inputs/trace.py) uses the unchanged term helpers from the base and compares [the recorded output](../results/paired-inputs/trace.json). No randomness. SHA-256 of the program and output respectively

    b4286d33dade84766823cff9c4333fcd2eb097d76e2693a314d5d065ef588f98
    dd6e9d104f03ceef29d0cc725590197664b3d90d5cb2eb83bfa07c843dd593dc

The interpreter runs literal de Bruijn closures. It stops at an exact Ω with its remaining arguments, or at a binder or rigid name. Each call allows 2,500,000 visits. A cap would be unknown. No cap was reached.

1. For r from 1 to 6 compare the two color projections with the actual one-input run at §2, both by descending through displays and by applying to identities inside a permanent operand. Marks count binder entries at the designated unary nodes. The first implementation required the I in a permanent argument to have an empty environment. The corrected test allows unused surrounding bindings. Head and arity are checks on the open axes here. The proof supplies full β-equality.
2. At tags I and K check the two contractions to F X using independent de Bruijn and fresh-name substitution. Compare the binder and body times for X and F X through layers 5 and 4 respectively, including exact identity counts. At layer 5 the binder at X takes 1,093,277 visits with 65,814 identity calls. The initial model counted earlier tag pushes again at each layer. Each preceding input layer actually supplies its own local segment, so there is exactly one setup carrying the tag in the current segment. Through layer 4 for both tags separately run all 2,194 stored operands. Ten give the tags at Ω and 2,184 expose binders.
3. At depths 1 through 5 run Fᵏ z with z as a rigid sentinel. Each new layer leaves another pair of waiting arguments when the next layer is requested. The initial guess of one receiver independent of depth failed even before the extra binder was added. The final check retains all 2k frames. Costs in the cuts column include the final sentinel.

The finite evidence neither certifies behavior at unbounded depths nor classifies any unrestricted fixed set.
