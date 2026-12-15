# Review of the open stack and point tests

15 December 2026 · [Proof](../notes/open-stacks.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7727486675) · base `fc3eb5369403f1db642c66be91c0f425dd873d31`

## Proof checks

* The first reading of a collision failed with arbitrary nested labels. The opposite mark may cover the first mark, so restoring the outer label by β does not restore the inner **cut**. The written result uses an extra congruence on whole packets and proves where it can be removed. An independent reader checked this obstruction and the varying self-application operand. A naked half cannot be replaced freely in the proof. The final I guards the generator and the three arguments underneath the long recursive push matter.
* Another reader checked the join argument. A surviving mark in the recurrent case must be grown in **both** halves before returning to the recurrent representative. Reading the replacement at an open site uses its own right label under the actual surrounding binders. After substitution it still describes a fixed term. This argument proves rigidity at the simple target, without presupposing either rigidity of general terms or injectivity of the decoder.
* The written §§1–3 were checked independently for overlap, substitutions and the order of choices. The normal decoder pieces are closed. A proper packet inside another is in a label. Pick a predecessor with unbounded further history before choosing the depth in [C013](../research/claims/C013.md). The final zero used to make the equality open retains the generator of [C007](../research/claims/C007.md).
* Review of §§4–6 checked the higher argument positions at the common filling, the length estimates and the example. Matching two long pushes need not match their times. The operand condition is imposed on all sufficiently long pushes at the chosen position. An earlier argument considered only the head stops of T T. This missed β-steps under a pending binder. The repair uses preservation of occurrences of used binders in the λI term T T w. For the point obstruction one also needs the literal pair operand to persist. In T T the root contraction gives λu.T T u. Under the new binder another such expansion or contraction of an identity forwarding step can occur. In general the operator is T T or λu.P u with P another such operator. This grammar is closed under reduction. Hence P q retains q up to reduction, even through a contraction at the root.

The β part of the transfer uses [the argument comparison](../notes/long-arguments.md#1-a-configuration-preserved-by-conversion). The [classifier implication](../notes/marked-answers.md#2-what-a-classifier-can-see) uses totality only on the fixed promise. No argument assumes all solutions are reached by S. These are ordinary proofs. Formal verification was not run. No unrestricted finite count has been decided.

## Finite evidence

Run `python3.12 -B experiments/open-stacks/trace.py` from the checkout with Python 3.12.4. [Source](../experiments/open-stacks/trace.py) and [expected output](../results/open-stacks/trace.json) have SHA-256 respectively

    f3e7a95b8596021cf83efe8006604caf1bec5c8648748739cb76c877c15d0f6d
    f7c9ef9ddb55fd15e0494452f06d40f6c0e5556bfb3ed6022423f4d194f68479

The script uses the unchanged substitution and replay helpers of `regular-separation` and `fixed-descent` at the base. The closure machine inlines stored bindings in de Bruijn notation. There is no randomness. A call to `observe` allows 100,000 visits. Reaching the limit would be unknown. No run reached it.

1. Check the exact reduction to F applied to the original solution for I, a free variable and a nested label, at each of I and the §6 operator. Each step compares de Bruijn and fresh-name substitution. The lengths are 8 and 232 respectively. Separately expose W W before erasure. The first address omitted an application on the path to I W.
2. At F = I compare K with an open nested label and one step of additional core growth. Through 40 completed self pushes the control words agree on 1,721 visits and 352 completed pushes. Of these, 156 have identical operands, 78 carry the recursive calls, 40 carry the changed halves at position 3 with maximum length 41, and 39 each carry the ignored argument or the discarding abstraction. The initial prediction missed Q still waiting and the latter three-visit pushes. The check now verifies their actual positions and the inlined abstractions.
3. Check 30 rounds of T T z at lengths j+4 from j = 0. For each open depth 1 through 6 read every layer of the example. This gives 21 layers at 903 visits each and 42 bottom-argument checks. Each takes 28 completed pushes there and checks the final 20 for consecutive lengths and constant argument, then compares the operand with the predicted open expression.

These calculations test reductions and finite prefixes. The proof supplies the unbounded statements.
