# Cofinal omission at just one range value forces uniqueness or infinitude

22 December 2026. Ordinary proof for [#149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149). See the [driver and reduction grammar](left.md#the-driver) and [verification record](mask-checks.md). This strengthens the closed range hypothesis in that note, using the same two-colour argument as the singleton proof, but tracking actual pending calls. This part is not in Lean.

## Claim

Let F be closed and F z diverge at weak head on fresh z. Assume some closed v and some closed **rigid** A (every single step returns the same syntax up to alpha) satisfy

    for every reduct N of F v some N ->* N' has no subtree literally A.    (C)

Then either F z reduces to a closed term or the closed map t ↦ X(t) of [left.md](left.md) injects ALL closed beta classes into the genuine fixed classes of this F. The argument v may be any closed term. The value F v is automatically a zero since evaluation of F z never reaches the variable head. The same holds with a beta-equivalent target in (C), by confluence. In particular any recurrent representative, **even with an infinite reduction graph**, suffices. Choose A closed normal larger than that representative. This improves the permanent cone omission used in [left.md](left.md).

A zero in the range excludes an abstraction reduct of F z by substitution. If F z reaches a free z-spine, [C002](../../research/claims/C002.md) gives infinitely many fixed classes. If F z has a closed reduct, that reduct is fixed and is its only fixed class by substitution. In the remaining case F z diverges at weak head and every reduct retains z. Thus for an operator with a zero in its range and a finite fixed count greater than one, **every** F v, starting at **any** input, must have a reduct permanently containing any prescribed finite family of disjoint closed rigid terms. Take A=λc.c A1 ... An, which is itself rigid and has the displayed terms disjointly. The displayed occurrences may change as reductions proceed. Compare [One power §1](../one-power.md#1-what-every-late-iterate-at-a-zero-would-have-to-contain), whose uniform eligible-context assertion at late iterates has different quantifiers.

## Reduction with two histories

Assume no open reduct loses z. Take m = F z. Recall

    D_t = λu p d. m[d A t d / z],     X(t) = D_t A t D_t.

Each call uses a left half with 3, 2 or 1 binders, with the right half still having 3. Its three stages are

    D3 A t' D3,     D2 t' D3,     D1 D3.

A half contains a template q, a reduct of m, with a pending d A t_j d at each free z. Here t', t_j are independently any reducts of t. A node contains a template q with a closed child at each z. Children are further nodes or calls, all closed zeros. These finite parses and their one-step updates are justified in [left.md](left.md). In particular every template needs z, each child contains at least one call, and no exterior beta step can apply a child as a lambda.

Colour the displayed A inside **each pending d A t_j d in each half** red. The A supplied externally in D3 A t' D3 is NOT coloured. Nor is anything inside a tag. There is at least one red occurrence in every parse. Upon reduction update the parse by the grammar rules, without re-parsing newly created syntax. Every new red occurrence comes from a surviving or copied old red occurrence, allowing a stutter inside A. Indeed the only exceptional operation is the last head step D1 D3. The marks in the left body lose their colour when the local d fires. All the newly pending marks are precisely inherited from copies of the right D3. There are no spontaneous marks in newly printed data.

At a hypothetical common reduct of X(t) and X(s), keep the two parses, red and blue, and advance them on **the very same steps**. If a red and a blue occurrence are ever identical as positions, the sibling two levels up is a common reduct of t and s. Assume t and s are inequivalent, so such coincidence never happens.

## Regions protected by red

In the red parse designate these regions, including all their descendants.

1. In each template q, for every free z-spine z U1 ... Ur designate every operand Ui, with its actual fillings. At the application guarding any such operand, its left side starts with a whole red child or a pending d A t_j d, possibly applied to earlier operands.
2. All the red tag fields t_j in pending spines and all the external tag fields t' still present in partially supplied calls. These fields are allowed to contain arbitrary code, including copies of the opposite program.

Every position in these regions has a red mark strictly earlier in left-to-right tree order. For (1) the guard contains a red mark. For (2) use the preceding pending A or, for an external tag, a mark of the left half.

**Persistence.** If all blue marks are in red-designated regions, the same holds after every further step. Track each region and its descendants by position in the evolving parse. For a rigid redex such as Ω an internal contraction is a stutter. Keep the same marked position and the same membership in each region. No choice of a particular residual node within Ω is needed.

* An operand in (1) cannot be detached by reducing its guarding application. The operator is either headed by a zero child, or by the still bound d in its half. It can never supply a lambda there. A reduction in that child keeps a red child. At the head step firing d, each pending d A t_j d becomes a new closed call child in that very position. Thus the operand stays protected. In the template a surrounding substitution can copy or erase the entire guarding application and can change the operand, but cannot pull material out of this application. The operator-side free z in the projected template remains free in every surviving copy. This covers internal steps, steps in the containing node, and steps moving the whole half.
* In (2) a tag stays in the corresponding field during internal reduction. The last head step moves the pending tags into external tag fields of the new calls. The step supplying p discards an external field without using it. Other steps only copy, erase or maintain the fields. No tag supplies an operator at its boundary.

Consequently any blue mark already in a designated region is either lost or has every surviving copy inside an updated designated region. This includes a step firing the blue d binder, since new blue marks are copies from its right half, never freshly coloured raw data.

## Making every blue mark protected

For **each template** q, the term q[v/z] is itself a reduct of F v. Apply (C) there. Ordinary mask projection gives q ->* q' with Mask z q' N' and N' containing no A. Therefore every literal A in q' lies inside an operand of a free z-spine. Indeed a closed A cannot contain the free z of a changed spine. Unless covered by one, it would therefore appear unaltered in N'. The head variable itself is not A.

Carry out these template advances in the finite red parse, retaining the blue parse along the same steps. One can work from inside out. A contraction of q lifts literally with all its current fillings because it was a contraction with z free. It copies or erases whole fillings. No step opening a child or firing a half is needed. Thus the finished red parse has the stated property in **every** template.

Every blue mark is now protected by red. A literal A wholly from a template is protected by (1). A literal A straddling a filled site is impossible by size, since the filling already contains A and a proper ancestor is larger. The same size argument excludes calls, half prefixes and boundary applications enclosing a pending mark. Inside a pending spine the displayed A is red and cannot be blue, and any remaining possible occurrence lies in a tag. The only other A supplied by the grammar is the external A in D3 A t' D3. Its immediate operator is a lambda, whereas a blue mark must have a variable as immediate operator. A proper subterm of A cannot be A. This exhausts the syntax.

Now advance all blue templates in the same way. All red marks become protected by blue, and by persistence all blue marks are still protected by red. Choose the earliest marked occurrence in the common term. Whichever colour it has demands a strictly earlier mark of the opposite colour, a contradiction. This proves injection. No assumption that the first literal A remains first, or that the two histories have aligned call trees, occurs here.

## Checks and boundaries

* The use of (C) could be weakened to the open condition that every q reachable from one m has a further q' with every A in a free z-spine operand. This is the actual condition used. The left-prefix hypothesis (L) of [left.md](left.md) is different and still useful. Neither hypothesis says that some unrelated input has a constant closed-value test.
* The argument needs an earlier **protected** mark, not just some earlier decoy in the other history. Merely cleaning up the first A and then cleaning up the other side would not work. The protecting applications and the never-used tag fields are what make protection persistent.
* Using arbitrary reducible A without more work would invalidate the no-straddling argument by size. This proof asserts (C) for rigid A only. No completeness or decidability for general targets, and no solution of Q001, follows.

## Visible refinement

Use the [visibility convention](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/035ddde76467804d0f2853a3f99fce4d6f773ea5/notes/route-c-visible.md). At each literal Omega w ignore w, even under lambdas. The next operand in Omega w u is not ignored by that test. Suppose every reduct of m has a visible free z. This follows, for instance, from two outputs distinguished in that note's comparison. If a single F v cofinally lacks a **visible** occurrence of some rigid A, the same injection follows. Use the larger rigid B=λc.c A L in place of A, with L normal and B larger than Omega. It likewise must be cofinally absent visibly.

When projecting onto the endpoint lacking visible B, treat the outermost ignored operands as in that note. If a mask covers the entire ignored application it already puts any B there under a z-spine. Otherwise, when the masked operator at Omega w is altered, reduce it to a z-spine using the nonempty Omega mask lemma. That puts all its operands under the same protection. With the original Omega intact the operand remains ignored. These local reductions can be made at disjoint outermost sites outside pre-existing masks. A new B cannot straddle a changed site there because that site contains the free z. In a changed Omega itself every B remaining after the head reduction lies under the new z-spine. Thus every B now in a template is under a z-spine or ignored. This is the only change needed to template cleanup.

Include ignored regions in protection. Ignoring persists for residuals since literal Omega stutters, cannot expose a binder, and is closed. Each red half, call or child has an intrinsically visible red mark. For a half use a visible z in the template. For a node use a visible z and descend to the corresponding child. All fillings are larger than Omega, so no enclosing literal Omega can newly be made across a filling. The pending spine and half-prefix applications do not hide the specified mark. A visible position protected by (1) or (2) has an earlier **visible** mark, since its guarding child or half is visible at its root and contains an intrinsically visible mark. For (1) the guard lies along the operator side, so its root cannot have been ignored while the protected operand was visible. At the end take the earliest visible marked occurrence. This proves the claimed contradiction.

This extends the first-visible-marker result of [left.md](left.md) from permanent omission to cofinal omission. The difference from the original Route C statement is the first image at arbitrary v with a divergent F z visibly needing z, and rigid markers only. Route C permits arbitrary terms at its own D2 tests.

## A separate extension to some nonrigid markers

Here the marker A may be an arbitrary closed term. In (C) require that N' omit **every reduct** of A as a subtree. Suppose X_A(t) and X_A(s) constructed with this A have a common reduct but the tags t,s are inequivalent. Then

    some reduct of A has a closed subtree beta-equivalent to X_A(t).        (S)

The subtree can be the whole reduct. In particular (C) gives the same injection if no reduct of A contains any closed zero as a subtree. This includes some A with no normal form. For example λx.(λw.x(w w))(λw.x(w w)) only puts extra occurrences of x in front of the same application, and has no closed zero in any reduct. The example is illustrative, without asserting a new application to a particular F.

For the proof use independently reduced copies of A, like the copies of t in the grammar. Now colour the initial **d leaf** of each pending d A' t_j d, rather than the A' root. A shared coloured leaf still identifies the two tags. Under each contraction new coloured leaves come from old ones, with the old head d lost when the half is supplied. Include all the A' fields, pending and external, in (2), alongside the tags. They have the same persistence proof, using the unused binder u. A mark in a pending field has the coloured d to its left. An external field has a mark in the left half to its left.

After red cleanup, consider any blue coloured leaf outside the red protected regions. In a red pending spine the first d is red and cannot be shared, and the final d is a right operand, whereas a blue coloured leaf is a left operand. Thus the leaf comes from a red template. Its immediate right sibling must be some closed reduct A' of A. This sibling comes from the same template with fillings, since a template is never a single free z or a bare bound variable at its own root. If there are no fillings within the sibling, it was already A' in the template and is covered by a free z-spine operand. That protection must cover the blue leaf too. Indeed an operand protected at its very root would have a free z-spine as immediate operator in the template, not this locally bound variable. A pending filling inside A' is impossible since its d would be free relative to A'. Consequently the only remaining possibility is a node filling inside A', a whole closed child equal by beta to X_A(t). This is (S). If (S) fails, the same cleanup in the reverse direction gives the previous contradiction because X_A(t) and X_A(s) have the same class. This argument makes explicit what the size argument alone cannot do for nonrigid markers.

In particular for a finite non-singleton fixed set there is **one** class b, independent of A, such that every F v permanently displays a reduct of every A for which (S) with b fails. The map on Church pairs (A,t) returning X_A(t) is a closed map into the fixed set, constant on such pairs by the ordinary finite range theorem (precompose with the two closed projections from an arbitrary input). Use that class b and just two distinct normal tags. The two possible markers giving collisions really have the same b. For an arbitrary A containing a b-class child the proof says nothing further about permanent display of A.

Here is the finite range argument in full. If a closed term G had a finite range of size at least two on closed terms modulo β, fix a list of representatives of that range. On input any closed text u, dovetail β-conversion searches from G u to all the representatives. Exactly one search succeeds, so membership in any chosen fibre is decidable on texts. Pick M inside this fibre and N outside it. A universal partial recursive interpreter on Church numerals, with the two outputs 0 and 1 followed by a selector for M and N, supplies effectively a closed term u(e) reducing to M if program e on e returns 0, and to N if it returns 1. This uses only the ordinary representability of partial recursive functions. The fibre test on u(e) would separate those two sets. The program returning 1 inside the separator and 0 outside it contradicts the separation at its own index. This rules out such a G. The argument does not provide an effective list of representatives from a promise of finiteness.

## Control for the first-marker shortcut

Let δ=λd.d d, K=λa b.a, and put

    P = λs d k.k (s s d k) (d d),     U = P P δ K.

The five weak head steps U ->3 K U Omega ->2 U visit a transient literal Omega, absent in U. Initially only the first redex exists. The parallel-round induction in [examples.md](examples.md) gives recurrence despite reductions inside the duplicated call. For F z = U z and v=I, F v satisfies (C) for A=Omega. No reduct of F z can satisfy the simpler left-prefix hypothesis for this same marker, since every reduct returns to U z and can again produce Omega before z. A scan for just the first literal Omega in a reduct of X(I) really does read the wrong position after six head steps and recovers after two more. This verifies why the proof uses histories. It separates the hypotheses for a **specified marker**, without claiming there is no other marker for the prefix proof. The [bounded control](../../experiments/astra-dec21/masks/decoy.py) also checked 665 states through depth ten.

## Remaining obstruction

For a completely arbitrary reducible display the obstruction is an active closed child straddling a foreign pending field as in (S). A first-occurrence test, treating a closed field as indivisible, changing the tag, adding an unused wrapper, and repeating a prescribed display a fixed finite number of times do not exclude that event in unbounded width. Nothing in this argument identifies universal pointwise constancy with open erasure beyond the hypotheses in [criterion.md](criterion.md).
