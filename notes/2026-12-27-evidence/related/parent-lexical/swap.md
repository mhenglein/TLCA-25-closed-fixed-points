# A literal return with disjoint projected targets

27 December 2026. Private extension to opposed.md (8604c4934513c28d8e10f15327f567759cf1b681cefdf17ad591ef85f4343857) and the restriction and question in the independent review (d5f324cf5f2f46a9e48b6679e9713287d99e65e9dfe7e264c1370b678175849f). #150. Base 2d6fe3160a8816a06a16f183d0a870122a509a89. Use the same literal schedule, notation, hypotheses on list occurrences, and projection rule as there. This is a separate return test.

## Why this test

The restriction in the review is useful. On a minimizing comparison with i≥q(p+1), a shortest return through t fields from U to the same literal x admits a labelled alignment through the first t fields from x on both arms. But an agreed endpoint path may trace back to two different nodes of the returned copies. Does repeatedly aligning a literal return allow even one common projected node? This is a step one might want before transferring a uniform noncrossing result to individual marked binders.

**Verdict.** Even literal prefix agreement of the *entire reductions* through the short return allows no common projected node at all. The example works at every positive return length on actual approved inputs, without shortest depth. If the padded installation merges, it works also on a shortest path from U to P through the literal x for any h≥1,t≥1 with h+t≤L, with H(x)=h and H(U)=h+t. These approved comparisons are **later** than the minimum. Thus the counterexample concerns an inference from alignment and shortest depth alone. Whether the extra cost and global minimum can force a specified common target remains unresolved.

## A field with two rotating supplies

First use F_c(z) and its unique old wrapper l [c,z]. In a second version use C_c(w,z) below, with the transported incoming wrapper l [c,z]. Only the exterior changes. Call the chosen template G(z). With fresh a,b define the recursive child b b a I. Use fresh names in every displayed binder. Let T(s) be the field G with the whole old wrapper replaced by s, written in the scope of its list variable l. The occurrences of l in that replaced wrapper refer to this displayed binder. Put

    E(b) = λz g.[c,b b z I]
    D = λa b d.(λu m.T((λv e.l (u v I)) a I)) E(b) I
    x = D D D I.

Here u, v, z have dummy second arguments m, e, g. All free occurrences of a and b in the displayed body are bound by D. The surrounding closed keys and the nonselected positions never capture them. Throughout, "free" for reductions means the height-preserving steps of heights §3.

Unroll the head copy by three supplies. Supply u then m. In the wrapper, **under v and e**, supply z with v then g with I. Then supply v with the first argument of D and e with I. This is nine free steps to G(x). Each first supply has at least two leading lambdas on the operator. Each final supply has argument I. Equivalently normalize the wrapper under the three head binders first, at the head copy only. Do not normalize its two argument copies. The order under v is chosen for the interval test.

Name the three D copies in x by O,A,B, from left to right. Project a path ending at a node of the child x back through this one unrolling. A node inside the first or the second D comes from the original B, with suffix unchanged. A node in the third D comes from the original A, with suffix unchanged. A node on the application spine or inside the final I comes from O. To see the last clause follow the applications and I in b b z I back through E(b), all written in the head copy. The top application of that child is itself preserved. A replaced variable is projected to the corresponding operand even if the target is exactly the inserted root. In symbols the map of position categories from output to input is

    outside → O,   O → B,   A → B,   B → A.                       (1)

No category is fixed. For clarity the outside case goes to an internal location in O. The next step treats that location by the usual O rule. Exterior joins of open fields leave (1) unchanged, including any substitutions into the transported list.

There is a second way to see the obstruction. Give width one to the edges into V, into the old pair at its wrapper l, and into the old child in that pair. Give every other edge width zero. A path into the first or second D of the child retains the last unit in E(b) while the first two are grouped at the u supply. A path into the third D groups the last two at the v supply. The whole calculation uses the stipulated order under v. Therefore the classes A,B give opposite groupings. After one reverse step the path has entered some D. At every step thereafter consecutive choices alternate between the two groupings. This is a statement with **one selected field given positive width at a time**. With many positive fields a group can extend into the lower fields and its restriction gives the asserted group. It is not the simultaneous whole-interval result of opposed.md.

## Exact comparison and alignment

Let J denote the open field reached from G by doing the chosen exterior work only. In version one, G=J=F_c. Write s for the path just constructed followed by this work, x →* J(x). For every c and integer t≥1 use the literal comparison

    B = s^t          x →* U = J^t(x)
    A = s^(t+1)      x →* J(U).
    Right arm        F_c(x) →* J(x) →* J(U).

Here iteration goes inside the deepest chosen child, exterior first, and the last part of the right arm is B. Thus A begins with literally B and continues by a single s in the terminal x. This is stronger than labelled alignment through t fields. In the residual square the common prefix can just be cancelled. The old operands, including the final x, can be left alone when the keys are joined openly to K for version two. Count the t fields of U itself on the return.

Take **any** two extensions of these two labelled histories to a common labelled endpoint, starting with the same labels on the source x. Take **any** one endpoint path whose two backward projections end at nodes of the two literal terminal copies of x before these extensions. If the two nodes were the same address, projection through the committed histories would give (1) iterated t and t+1 times at that address. The results are in different categories, contradicting equality of the initial projections in gate-intervals §1. The hypotheses here include the equal final weights needed in that lemma. There are genuine such paths. For example extend B by s and take any node in the resulting final x. No particular choice of the extensions can produce the same address. This is stronger than a single erased test node.

For t≥3 one can also use any agreed field j with 2≤j≤t−1 counted from the outside. A common terminal address would have passed through at least one reverse step on the short branch and one more on the long branch before j. At j it would exhibit opposite groupings on the common triple, again impossible. At t=1,2 use (1) directly. These examples do not violate the review's prohibition on a **uniform** orientation for independent choices of terminal nodes. Taking a different address in the other history changes the conclusion. Iterating s for extra returns never fixes the one-step discrepancy in (1).

## Shortest under the merger hypothesis

Assume merger and fix h,t as above. Use an actual approved front [a₀,v₀] at a₀=βK as in the two-slot construction of the review. Put w=F_K^(h−1)(P), so H(w)=h−1. Choose a literal join w →* Y ←* v₀. It exists since v₀=βP. Let C_c(r,z) be the expansion of F_c(z) at that front with just v₀ replaced by r. The incoming [c,z] is in a separate wrapper. Use G(z)=C_c(w,z) and J(z)=C_c(Y,z). On the right, obtain J by true front delivery and v₀ →* Y. On the left each unrolling of x gives G(x) freely and then uses w →* Y. This pays for the *same* J each time. The join is independent of c and all paths are actual finite beta proofs, uniformly written for every c.

The finite-exclusion argument in opposed.md §2 gives approval for some c=βK in the literal schedule. Ensure the index exceeds L by finite padding of the text. In version one the same argument works in each key class with no merger assumption. In version two, approval implies x=βb(c)=βP. Thus the old child x can be joined to the back at a₀. The alternative slot w in G(x) can be taken as old without reducing w. This gives H(x)≤h. Conversely the free unfolding and the two-slot inequality in the review give

    H(x)=H(G(x)) ≥ 1+min(L−1,h−1,H(x)).

Consequently H(x)=h. The ordinary open field bound applied t times to J gives H(U)=h+t, including equality at the ceiling. Joining exteriors to F_K at fresh names leaves the terminal x untouched. Following that literal x by its least reading attains the claimed shortest depth. The shorter path **from x through B** has raised the height by t. Only the continuation **from U** is asserted shortest. The cost of reaching Y is unrestricted. In particular this is no evidence for a minimizing comparison with a rotating return. The two-slot inequality relies on the list occurrence lemma, including partially supplied wrappers, not on treating either substitute as an actual printed term before the join.

## Checks and boundaries

* Rotate.lean, SHA-256 9457b8c31683f25ec299b764b22b4536ba0f86965306afb4a84b209cc8db21c4. Lean 4.33.1 on the unchanged formal tree with warnings fatal. Free.red, rotate, direct, underFirst, noSame, opposed passed. Only propext and Quot.sound at most. The calculus and dummy are from the separate Shortest check. The normalized operator lemma takes the operator-only free path as hypothesis and proves that the two unnormalized arguments restore **exactly** the starting x under an arbitrary one-hole body. The wrapper lemmas test both supply orders on open terms. The final two facts concern the finite map (1). The actual projection rule, free normalization in the surrounding field, literal approval, two-slot estimate and common-target conclusion use ordinary proofs. Initial substitution and simplification errors were repaired by commuting substitution with weakening and simplifying Option.map explicitly.
* swap.py, SHA-256 0aeb12c250daba59429573e20b080f92c42ea3b9d5e87defb208cb908e6693dd. Python 3.12.5. Uses the earlier opposed control. From the project root run PYTHONPATH=experiments/resolution python3.12 -B <directory>/swap.py. Full outer field with finite normal filler at 1,2,3,4,7 unfoldings, all 53,815 targets across depths. Reduced outer field at 1,2,3,4,7,13,22, all 1,043 targets. Free guards checked, erasure against ordinary substitution, both orders reach the same ordered labelled tree, (1) checked on paths, and projected intervals verified for the stipulated order after restriction. The initial checker overclaimed simultaneous groups with all fields positive. A depth-two target in the head copy gave a group [1,6], hence the restricted claim. Neither control executes the entire installed program. No random seed. Lean command, from formal/, is LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin < <directory>/Rotate.lean.

Stop this proposed upgrade. It cannot follow from literal alignment even with arbitrary many repeated agreements. The precise next obstacle is to obtain a bound using the charged cost before the first change of selected wrapper, or a method insensitive to the terminal copy. Q001 open.
