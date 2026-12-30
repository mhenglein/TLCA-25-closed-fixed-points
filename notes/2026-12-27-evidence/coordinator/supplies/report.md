# C0/supplies | R1 | S26-2040 | 27 December 2026

**PASS.** The fresh law suffices for the total count. Independent ordinary reconstruction and Lean source readback for [the assigned claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8108337855). One adversarial test, zero failed attempts. No failed implication in scope. First verdict recorded before consulting any handoff or peer verdict. No peer verdict needed.

## Exact scope

For every four-tuple c of finite terms with at most one free placeholder, and every finite a with at most z free, set C = c[a] by simultaneous capture-avoiding substitution into the four fields. With x distinct and fresh, assume in context z,x

    a x =β J_C(a x).

Then the total set of closed β-classes fixed by G = λX z.J_C(X z) has cardinality ℵ₀. Here J_C(m) is the literal C021 list with old packet λv.v (λf u.u) m. Fields may ignore, duplicate, or bind around the placeholder. There is no separate free occurrence of z in c outside that substitution. This is Charged.uniformInfinite (1391), with the upper bound from countability of finite closed syntax. The special printer links in §1.1 are unnecessary for this count.

Charged.allSuppliers (1447) assumes only a =β λn.B_C (n z), for B_C = D_C D_C and D_C = λd t.J_C(d d t). Shift this equation under x and apply to x. The root step opens n to x and leaves the older z intact (freshOpen, 1433, both Option cases). Then B_C (x z) reduces in two head steps to J_C(B_C (x z)). Congruence gives the fresh law. This premise is realizable for each c by W W with W = λu n.B_{c[u u]} (n z), by one root step. No particular implementation is assumed.

## Reconstruction and adverse test

1. **One open comparison supplies every scope.** By Church-Rosser choose b with a common reduct using b parallel rounds from a x and arbitrary work from J_C(a x). For each h ≥ b, take as sources a and every open r with a similar comparison r versus J_C(r) at cost ≤ h. Padding permits stutters. In every local context with distinguished z, substitute the actual local z for the old name and any U for x in the original comparison. Parallel substitution with reflexive arguments preserves b even if U uses z or local names. Thus a U has an abstraction reduct for every U. For generated U its packet and fields are generated. The other sources already have list comparisons at arity zero. This proves Book for that source set (freshPrice, stableOne, 1363-1389). No bound across all solutions is assumed.

2. **A reduced second supply under a pending binder.** In scope z,t take generated U and V, for example V = λq.t (a U) (a U), which discards q and duplicates a local computation. Allow reductions anywhere in a U V, including beneath lambdas. Made allows local t and embeds a with only z. Mark is an actual reduct of Made. Factoring a generated predecessor into head work and inner work (surface, inspect, 641-699) recovers structural children or a source with a spine of generated arguments consumed at live prefixes. This avoids assuming a reduced argument is itself syntactically generated. At the second supply, priceApp (728) gives

       a U V  ≼_{h+1}  item C V 0 (V ⟨0,a U⟩).

   The extra round opens the list. Compare.left via rectangle transfers this comparison to **any** reduct on the left at unchanged cost. The right item has no abstraction reduct, preventing a further consumed argument. Its entire wrapper is generated even when V discards the packet. One never recovers the packet from the value of V. The first input may be arbitrary for liveness. The generated inputs for the comparison come from the factored spine.

3. **One charge reaches the old wrapper.** If a display λb.I₀(P) reaches a mark in i rounds, P reaches a mark within i+h+1. In structural descent pricedStage preserves i on the selected child. A split has a zero operator, unlike a stage reduct whose operator can expose a lambda. A pending stage operator cannot be a list atom because its fresh tail letter remains quiet while a list uses its binder as an operator (rowQuiet, noOp). At a whole list or stage atom, oneBill or zeroBill pays once and switches to joint on an actual shared endpoint. Both new front and back wrappers on the right are generated. A pending match opens the same new letter on both sides, lifting old names, controls, and the selected wrapper. The recursive call is on the smaller common body. reachDrop substitutes closed I for just that extra letter in the comparison and mark, preserving the bound and all earlier locals, including t. A visible match takes the complete common wrapper. joint never calls singleCharge. Thus nested supplies do not multiply the bound (opMatch 944ff, joint 1011, singleCharge 1077, charge 1087).

4. **Strict decrease and actual count.** Use the delayed call of §3.3 with depth H = h+2. Its display X_H reduces to J_C(X_H), so λz.X_H is fixed by G via opStep, atFresh and fixedX. Before the compulsory ticks a mark on the call or partial call would either force a mark on bare z or give an atom reducing to a variable-headed application or a lambda with such a body. noMark, thinAtom and thinLam exclude those cases. Each parallel step then stutters or spends one tick. After H ticks the rectangle transfers remaining work to the exposed wrapper and packet. Stripping them gives a mark on X_H itself (untouched, spent). A join with generated syntax would supply some price i by confluence, then another price i+h+1−H = i−1, impossible for the least i (outside, 1282). For any finite family of actual fixed terms Y, each open Y z satisfies its equation by applying G Y =β Y to fresh z. Raise h to include all their finite comparison costs. Equivalently Seq.level raises the price to admit every earlier witness, and betaLam reflects equality of closed abstractions to their bodies. Seq.infinite gives a β-injective sequence of actual closed solutions. FrontierResearch.Infinite (271) has exactly this meaning. No η, discrimination by observations, termination test, or coverage assumption. All other classes, including indistinguishable divergent ones, are included in the count by the same upper bound.

## Limits and release

Closest result Protected.parameterInfinite (1244) uses syntactic Safe and gives a particular separated family. Charged uses the open law instead, with delayed witnesses. It does not assert safety or separation of that earlier family for arbitrary suppliers. The general construction of Ready for arbitrary finite arities in §3 is an ordinary argument, unnecessary for the checked arity-one and arity-zero instances. No unresolved implication for this assignment. The next boundary would be deriving a single open comparison from agreement only after closed substitutions. That inference is absent here and was not tested. No work on coverage or later sections.

Base 2d6fe3160a8816a06a16f183d0a870122a509a89 matched HEAD and origin/main, formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. Git 2.50.1 (Apple Git-155), pinned Lean toolchain v4.33.1. Source review only. No separate stdin test or build, as the exact arbitrary reduct case is explicit in the declarations and C0 owns replay. The input reports only subsets of propext, Quot.sound and Classical.choice, with the sequence using choice for prices. No local axiom or admission found in Charged. No random seed, bounded enumeration or inference from a search miss.

Read-only commands from $REPO, with representative ranges for readback

    B=2d6fe3160a8816a06a16f183d0a870122a509a89
    U=related/generator/parameter
    git rev-parse HEAD origin/main "$B":formal
    git show "$B":formal/FrontierResearch.lean | sed -n '1,12p;103,114p;268,277p'
    git show "$B":formal/FrontierResearch/Directed/Budget.lean | head -94
    shasum -a 256 "$U/report.md" "$U/Charged.lean" "$U/Protected.lean"
    sed -n '1,280p' "$U/report.md"
    sed -n '1,45p;397,438p;469,516p;530,1461p' "$U/Charged.lean"
    sed -n '1241,1249p;1275,1299p' "$U/Protected.lean"

SHA-256 in command order

    533df63d6a90c9a947269ec39b68876e188ee7de7fd8c119973db02f31a6819d  report.md (input)
    6c09d0eef9e045443fc13463d5ea6c17583dc4fd16c3248fd3c7d8dc71b759bf  Charged.lean
    3a4b0b937003b00f7570fcd46f6903ec57f0bc8f5c92acd578b921dd9d99a5e7  Protected.lean

Private output directory swarm/C0/supplies. Checkpoint SHA-256 20b41185c98ff75416ec945d552ff0825ede24932c9503afb5890f6ae6c28e10. Blind first verdict SHA-256 5b5259633b653e45ee8fd738a36ee92eaf06d4c81fdaeb7cfa60308be39abf8c. Released to C0. No retained paths or jobs. Private drafts only, no repository or external change.
