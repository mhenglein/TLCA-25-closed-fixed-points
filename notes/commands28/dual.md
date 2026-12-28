# Two unequal descendants are required for a merger

28 December 2026 · [Question](dual-plan.md) · [Lean](Incomparable.md) · [Replay](dual-replay.md)

Suppose the two proposed answers in the construction below agree. Choose a smallest common reduct R by node count. A single additional diagonal record then supplies a literal term x and competing reductions x →* u and x →* v. The key conclusions are simultaneous.

    A →* u       B →* v        |u| + |v| < |R|
    every common reduct w of u and v satisfies |w| ≥ |R|.

In particular neither u nor v reduces to the other. The price bound counts both endpoints together. The same x is used twice. This does not yet rule out the required expensive join in pure β.

## 1. Only diagonal certification

All equalities use pure β on finite closed terms. Take the normal tags and [C021](../../research/claims/C021.md) one-binder literal list output J of [Two commands](../descent28/two.md). Write ⟨x,y⟩ for λk.k x y. The data tags a and b are ⟨e₀,e₀⟩ and ⟨e₁,e₀⟩. The packet r(s,t) is ⟨⟨s,t⟩,e₂⟩. The eᵢ are the distinct normal witnesses of the [library](../../formal/FrontierResearch/RepresentedActions/Tags.lean). Put

    A = J(a)                 B = J(b)
    V(s,t) = J(r(s,t))       D(t) = V(t,t).

Print permanent links r(A,A)–a and r(A,B)–b. At the other levels consider all finite certificates D(v) = v. Admit each as r(v,v)–a. It is also safe to omit one when there is already a finite proof of V(A,v) = v. In particular either of the comparisons v = A or v = B suffices. Use any terminating bounded positive search for the omission criterion. Invalid and omitted cases can use a–a.

Use a separate trial per address and the same numerical self-reference and literal menu instructions as in [the earlier construction](../descent28/two.md#installation). Here the decoder for an admitted v supplies two copies of **one and the same expression** x for that address. We require x = v up to β. There is no need to test whether two arbitrary spellings already agree. At index e the finite program writes the list, hence the finite terms for V and D using this e. It checks the trial's certificate on these actual terms. Numerical self-reference supplies the matching e. Branches returning the two permanent values use literal A and B in their packets by inserting the enumerator parameter into the list matrix. This construction is an ordinary argument. Lean checks the conclusions under the stated menu and printing requirements.

## 2. Two different uses of the list

**Joint injectivity holds with any subset of the certified admissions.** At the permanent levels link realization gives V(A,A) = A and V(A,B) = B. Each admitted v has V(v,v) = v by its proof, and V(v,v) = A by its link, so v = A. Consequently every pair packet that is a list endpoint has first coordinate A and is itself a fixed call, meaning its second coordinate y equals the value at that pair. This conclusion needs only the list endpoints, without any negative information about omitted trials.

If two different packets have equal outputs, [the kernel theorem](../../research/claims/C021.md) forces both to be β-equal to listed endpoints. The data tags are disjoint from packets by the second projection. The preceding conclusion gives equal first coordinates and equal second coordinates. Thus the packets could not have been different. Pair projection now gives joint injectivity. This argument also applies if A = B.

**Diagonal uniqueness uses coverage.** For any fixed v of D, admission gives v = A. In the omission case V(v,v) = v = V(A,v) and joint injectivity gives v = A again. This proves coverage without assuming a successful separation. Only this part and the selection conclusion below use coverage of all diagonal proofs.

**Every other row is infinite without coverage.** At s unequal to A, the argument of [Own row](../resolution/own-row.md#the-other-rows) applies because no listed call has first coordinate s. In the Lean test, take the template t(y) = J(r(s,y)) and the sequence `Shorten.state t i`. Its values are fixed by construction. A purported equality between two different indices yields a common reduct. At the literal list layer a chain starting at r(s,y) cannot meet a listed end. The only possible change goes to the other old packet directly and projects to a smaller join of the two second coordinates. This is the exact hypothesis of [Shorten.separate](../../formal/FrontierResearch/Shorten.lean). In particular when B differs from A, **the row of B is infinite**. The second-command hypothesis of the previous finite construction is unavailable.

If a closed f selects a fixed point of every row, take t with f t = t. Then D(t) = V(t,f t) = f t = t, so t = A and f A = A. Indeed the [restricted control](LocalChoice.md) only needs correctness on a set containing every output of V, by taking a fixed point of t ↦ V(t,f t). Thus if distinct, B is inaccessible to these choices. See [the review](../../reviews/commands28/dual.md) for what choices on syntax can and cannot imply.

## 3. The joint bound

Use the stronger literal printing convention for node comparisons. The [Lean input](Incomparable.md) calls this Tape. The two assumptions, Menu and Tape, are distinct. Menu supplies the endpoint and coverage claims above, while Tape supplies the literal projection. For a Tape comparison color a and all program addresses on the a side true, and b and both programs of the r(A,B)–b level false. Exactly the r(A,A) packet and the extra r(x,x) packets occur on the true side apart from data. No link changes color. Each address has its identifying numerical last argument. After a successful selection on fresh branch variables the remaining instruction discards that argument and returns the prescribed body. Thus by [exact dispatch](../../formal/FrontierResearch/LiteralReturn/Dispatch.lean) every raw program reduct either is an application retaining its last address up to reduction or comes by reduction of its literal return body.

Take a common reduct R of A and B. Use C021 to get a chain from a to b with joins strictly smaller than R. A color change has to occur at a join. Two unfinished applications meeting have equal address, and an unfinished one cannot meet a packet or data abstraction. Unequal tags cannot meet. Thus some r(A,B) faces a true packet.

* When this is r(A,A), project a smaller join of A and B. Recurse on that join.
* When this is r(x,x), project at that **same** pair of positions, first the outer data field, then both children of the inner pair. The two copies of x may have evolved differently. The inner pair has more nodes than its two children combined. Hence u and v satisfy the displayed strict sum bound for the original R.

This proves the first assertion for **any** R. Now minimize |R|. Any common reduct of u and v would be a common reduct of A and B, so cannot be smaller than R. That proves the second assertion and rules out the two directed continuations u →* v and v →* u. In particular a sufficient test for separation is that all relevant forks on all actually delivered terms admit a join of size at most the sum of those two endpoints. The [counterexample to unrestricted use](fork-cost.md) is in pure β. It is not shown to be a fork on this installation.

## 4. What this leaves open

The restriction to a single diagonal payload buys two simultaneous joins and the sum bound, unlike the [earlier one-argument statement](../descent28/two.md). The cost of the new common continuation is still uncontrolled. A decoder producing a convertible x cannot be replaced by a desired v in any of these size assertions. [A different test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8151771794) asks whether one directed number of parallel rounds can give a descent after changing the installation. The joint bound above is independent of that test. Even separation alone would give a lower bound of two on the A row, without an upper bound on the other solutions of that row. [Q001](../../research/questions/Q001.md) remains open.
