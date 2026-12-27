# A right-depth test that ignores growth trapped in a root-active program

H27-0728 • conditional ordinary argument on [the protected old comparison](geometry.md), fixed LB v2 • [coordination](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8114877086). The new test excludes a submitted vertical path even with arbitrarily deep duplication inside the open loop of the delayed carrier. One does not have to analyze its use in a particular guest or trace a positive cycle there. The result remains conditional on the earlier marked comparison, not a proof of separation.

## Definitions

Call an open finite term R **passive** here if

1. it is root-active at its free variables, i.e. no reduct is a variable, abstraction, or application with zero operator, and
2. in every reduct of R there is no subterm of form x v with x free in that reduct of R.

Do not count uses of an internal lambda's own bound name in (2). The occurrences of free names in R will serve as holes. At each such occurrence independently substitute an arbitrary term without capturing any internal binder. The resulting subtree within a larger term is called a frame with skeleton R. Its holes need not carry equal terms, even for equal free names. The skeleton occupies every surviving constructor of R down to and including the root of each filled hole. It covers a right edge if the **application** at its upper endpoint belongs to the skeleton as an application, not as a hole. There may be many decompositions of the very same subtree. A closed root-active term is already such a frame with no holes.

Define w(y) as the greatest number of right application edges on one syntax path in y, subject to **no two** of the chosen edges being covered by a single frame in y. Zero is allowed. This is a semantic bound. It is finite and at most ordinary right depth. It does not enter the admission test. Any certified subfamily of the frames can be used to give an upper bound.

## How a frame moves

Root activity survives substitution by weak head factorization (notes/resolution/root-cover.md §2). Independent fillings can be treated by giving each occurrence a distinct fresh free name first. Splitting names cannot reveal a display: projecting them to the original names preserves a variable and a lambda and reflects existence of an abstraction reduct of an operator. Indeed variables remain variables, and a renaming, even noninjective, reflects every sequence of ordinary contractions at its positions. Thus a frame never becomes an abstraction or a variable, and no operator call ever crosses its root.

Every reduction strictly inside the frame either works inside a hole or is a skeleton step. A root contraction straddling a filled hole as its operator would require an open free operator, excluded at every stage. Skeleton substitution for a local binder finds all its bound occurrences outside the holes because the filling avoided capture. It copies whole holes with appropriate weakening. No inserted internal piece enters a former hole's interior. Each filled term after one step therefore has the same description using a reduct of R. A step exterior to a frame can duplicate or discard it, rename external variables and substitute into the fillings. A residual that remains is still a frame. These facts apply also to a frame inside the body of a redex: filling an external parameter cannot affect the skeleton. Two overlapping decompositions can be followed separately, with the same unlabelled reduction.

[Slots.lean](../../../lean/hourly/20261227-0728/central/Slots.md) checks the risk of different reductions in copied holes using project Par and Red. For the finite terms under discussion one may use a common ambient variable type for the open skeleton and the plugged term, renaming free variables first. Mesh keeps locally bound names literal, and permits arbitrary, separately chosen fillings at external variable sites. Only requires each filling to depend on external names alone. Quiet prohibits a call to an external name. Mesh.project, Mesh.follow and Mesh.barrier check the open projection, the quantifier over continuations, and a path condition. On any surviving skeleton path, including a hole root, no strict ancestor can call an external name on an operand containing that position. The Lean proof does not formalize root activity, particular origin tracking or w.

## The actual chain can be traced back

Take an arbitrary reduct y of the horizontal cut region in [geometry](geometry.md) and its decorated lift. Join to the protected endpoint as there. At the join take the ordered chain of actual surviving paid boxes. Trace the **specific** boxes back along the joining leg from y, serializing inside first. No boxes are created on this leg. A box has a unique source occurrence at the preceding step, even in a copied argument, by the selected position and the actual bound use into which it was inserted. An operator-prefix box traversed by Hit.cross cannot be a live target. The entire chain traces to one nested chain in y for this reason:

* A reference fixed on a box in a copied argument either points within the same copy or points outside the contracting redex. It cannot point to a new enclosing body box, since the argument's mark names were lifted. A reference on a body box retains its own enclosing binder. Relay only creates tags, never references on an existing box.
* For two adjacent boxes, a separating right edge within the body or a common argument copy already existed. If the inner box traces into the argument and its referenced outer box is external, the original operand edge at the redex separates them. A separating edge above a whole redex is unaffected. No other way of introducing separation is possible: a firing through an operator box breaks it, and an inserted term cannot acquire a reference to a binder traversed on insertion.

This gives particular host positions on one path, each carrying a marker whose **own** descendant reaches that paid field. It supplies more information than the numerical theorem about scores. It does not require the fields to have been present in the syntax of y.

## No such host lies on a frame skeleton

Suppose an actual host belongs to a skeleton in y. The enclosing frame is root-active, and survives around that named host as long as this box survives live. In the case of a step in the skeleton, the host stays on the skeleton at its image. A box around a variable replaced at a bound use wraps the supplied skeleton argument's entire root. A box already on a hole wraps the whole independent filling, even after internal work. A skeleton operator box consumed as a function cannot remain live. A step in a hole cannot transport the exterior box into that hole. An external step cannot insert a skeleton box into the interior of a filling in its own frame. Under duplication choose the actual copy leading to the specified target. Thus at the join its paid root is still on a frame skeleton, possibly exactly at a hole root.

This is impossible by examining the path from the completed S region to that root, endpoints included. A whole field and its Ω k V prefix are applications with zero operator. A list binder and a pair binder are abstractions. The pair body is headed by its neutral bound name. The wrapper a [k,v] is neutral too. The path enters the old child v, never the key or terminal. The only possible root-active ancestor is **strictly below** some retained list binder a and **strictly above** the old wrapper for that very a. This statement includes the first list in the masked comparison, where the designated S wrapper differs from the removed D wrapper. At such an ancestor a is free. The application a [k,v] must be above the specified field in the frame and the path enters its operand. Mesh.barrier excludes that configuration. An application inside a supplied hole cannot enclose a position of the skeleton.

Select a right edge between each consecutive pair of traced hosts. If one frame covered two of the selected edges, it would occupy the entire path between their parent applications, including an intervening host. Consequently

    w(y) ≥ t_j−1      for every reduct y of u_j, 1 ≤ j < r,
    w(y) ≥ t_r−1      for every reduct y of M_(r−1).

The quantified claim is about reductions of the specified terms, not arbitrary beta-equivalent expansions. A single named chain suffices. Another copy with a numerically identical label need not be usable.


## One vertical step

Let a contraction inside an arbitrary term be (λx.M) N → M[x:=N]. Let e be the greatest right length in M to a use bound by this lambda, zero for none. Then

    w(after) ≤ w(before) + cost,
    cost = 0                              if the contracted application belongs
                                          as an application to any frame skeleton,
           max(0,e−1)                     otherwise.

Proof. Pull back a maximizing set of right edges on one path. For a path disjoint from the redex or staying in the body, use the same positions, passing through the original operator and lambda to reach the body. For a path entering an inserted N, take the prefix above the redex and the same suffix in N. Of the chosen edges in M on the way to this use of x, say b of them, substitute one original redex operand edge when b>0 and none otherwise. The loss is at most max(0,e−1).

Check that the result is still allowed **for every potential conflicting source frame**. In the first case, edges within a surviving part are preserved on its skeleton. Any frame above one retained edge and covering a second deeper one spans the intervening syntax. If it contains the contracted application as a skeleton application, that application must have a skeleton lambda, since a hole as operator is impossible. The body skeleton survives the contraction except at the replaced uses. If the frame is instead inside the body, substitutions act on its parameters in independent holes only. Steps internal to a hole cannot uncover any previously covered edge. No frame can be rooted at the eliminated operator lambda.

In the insertion case, a frame covering two retained edges inside N travels with this particular copy, and one covering just the common prefix retains those edges. For any conflict spanning the redex, including one involving the replacement edge, the contracted application must be on the frame skeleton. Its operator is then a skeleton lambda. All uses of x are skeleton occurrences since fillings cannot mention that local binder. Consequently **the entire path in M to this use is on the skeleton**, and all its application edges remain covered in the resulting frame. Every pre-existing covered suffix in N remains covered in this copy. When b>0 the putative conflict with the replacement edge becomes a conflict with any chosen edge among the b. Thus no conflict was possible. The reasoning follows one frame at a time and requires no laminarity assumption on different skeletons.

Finally if the redex application was on even one skeleton, the preceding paragraph puts all b edges on the same resulting skeleton, whether or not that particular frame was ever needed to check a conflict. Hence b≤1. This proves zero growth even for arbitrarily deep use. No invariance of w under expansion is asserted.

## What this excludes

Sum along the serialized actual vertical restrictions x → … → u_(r−1) and M₀ → … → M_(r−1), separately. M_j is the middle list with the entire incoming wrapper replaced by the same inert variable. With n the submitted bit length, w(x),w(M₀)≤n. The two respective cost sums must be at least

    r−1−w(x) > 0,              i+r−d−1−w(M₀) ≥ r.

One can charge only the used insertion steps by tracing one maximizing path backwards through each sequence. Costs in separate regions need not be added as though they were distinct original contractions.

There is an exclusion **on the submitted B₀ alone**. In each selected parallel round of B₀, suppose each selected application in the pre-round source meets at least one of these conditions.

* The application is on the skeleton of a frame there.
* The operator is a closed beta-normal lambda with right depth to every use of its own bound name at most one. For example λx.x x meets this condition with completely unrestricted argument.

Then the trial cannot be the supposed minimum. In particular no amount of duplication inside the indicated frames compensates for that restriction on the other contractions. This does not require the operands of B₀ to be closed zeros.

To see this, project the selected B₀ path successively over horizontal blocks. Every surviving selection is a residual of one of the indicated applications, since newly enabled redexes are not selected in that projection. An operator of the second kind keeps its closed normal syntax. For the first kind, follow the corresponding frame under the opposite steps, and while serializing the projected round inside first. Internal steps act on a hole or on the skeleton. At a surviving application with its own immediate lambda, both constructors remain in the skeleton as they were, with the appropriate copy selected. Exterior substitutions change only the fillings. A residual that disappeared supplies no cost.

At each restriction to the next closed old input, a containing frame cannot be cut in half with a surviving skeleton application in the input. If it starts outside and covers such an application it covers the intervening path. The whole field, Ω k V prefix, list and pair binders and neutral pair body cannot be its root. The only possible location above the input would again require the free a call to enclose a skeleton position. This time use the **D-side** old wrapper. Thus inherited frames still certify the selected redexes on the next B path. Already the first positive cost bound is impossible. Likewise, on restricting to a list exterior, a frame containing a retained skeleton redex cannot come from above the list. The atom replaced by w is either disjoint from it or in a hole, as the free call cannot be on that skeleton. A frame contained in the deleted atom has no relevant redex. The replacement does not capture an internal binder.

The second condition cannot simply be replaced by a shallow test on an arbitrary open operator. A free function above a bound use can be supplied and reduced along the opposing path, increasing the right depth of that use before the projected step. General actual vertical motion remains uncontrolled.

## Shifted form

Write t₀=0. For any d'≥0 and c≥1 with d'+c≤r, shift the c-block script D_c over B₀;…;B_(d'−1) and the restriction of S/D_(d') to u_(d'). For zero shift take S itself. Use the actual prefix cut, leaving partial openings alone. The projected blocks are the specified next c by the [stacked square](../../20261227-0423/central/square.md). There are t_(d'+c)−t_(d') whole BB starts in these blocks. The first need not begin at the first event of a block. Between consecutive starts all intervening activations are included. Mark just their preimages on D_c and run the same argument. The vertical side after D_c preserves its old input and each masked exterior separately. Thus for **all reducts** of the terms shown,

    w(u_c)      ≥ t_(d'+c)−t_(d')−1       if d'+c < r,
    w(M_(c−1))  ≥ t_r−t_(d')−1            if d'+c = r.

For example, every two-start pre-switch block requires two physically nested sites in U separated by an operand edge, outside every passive skeleton, even after arbitrary reductions of U. In the unshifted statement a split 1≤d'<r together with the shifted suffix gives w(u_(d')) + w(M_(r−d'−1)) ≥ t_r−2. This does not identify a shared valuation between different comparisons or prevent such a split in general.


## Exact example and negative control

For the [delayed carrier](../../20261227-0423/central/delayed.md) with Z=λz d s.z z (H(d)) s, H a finite template with no other free variables and t closed, take the whole open body Z Z t a of D(t). The deterministic weak head computation has three steps to Z Z (H(t)) a including one whole-root step, forever. Thus it is root-active. To certify passivity even under early reductions in the body, use the following slightly larger inductive grammar on finite terms with names chosen fresh.

    C = λz d s.z z N(d) s                 FV(N(d)) ⊆ {d}
    L = C C | λd.G({d})
    G(E) = L N(E) | λs.G(E) s            FV(N(E)) ⊆ E and s fresh for E

Here N(E) can be any such term. Each L is closed. Substitution for members of E by terms over E' sends G(E) into G(E') by induction. A contraction in C changes only N. Contracting C C gives λd.λs.C C N(d) s, of the second L form with appropriate copies of C. Contracting a lambda-headed L N(E) gives G(E) by the substitution property. Work at the root of the lambda body G(E) s is possible only when G(E)=λb.G'(E) b, and returns G'(E) s. These cases and internal reductions prove simultaneous closure by structural induction. Finally the class G(∅) a is closed under reduction: the root step on a lambda-headed G again gives G'(∅) a. Its only free a stays the last operand. This covers the inlined H(d) of the actual control. [Local audit](../../../../../reviews/dec27/hourly/20261227-0728/blindcarrier/report.md) and [bounded test](../../../../../experiments/dec27/hourly/20261227-0728/blindcarrier/bfs.py) are independent checks of the simpler presentation.

Thus all three supplies in that vertical old input are on passive skeletons. Moreover the whole D(t) body has w at most one, since only the leaf a is an unfilled hole. The same holds even after arbitrarily many such triples for closed t and the new H-iterates. [carry.py](../../../../../experiments/dec27/hourly/20261227-0728/central/carry.py) on the small finite filler gives raw right depth 25 → 27 → 35 → 43 → 51 → 59 under five triples, with max bound-use depths 1,9,1 on each triple. This is real deep growth but the cost here is zero. This single carrier had been excluded earlier by a special guest proof. The present argument excludes this mechanism as a general class of vertical moves.

For the opposing check take (λf.(λx.f x) N) (λy.Iⁿ y), with Iⁿ nested on the operand and N=I¹² I. The selected inner use depth one becomes n if f is supplied and the open call under x contracts first. The projected contraction raises ordinary right depth by n−1 for n=2,4,8. The control checks the actual common endpoints. The closed normal operator condition in the exclusion is only sufficient.

[Passivity review](../../../../../reviews/dec27/hourly/20261227-0728/passiveref/report.md) points out that an outer duplicator could wrap a root-active term in a display. The proof uses the designated S path to the specified root, never the outer shape alone. [Packing review](../../../../../reviews/dec27/hourly/20261227-0728/blindcarrier/packing-ref.md) concurs on the occurrence-based bound. For clarity, if b=0 no replacement edge is selected even if there are unselected right edges en route to the use. A frame's original operand edge disappears at the step. The proof uses coverage of the application in the source and coverage of the b use-path edges in its residual. Additional possible frames in the target can only restrict selection further.
