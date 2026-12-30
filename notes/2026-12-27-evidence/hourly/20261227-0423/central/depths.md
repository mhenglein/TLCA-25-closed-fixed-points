# Repeated exposure on both sides of one common depth

[H27-0423](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8111778685). Consequence of [live](live.md), [the common print construction](square.md) and [the finite-domain check](interfaces.md). Same hypotheses throughout. Keep their j,c,b,B,H and set t=t_j. The long tail condition is deliberately slightly stronger than the original.

In the one extension of the horizontal stack take the same marked printed child in the same masked list N as before. Use the **whole** E chain of paid application roots, indexed by a=2,…,t. These occur at relative depths l−r+a inside the print. To see the indexing, E has l−j fields before these starts, the mismatch was at c=r−j, and the child's own first field is at relative depth one. All the named applications coexist and are strictly inside the print. None of the projections used to obtain this chain were chosen for a particular value of a. Nor does a new print or a new extension have to be chosen. The old pair and no-crossing argument applies down the length of the chain.

For each such a let T(k,a) be the fresh-U word in the mixed path just after E on that paid root, where 1≤k≤j. The common extension retains that whole word at the corresponding field position at layer k+c−1. For a fixed U site z, call an index a frequent for z if z occurs in T(k,a) for **more than B distinct k**. Count membership once for a given k, not once per letter. Recurrence among root words after the continuation may give a larger set. Use the pre-continuation version throughout.

Write W=2nB and Nmax=2n³. By [depthAllowance](../../../lean/hourly/20261227-0423/central/Depths.md),

    Nmax + p + q + nB(Nmax+p) < 8(b−W),    W<b.

Take the interval of paid indices t−W,…,t, contained in [2,t] since t≥j+b. For each of the at most n sites delete from this interval the first B and last B of **its own** frequent indices, using the original sets, deleting everything for it if it has ≤2B. At most 2nB different integers have been deleted. Fix an undeleted index a*. For any z frequent at a*, this very z is frequent at B strictly earlier and at B strictly later indices within this one interval. This is the only pigeonhole argument. No common choice of layers at different depths is needed.

Now apply the live walk to a* itself. This is why the stationary charge theorem for **every** a≥2 matters. The top-level R on this application at E is inherited through a direct u_j host exactly as for the last application, with its path of length 1+8(a*−1). All sites selected during the walk therefore feed this particular root. The upper height bound is unchanged because the path ends no later than H. Replace b by b−W in the walk bound, since a*≥j+b−W. The same potential contradiction rules out an acyclic or nonpositive graph on the sites frequent at a*. The same p=9 window argument uses floor((8(b−W)−9−q)/8)>nB. The choice of a* was made before any stream, policy or starting route. All the necessary tests therefore hold on one set of sites, each with a common central depth and the extra two-sided exposure above.

Each of these sites reaches at least **(2B+1)(B+1)>2^n** distinct marked whole field roots in the one extension. For odd n use 2B²=2^n and for even n use B²=2^n. Positions differ either by their layer (disjoint printed children) or by field depth within a child. This is not a Cartesian product assertion. It does not force the same layers to work at different depths or for different sites. Nor does it force all 17 windows to be on different sites. The conclusion is conditional on the original placement hypotheses. It is an obstruction to an explanation using only one physical output depth or only repeated letters at one field.

[Depths.lean](../../../lean/hourly/20261227-0423/central/Depths.md) checks the margin, in-range inequality, flattened-list bound and missing index. For escapes and absent take a list of the possible U numbers, the cost 2B and the offsets t−a of the deleted first/last entries. The ranking interpretation, route and placement are ordinary. The first Lean run lacked the extra product inequality and used a tactic unavailable here. The corrected input passes.

## Order of the choices

For the specific [referee question](../maskcheck/report.md) about the words, “mixed path” means the fixed prefix of horizontal blocks to u_k followed by the fixed vertical blocks G_k and E, all chosen with the comparison, before considering the graph. Every step is a chosen contraction at a syntax path. A route is just a traversal of one of the resulting **already evaluated** words and a response is a choice inside a different already evaluated word. Neither operation performs or chooses any term reduction. In particular do the following in order.

1. Choose the visible witness and the original scripts, their residual squares, j, c, E, its comparison with D(j,c), and the fixed continuation on the last masked exterior.
2. Run the finite mixed paths on the fresh U labeling. Read T(k,a) at every named application. Construct the one simultaneous extension from the already chosen squares, keeping all those positions together. No stream appears in this step.
3. Compute frequent indices on those words, delete the endpoint sets and take, for example, the **least** remaining a*. Keep the same set of frequent sites at that a*.
4. Only now fix an arbitrary stream and a response policy. At the paid R for a*, choose a route in the previously computed actual labeled host, and then traverse the already fixed word tables. Factorizations and predecessor choices can vary without changing a single T(k,a). In particular all words used in the filter are common to every response policy and every period under discussion.

This discharges the quantifier-order condition for the stated conditional conclusion. Existence of the underlying v2 comparison and the literal masked assembly retain their original hypotheses.
