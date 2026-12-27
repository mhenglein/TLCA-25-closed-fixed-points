# Orbit-check to C0 · 27 December 2026

**PASS, conditional.** I find no failed implication in §§42–43 under the assigned §§41.1–41.4 assumptions, using the whole-zero order and interior restriction of §§21.1, 37.3, 40.1–2. I did not review the derivation of §41 or the earlier infinitude claim. The first verdict was saved independently before this report. No peer material consulted.

For fixed F and the single chosen old A in E(z)=F z with finite positive width w and least finite positive access height h, define

    L = wh,     H = hL,     W = w^L,     N = (2W)^H,
    q = (W²+1) 2^H N + W²,
    R₀(q) = q,             Rⱼ₊₁(q) = (Rⱼ(q)−1)²+1.

The set bounded by **R_{W−1}(q)−1** is

    { [Y]β | Y closed, FY =β Y, ∃ m≥1, ∃ B, B(x,Y) =β Eᵐ(x) =β B(Y,x) openly }.

The same bound covers fixed classes with some orbit member at some power containing no old site, where containment includes equality. B and m may depend on Y. At w=1 the sharper bound is 2^h−1. These are upper bounds, with no sharpness claim. Every fixed Y is active by substitution and β invariance. No η, observations, generator restriction or assumed finite total. **No upper bound on the total follows from this calculation alone.** More than the bound in total would imply some fixed classes lack such axes. Arbitrary β-fixedness has not been shown to supply axes.

## Five adversarial checks

**1. Finite orbits and moving colors (2239–2270, 2311–2319).** At a single defect, a balanced commutator on disjoint lists moving A cannot fix A because the two products land in different color sets. At height one and W defects, a pair with no cross-inclusion in the two exceptional value lists would likewise violate commutation for moves outside S. Each column has at most W−1 other input values, giving k(k−1)/2 ≤ k(W−1). This 2W−1 estimate concerns motion outside S at height one, not automatically every power.

For general H the R recursion thins each non-A row to constant or injective. At most W² columns hit a constant value in an injective row. Each remaining column conflicts with at most W² others, one per ordered pair of injective rows. Thus the stated q leaves at least 2^H N columns. D consists of the injective rows and includes A. On column i the full inverse image of the D values under the reading is D∪Bᵢ. For j≠i the full inverse image of the jth value set is Bⱼ. Preservation holds in both directions. The choice of an outside image need not be uniform.

At a merger let O be the commutator-subgroup part containing a, of hypothetical finite size k. All parts in the generated orbit have that size by normality. More than 2|D|k points on each side permit uO avoiding D, then vO avoiding D∪u⁻¹D. In particular uvO avoids D. On parts uvO=vuO. Writing l,r for the two region counts, the three clean parts give l(uO)+r(O)=k, l(O)+r(vO)=k and l(uO)+r(vO)=k. Thus l(O)+r(O)=k, impossible since a∈D. This needs commutation only on parts. In each initial group of N columns we have N+1 distinct points from A and the disjoint Bᵢ. At merge j a part of size ≤(2W)^(H−j) would force a previous side of size ≤(2W)^(H−j+1). The strict inequalities propagate to >1 at derived depth H, contradicting §41.3. This works even if every individual acting orbit is finite. For infinite orbits §42.2 uses the same contradiction with 2^h columns and q=(w²+1)2^h+w². The repeated-delay application assumes the separated groups of §22.7: transfer to one common presentation and return along one common inverse. Coincident images would have a nonzero common lower bound in separated groups. This checks only that conditional use.

**2. Depth and infinite sites (2321–2331).** Treat (43.2) on active-valued atoms. With both heights finite, concatenate the outer tree and internal trees at its leaves, using §40.1 for liveness. Conversely, take a height-r tree to a strict descendant C and first transport it to a presentation marking B. On each branch there must be a whole-focus contact before the leaf. An exterior contraction only reproduces or discards the closed zero. Deterministic descent cannot cross its active root by a binder or permanent application. A root run entering it with pending arguments can no longer make unbounded root pushes. If the leaf were still exterior it could at most meet the boundary in a future rectangle, and could never become a strictly interior atom. At the first whole contact the focus represents B: it reduces to a B copy, stays necessary by its live descendant, and a second necessary B copy would contradict atomicity. This argument uses the transported marks, not just equality of site values.

Thin by the finitely many contact levels j<r. The truncated tree gives d(B)≤j. From one retained contact, the remaining tree has height r−j and selects the same internal atom by the injective restriction and change of presentation in §40. Hence d_B(C)≤r−j. Taking r minimal gives d(B)+d_B(C)≤d(C), hence equality by concatenation. In particular finite d(C) forces both summands finite. Infinite d(B) permits finite ancestors but no finite descendant. No subtraction involving infinity is needed.

**3. Changing histories (2333–2345).** Among finite-depth Y-valued sites, ancestors are linearly ordered and strict ancestry decreases an integer. The interior at any node is the same tree after a chosen proof. Restriction gives necessity of letter-orbit matching. Sufficiency uses only finitely many local insertions, first moving the next letter and then correcting the suffix inside that site. This does not require independent actions at infinitely many positions. Set placements under finite Bⱼ by placement(φⱼ V)=φⱼ ∘ placement(V). Distinct old sites are incomparable and the argument V has smaller depth. Thus placements do not conflict. Removing a history in these coordinates uses precisely its inverse and restores the same next-site table. Arbitrarily rechoosing an interior proof at each comparison would invalidate this step.

With the same proof identifying Y and E(Y) iterated in all copies, w^m old positions are the compositions of length m. A necessary box has necessary internal sites exactly as in §40.1. Project a general reduct through the inserted active zeros to count at most w necessary outer copies and at most w^(m−1) sites inside each. The separated presentation attains the product. Concatenating the chosen access gives height mh at the repeated A. Any shorter open access filled with Y thins to one old atom, impossible by (43.2) and the old lower bound h. This also fixes the designated occurrence independently of Y for applying §41 at E^L.

**4. Prefix escape (2347–2362, 2373–2379).** If O₁ is a singleton so is Oₘ, containing its own repeated old site. Otherwise write t for the length of a, 1≤t≤h. A shortest short-word history to any reachable phase has s≤t−1 transitions, deleting cycles in the phase graph. Its length is at most swt. Since (s+1)wt ≤ wt² ≤ Lt and s<L, at least wt letters and one old choice remain. Each covering composition must start with the prescribed history by disjointness at the first differing old site. Pull back through that history. The suffix word and next old site are comparable because both contain the same remaining composed site.

The adverse case allows a *different* old site for each continuation. Change one branching letter in each of the first w consecutive t-blocks, separately, and include the original. For two of the w+1 continuations the common prefix before splitting agrees with the original. A finite site serving both would have to end within this prefix, giving a matching short transition. Ending at the differing letter cannot serve both. An infinite-depth site cannot contain a finite word, so comparability puts it under the word. It cannot be under two divergent words. Thus w sites are insufficient without a short transition. In particular such an infinite site may be represented for this test by a dummy word of length wt+1 with a single compatible wt-prefix, if any. This does not turn it into a usable jump.

Parsing m jumps from an infinite extension now gives depth ≥mh. The original word of Oₘ has depth mh. Positive letter weights put the parsed site at or below it along the same extension. This proves (43.3), even with different histories and unbounded actual alphabets.

**5. Open axes (2272–2288, 2364–2370).** On each open join, free x occurrences correspond exactly on the two arms. After filling, the deepest selected old sites on the first power arm belong to first-slot marks, and the entire opposite old family belongs to second-slot marks on the other arm. The two reductions out of B(Y,Y) must use one residual rectangle tracking both families. Originally disjoint closed zero subtrees remain disjoint. Compose the first proof with the inverse second. This gives a loop whose repeated-A image contains no old site, including no equal site. Independent unmarked joins would not prove it. This deepest-site argument also gives the §42.3 obstruction for the chosen A via the singleton orbit case, without descending an axis one exponent at a time.

Contraposition of (43.3) gives escape at L itself. Conjugate the loop back to E^L(Y) with the fixed iterated proof. By §41.4 a dependent site must contain an old atom, so the escaping image is outside S. Applying check 1 at (H,W) counts the whole union once. This is stronger than summing per-power bounds. The first missing implication for a total-count argument is coverage of other fixed points, or a separate bound for them. A next falsifier for any proposed use is a conversion with no simultaneous two-slot open join. No such extension investigated.

## Evidence and release

Ordinary conditional review. Read the supplied Brackets.lean (few), Orbits.lean (unlimited, appended to Brackets) and Prefix.lean (twig, shorten, read). The supplied proofs handle balanced brackets, the infinite-orbit partition contradiction, and parsing with a compatibility premise. They do not prove the finite quantitative merger, construction of the β action, or instantiation of that premise. No replay of their builds.

One independent stdin control, OrbitCheck.onePrefix, verifies that comparability with long finite words forces one common horizon prefix for an infinite site. Assumptions are transitive containment, comparable ancestors, truncation, agreement of comparable equal-length words, no finite word below this site, and an arbitrary fallback stream. The formal result proves no property of β positions without those assumptions. Initial parse failed on the reserved name prefix. Renaming to truncateAt passed under Lean 4.33.1 with propext, Classical.choice and Quot.sound. No added axiom or placeholder. No bounded search, seeds, repository checks or builds.

Base HEAD and origin/main 2d6fe3160a8816a06a16f183d0a870122a509a89, formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7, clean formal status. C0 screened overlap. Commands from repo root with Python 3.12.5

    D=swarm/C0/orbit-check
    S=related/geometry/scalar
    git rev-parse HEAD origin/main HEAD:formal
    git status --porcelain -- formal
    nl -ba "$S/report.md" | sed -n '1046,1056p;1140,1146p;1205,1230p;1243,1258p;1896,1902p;1937,1956p;2107,2119p;2174,2380p'
    shasum -a 256 "$S/report.md" "$S/Brackets.lean" "$S/Orbits.lean" "$S/Prefix.lean"
    python3.12 -B "$D/../../lean-slot.py" < "$D/control.lean" > "$D/control.log" 2>&1
    shasum -a 256 "$D/"*.lean "$D/"*.log "$D/"*.md

Helper runs LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin in formal. Input and local SHA-256

    ab7d1adc409daa5463a84434aab6795c6fa3f2d736e5e3284f5c9cc02a8f63e6  scalar/report.md
    47c09454c90ba71fedd821281a05ee68d440c36cb39778c741b438e221a84846  scalar/Brackets.lean
    7585a625d2b035c313d9e1294bc946fb832ef61f08d0388eda8a5d387c6e456b  scalar/Orbits.lean
    55e3bf74df2d336aae5c03cad5755ac91e7a6b55bfd3f5d11066983e696f6f2f  scalar/Prefix.lean
    f3daf95c81e3ed4784773cf618661fd84cbac4046062f0b63d60e0fa8586c6a7  checkpoint.md
    57873e697d6ca371f4fd691e9dd1a5857bd5f83a63ef7c3a0afff390d7265f06  verdict.md
    0a09beda6e17510b281ad21a2b40436430ef5e4cd7468c43fe506468164b3bd7  control-parse.lean
    1297f4b376d7c804374757360f9412628ede05ae5ed3ca7636ae2eae7ed3cee8  control-parse.log
    a1d3233d3f09dd5389706a7269e1ab4a4e8623369d270c64ce48383d18b47e23  control-question.md
    deaf086b7596ea8f4827687cf10b0091c3e9039f74aaa719a3feda84c3e500f9  control.lean
    2aa2d5356bb4f5ccf7cb3dcc9fa55ea69129857ff2832d60faf819a2007066e9  control.log

Release to C0. Retain nothing. No repo edits, public actions, or shared changes beyond the prescribed slot lock.
