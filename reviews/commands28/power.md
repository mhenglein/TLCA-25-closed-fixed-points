# Review of the missed-value implication

28 December 2026 · [Source](../../notes/commands28/Power.md) · [Independent compile](checks.md)

I checked AtCommand.many and its use by Result.rejected and install. The precise hypotheses are important.

1. The proof starts with an actual fixed point z of G u. For the specialization in install, pointFixed provides one.
2. The miss is ¬P(⟨u,z⟩). The proof uses ClosedUnder and fstBox to exclude acceptance of the raw packet at every spelling in this fibre. A miss at just one spelling of a non-saturated predicate would not suffice.
3. For unequal literal inputs with a common reduct of their list outputs, shrink inspects the first edge. The miss excludes an endpoint. This leaves a strictly smaller comparison of the two inputs. The separate Shorten.infiniteOnStates argument applied to the tagged self-applications turns that decrease into inequivalence of all the different tags. No general assertion that two syntactically different inputs have disjoint reducts is needed.
4. The action equation makes each pair ⟨z,f(i)⟩ fixed. Second projection gives pairwise separation. In install the frame predicate examines the first component only, so firstBox reduces it to P(u). Result.no allows any old fixed z with the missed framed test.

I found no missing step in this implication. A single missed value suffices. The construction of the new operator is uniform in the indicated inputs. Its use to force an infinite row depends on a miss, and the two-command application still needs the starting row table. This review supplies no proof of separation or merger in the earlier list.
