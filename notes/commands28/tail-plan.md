# Can feedback lose a class at just one exceptional input?

28 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8145657473) · [Earlier lift](universal.md)

## Why try it

In the earlier lift the first equation holds independently of the second, so no old fixed class can be removed. Give its first coordinate access to the second. Try to prove that even then all old classes survive. A genuine counterexample would require a fixed class of the special row without any lift. To change the count for the full problem we would still have to prove how many classes are retained, across all closed terms.

## Test and route

For H X = ⟨V (R X) (L X), C(H,X)⟩ use the common C021 marker k for all fixed frames, with full kernel. At a proposed class z of the row V k, use z at all inputs or choose a closed s such that s k = z. Solve w = C(H,⟨s w,w⟩). If V w (s w) = s w at any such w, the full pair is fixed and hence w = k. A circular proof would assume this value before establishing that the first component is correct.

Try the contrary. The one forbidden input is a fixed frame. For every other input in this family the literal classifier packet is off the list. Reuse the two-sided decrease for distinct tags, this time with an expression depending on w in the first coordinate as well. Falsify first with a constant section, then with the identity, where w occurs twice. Finally let the tag itself be an arbitrary closed term, which may have no normal form. Check that the argument works also when a pending tag reduces before being consumed. If it does, a single closed program should inject all closed β-classes into the failing parameters, simultaneously for every missed section. Look separately at how such sets of failing parameters for different sections can intersect.

Do not infer a failed lift merely from a failed attempt to solve the two equations separately. Resolve, freeze at a circular step, or stop after five distinct inconclusive variants.

## Further falsifiers

If the injection succeeds, check that its parameters cannot already be iterates of H. First try to build a predecessor using the tail equation, then use the exact kernel and cancellation to test all possible meetings between forward paths. Even an infinite collection of disjoint forward paths gives no fixed points by itself.

[Second question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8146737649). For any solution truly lost, seek a necessary condition that does not assume finiteness. Test first a reading of a frame that yields a normal result. Change both inputs to a frame on which the reading differs. Can a changed input be copied under a lambda, or consume an outside argument? If changing a frame must leave a reduct of an arbitrary inert term forever, use it to force survival of the old class whenever one such term can still be avoided. Then test recurrence using a large rigid atom and exact subterm generation using a generator whose every reduct still generates every term. The remaining goal would be to settle the case where no such term can be avoided.
