# Which direction of reduction is required?

29 December 2026 · [Result](display.md) · [Review](../../reviews/moves28/display.md)

## Two different arguments

Set y = Ω I (I I). Choose b = I and d = I I. Both y →* Ω I b and y →* Ω I d hold. The first contracts I I, and the second takes no steps. But b does not reduce to d since I is normal. The [first audit](../../results/moves28/display/Display-archive.json) includes `cascade-red.src` and its strict transcript. This counterexample uses an endpoint of the required shape on both sides.

The selected argument of y is I I. It reduces to both b and d. The example refutes replacing the selected argument by an arbitrary argument reached after reductions under the spine. It does not refute the head-path statement or show that an actual candidate lacks a basis.

## Where the proof stops

A solution of the [anchor equation](nest.md) has a β equation for a list. A weak-head calculation of its representative fixes the selected last argument w. At most we can infer equality modulo β with the expected list from this information. For the argument here we need a list **reducing to w**, with its three fields still covered. Reducing w further to a common reduct with that list might enlarge the endpoint beyond the amount available for descent.

There are two distinct finiteness statements. A given y has finitely many possible early packet labels before stabilization. After a late contact the right source may change. The proof uses a single finite menu for all such sources, including the ones reached by following a printed parameter. Applying the first statement separately at infinitely many sources does not produce that menu.

The two-probe calls in the self-call example contribute no early labels. Their inclusion does not require the closure set to be finite. Even there the literal weak-head return is a hypothesis. The example J J satisfies it by construction.

## Remaining question

Can a packet label first appear after passing through an arbitrary predecessor of a list, without being charged to a previous finite menu? A useful positive bound must explain how the label is found at the original contact or otherwise justify termination. A comparison only after enlarging that contact needs a new measure.
