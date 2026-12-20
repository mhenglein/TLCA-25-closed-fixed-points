# Minimal open solutions and replay weights

20 December 2026 · [#149 claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7879348100) · base `2bc131d9373a716dadbb27160c5318b5f3fa0674`.

Ordinary proof draft for independent review. This develops the lead's unary replay idea in §4 of the local universal draft (lines 141–174 at this reading, SHA-256 `434b3db85649e520c1da2de00f877ce84e140a5cab2d53755f956bed75d3ff2d`). The proof below restates the rules. It does not require that draft to be installed. Use [pure β](../research/problem.md) under binders, up to α, with no η or normalization hypothesis. [Q001](../research/questions/Q001.md) remains open.

## Result

Suppose the closed operator F has finitely many closed fixed classes. For **each** such class C there is a finite term T with free parameters, possibly none, such that

* F T =β T as an **open** equation, and every closed filling of T belongs to C.
* For every finite β-join of T and F T the allowable nonnegative replay weights on the original positions of T are **exactly** the following. Put zero on every node except free parameter occurrences. Choose one arbitrary nonnegative integer per parameter and use the same integer at all its occurrences.
* For each such join there is an integer combination of the constraint rows that vanishes on **every individual** parameter position and is strictly positive on every other position.

One T works for all joins and all closed β-equivalent spellings of F. This changes the object minimized in the closed size estimate. It does not strengthen that estimate for the same closed representative. T need not be closed, and there is no claim that we can compute the minimum.

## Choosing the open term

Call a term eligible if it satisfies the open equation and at least one closed filling belongs to C. A closed representative exists. All closed fillings of any eligible term belong to C. Indeed, fix all but one parameter and abstract the remaining one. This gives a closed map H into the fixed classes. By [A073](../formal/FrontierResearch/Flexible.lean#L137-L164) there is a closed Z such that if H Z is fixed, every fixed output of H equals H Z. This compares any two fillings differing in one coordinate via Z. Change one coordinate at a time. This direction requires no rule inferring open equality from closed instances.

First minimize the number of syntax nodes among eligible T, counting one per application, binder or variable. Among ties minimize the number of bound variable occurrences. Among remaining ties maximize the number of distinct free parameters, bounded by the node count.

## A join and its matrix

Fix any join T →* R ←* F T. Both paths can have steps under binders. Give the nodes of both initial copies of T identical nonnegative integer weights w. Put zero elsewhere. Weight k wraps a translated subtree U in pᵏ U, for a single fresh free p, with exponent denoting iteration. Replay both paths at the original constructors, below any wrappers. At a contraction (λx.M) N do the following.

1. Require the current weight on the operator binder to vanish. This is one matrix row.
2. Substitute for x, adding the label of each substituted occurrence at the root of its own incoming copy of N. The internal labels of that copy travel unchanged. An erased N contributes nothing.
3. Add the weight of the whole contracted application to the new root. Keep all unaffected labels.

All weights so computed are linear forms in the initial w. For each position of R add a row for the difference between its final labels. Denote the matrix by A. These instructions compute formal labels even before solving the binder constraints.

For nonnegative integer w the equation A w = 0 is necessary and sufficient for this literal replay with identical translated endpoints. A wrapper over an operator binder blocks that contraction. Otherwise capture-avoiding substitution gives exactly the additions above, also for a body consisting of x alone. Since p is fresh, strips of p applications can be read uniquely at every original endpoint position. No reduction at a new application of p is required. In particular, with Tʷ the initial translation,

    F Tʷ(p) =β Tʷ(p)        openly,           Tʷ(I) =β T.

This works with the old parameters still free. A filling at I witnesses eligibility of Tʷ. Now put p = λz.q with q fresh. Reduce the wrappers, yielding T' obtained by replacing all outermost positive sites by q. The new term is openly fixed. Every closed filling of T' is in C by the preceding argument for Tʷ, even if several different subtrees were discarded. The intermediate family restoring T at I matters. A plain simultaneous deletion would not give that restoration.

## The only remaining directions

If any positive site is a non-leaf, some outermost positive site is a non-leaf. Replacing all outermost positive sites by q strictly decreases size. With only leaves left, replacing any bound occurrences decreases the second measure without changing size. Thus only free leaves can carry positive weight.

Restrict the matrix to those free columns. No original free occurrence can become a binder, a contracted application or a substituted bound variable. It may disappear or be copied, but every surviving occurrence has exactly one free origin on each arm, since F is closed. Each row on these columns is zero or equates two occurrences of the same parameter. In particular a whole parameter's characteristic vector lies in the kernel.

For each parameter connect the two origins of each of its endpoint occurrences, retaining isolated vertices. If its graph is disconnected, put weight one on a single component and zero elsewhere. All rows vanish, so replacement by q gives an eligible term with one more distinct parameter and the same first two measures. This contradicts the last tie-break. Consequently each graph is connected, including the case of a single vertex. This proves the exact description of all allowable weights. The argument checks every join separately.

## Dual certificate

Let B denote the non-parameter columns and D the free columns. Project B orthogonally onto the complement of the span of D. If B is empty, take the zero row combination. Otherwise suppose zero lies in the convex hull of the projected columns. The projection is rational by choosing a rational basis of the span. Taking a minimal support gives affinely independent columns and rational convex coefficients. Thus B u + D v = 0 for rational u ≥ 0 nonzero and rational v without sign restrictions. **Add an arbitrary common offset within each parameter's occurrences** to make v nonnegative. This is legal because the corresponding whole-parameter indicator is in the kernel. Clearing denominators contradicts the preceding result.

Hence the closest point to zero of the projected convex hull is nonzero. Its dot product with each projected column is at least its squared length by taking the derivative along the segment to that column. Approximate it by a rational vector **inside the orthogonal complement**, then clear denominators. This yields the claimed integer row combination. For a particular join this certificate and the connectivity graphs can be checked by finite arithmetic.

## Sharpness and a test against overclaiming

For n ≥ 1 and any self-map σ of the indices 1,…,n let

    P(x) = λs.s x₁ … xₙ,       πⱼ = λz₁ … zₙ.zⱼ,
    Fσ = λt.P(t π_{σ(1)}, …, t π_{σ(n)}).

Use one free variable per undirected component of i — σ(i) for the entries of T = P(x). Reduce only the right arm by opening Fσ and projecting each selected entry. This gives T literally. Wrapper weights on the initial binder, receiver s and all but the last spine application must vanish because those operators are used at a contraction. If the last application has weight c and the entry weights are aᵢ, the endpoint conditions are

    aᵢ = c + a_{σ(i)}.

Any cycle gives c = 0, and the remaining weights are exactly constant per component. This join thus has the stated rigidity. Nevertheless **every** Fσ has infinitely many fixed classes. Take all entries equal to the same closed term and project any coordinate to recover it. In fact every solution is equal to a tuple because Fσ returns one, and projection of the equation forces its coordinates to agree along σ. A proposed finite counterexample with this exact behaviour on tuples would already fail, regardless of its other inputs. The control illustrates the limitation of rigidity at a particular join.

For a split control, use one name for all components with σ the identity and n ≥ 2. The individual field weights are independent, exactly as predicted before the final tie-break. For the opposite boundary, F = λx.I and T = I have no parameters. With an empty left path and a single outer contraction on the right, both weights must be zero.

[Independent check](../experiments/open-min-dec20/check.py) with Python 3.12, no imports from the lead's code. Run from the repository root.

```sh
python3.12 -B experiments/open-min-dec20/check.py
```

It performs actual wrapped contractions for all 288 functions at arities one through four. For the single-name tuples the formula agreed for all 269,328 binary decorations (914 accepted). Another 576 nonbinary decorations on the component-labelled tuples succeeded. No Lean check of the theorem is claimed.

**Next question.** Can one force two different minimal templates to have a common closed instance using finiteness of the full set? Even a β-equal pair of fillings would contradict the choice of different classes. Neither nonnegative replay nor connectivity alone supplies such a pair.
