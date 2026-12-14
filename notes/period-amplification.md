# Preserving fixed classes and amplifying proper periods

14 December 2026 · [A116](../research/approaches/A116.md) · [Plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7698212133) · [Lean theorem](../formal/FrontierResearch/PeriodAmplification/Main.lean#L83) · [Review](../reviews/A116.md)

## 1. The result

There are closed U and k with the following properties simultaneously for every closed F. Write H = U F, use ordinary Church pairs with projections L,R, and work modulo β on all closed terms.

* H is injective and misses I. Its fixed classes are exactly the pairs ⟨A,k⟩ with F A = A, without identifications between different A.
* For every m > 1 and every A, an H-cycle of **least period m** passes over A under L if and only if Fᵐ A = A and F A ≠ A.
* Whenever the condition holds there is a **closed** Z such that L(Z x) = A, Hᵐ(Z x) = Z x and for arbitrary closed labels x,y and 0 ≤ i,j < m,

      Hⁱ(Z x) = Hʲ(Z y)    iff    i = j and x = y.                        (1)

Thus a proper period d of F gives infinitely many disjoint H-cycles of each exact length divisible by d. These are the only proper lengths. We do not assert that Z enumerates all lifts.

This strengthens the reduction to [injective operators](../research/claims/C010.md) for the fixed-count question. The same encoding of points works at every F, and the theorem has no external partition hypothesis. C010 keeps the whole periodic part up to isomorphism. Here we deliberately multiply proper cycles. The [original question](../research/problem.md) remains open.

## 2. The one block

For closed t let D(t) say both

    R t is periodic for L t,
    L ((L t)(R t)) = L (R t).

Use a single classifier C identifying all of D, and elsewhere comparing by β. The [list with one block](../formal/FrontierResearch/PeriodAmplification/Book.lean) has a positive search for the period with the operator read from t. This is just a positive integer and a finite β-certificate. The other equation is also searchable. The test is saturated, and ⟨I,I⟩ supplies a member. Use the [A105 menu](../formal/FrontierResearch/JointImages/Block.lean) with every endpoint satisfying the test. Let k be the common answer. The [literal list proof](../research/claims/C021.md) will be needed as well as the kernel.

Use the closed [uniform lift](../formal/FrontierResearch/Injective.lean#L143), so that

    H X = ⟨F (L X), C ⟨H,X⟩⟩.

The first component intertwines H and F on every input. In particular

    D(⟨H,X⟩)   iff   X is H-periodic and F fixes L X.                      (2)

If H X = H Y then the classifier gives X = Y or both X,Y periodic. In the latter case cancel one step using any common positive multiple of the two periods. I cannot be a pair, by confluence and the shape of every reduct of a pair.

Suppose X is H-periodic and A = L X is F-fixed. Then H X = ⟨A,k⟩. The same reasoning applied at H X gives H² X = ⟨A,k⟩, so X is fixed. Thus every H-fixed point has the required form. Conversely a fixed A lifts by solving

    b = C ⟨H,⟨A,b⟩⟩

with a fixed point combinator. The pair ⟨A,b⟩ is H-fixed and hence b = k. [Base](../formal/FrontierResearch/PeriodAmplification/Base.lean) proves the bijection on quotients. It also follows that a proper H-cycle of length m projects to an F-point returning at m and not fixed.

## 3. Lifting a nonfixed return

Let m = n+1 and Fᵐ A = A with F A ≠ A. None of the Fⁱ A is fixed. If one were fixed, continue to a multiple of m to obtain F A = A.

For any label x use a cyclic stream of m packets. The packet at phase zero contains Fⁿ A and a marked copy of x. At phase i+1 for 0 ≤ i < n it contains Fⁱ A and a blank marker. The stream follows **decreasing** phases, with the predecessor of zero equal to n. Each stream term is a pair of its packet and its tail. Concretely set

    S₀(x) = ⟨⟨Fⁿ A,⟨e₁,x⟩⟩, Sₙ(x)⟩,
    Sᵢ₊₁(x) = ⟨⟨Fⁱ A,⟨e₀,e₀⟩⟩, Sᵢ(x)⟩,

where e₀ = I and e₁ = λx.x x. Substitute the n finite steps into the first equation and use a fixed point combinator. This is a closed construction in x. Among phases 0 through n, equality of two streams forces equal phases and labels. Strip tails until one head is marked. Both must then be marked by separation of e₀ and e₁, and projection gives equality of the labels. The [stream proof](../formal/FrontierResearch/PeriodAmplification/Packets.lean) also works for nonnormal labels.

Write a(s) = L(L s). Let J be the literal abstraction obtained by the first contraction of C on a given argument. Form the terms

    W = λw s.⟨a(s), J(⟨H,w w (R s)⟩)⟩,
    Y(s) = W W s.

The expression under the binders uses the actual classifier template with the indicated argument inserted. After the two head contractions Y(s) gives exactly the displayed pair with Y(R s) inside. In particular

    H (Y(Sᵢ(x))) = Y(Sᵢ₊₁(x)),

including wrap from n to zero. The first projections agree by the packet equations and Fᵐ A = A. The second components agree since the new tail gives the old stream.

### Why the full period survives

Consider comparisons of Y(s),Y(t) where s,t equal streams with different phases or inequivalent labels. Allow arbitrary convertible representatives. Taking both tails preserves this condition because the predecessor permutes the phases. Choose a common reduct of minimum size over such comparisons, if any exist.

Pending contractions keep a reduct of the entire stream as the final argument. Two pending stops would already equate the streams, and a pending application cannot be an exposed pair. By [exact head factorization](../formal/FrontierResearch/PeriodAmplification/Cell.lean), both exposed pairs therefore reduce to this **same** common reduct.

The second components yield a smaller comparison between the J outputs on ⟨H,Y(R s)⟩ and ⟨H,Y(R t)⟩. The two arguments differ literally, since their stream arguments differ even up to β. The first cannot meet a listed endpoint. By (2) this would require F to fix a(R s). Thus the first edge leaving it in the extracted path is a direct join to the second argument. Projecting the second coordinates yields a strictly smaller common reduct of Y(R s),Y(R t), contradicting minimality.

The [resulting labeled cycle](../formal/FrontierResearch/PeriodAmplification/Cycle.lean) starts above Fⁿ A. Apply H once to start above A. Injectivity of H preserves (1) across this shift. The proof uses only the given positive return time at A. No test for its minimality occurs.

## 4. Consequences and limits

For m > 0 either every F-point returning at m is fixed or Hᵐ has countably infinitely many fixed classes. In the first case Hᵐ fixes exactly what H fixes. Thus taking powers of **this** H can never turn a unique fixed class into a finite count above one. For example a swap on a Church pair gives a nonfixed return at two, hence at four, and the construction gives full four-cycles even above that same pair. A constant gives no proper cycle at all.

Here are two ordinary consequences of the proof.

* If two output operators H and H′ of the transformation are inequivalent, their images meet exactly in their common fixed classes. Indeed equality H X = H′ Y cannot compare the two classifier inputs directly, since that would equate their first coordinates. By (2) and §2 both X and Y are fixed, so they equal that common output. Conversely every common fixed point belongs to both images. The statement assumes distinct **output** operators.
* At fixed F,m the construction even separates the labeled cycles over distinct starting A and B, including two phases of the same shorter projected cycle. Compare the two streams of §3 with their respective bases. Markers still align phases. If the streams agree, equality of the first packet values at that phase gives Fⁱ A = Fⁱ B for 0 ≤ i < m. Apply F another m−i times to obtain A = B. Thus the same tail descent applies when the two bases differ.

The next case is a proper cycle **over a fixed projection**. Deleting the periodicity check in (2) would only make the collapse stronger. Restricting it to fixed points of H retains the fixed-class proof, but now excluding a first join to a listed endpoint would already require proving the proposed cycle is proper. The stream markers alone do not justify this inference. Can one build a closed operator with one fixed class and a nonempty finite set of proper two-cycles? Its square would give a finite count above one by [A010](../research/approaches/A010.md). No such example is established here.
