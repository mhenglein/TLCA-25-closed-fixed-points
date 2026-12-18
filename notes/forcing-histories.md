# Can varying the maps force a return?

18 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7848032025) · [Tree test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7848268634) · [Decision problem](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7848312846) · [Review and checks](../reviews/forcing-histories.md)

For every n ≥ 2 choose n distinct closed classes A. **Any computable sequence** of closed maps fixing A pointwise leaves infinitely many other classes in the intersection of the images of its successive products. This holds for every such A. For a suitable coding of the anchors and two constructed maps, however, a **noncomputable** binary word gives exactly the encoded list. The change is sharp. A recursive binary tree with nodes at all levels and no computable path also gives exactly A by intersecting the unions of images at its finite levels. Every finite truncation contains a closed injection of all closed β-classes outside A.

For any single closed H fixing these constructed anchors, some complete orbit misses even one entire finite level. In general, finding **any** such level requires the halting oracle and finding the **first** requires the second jump. The lower bounds hold already on idempotents. If a finite count above one occurs, they also hold for operators with the **same prescribed exhaustive list** obtained by adding one common field to the original fixed points.

Section 5 tests **only fixed inputs**. At just the second level the test for all of them ranges from automatic to Π⁰₂-complete, depending on the original count. This distinction is lost on complete orbits.

All arguments use finite untyped terms, pure β and arbitrary closed inputs, including divergent ones. These are ordinary proofs. The [original problem](../research/problem.md) remains **open**. A tree intersection is not one fixed-point equation.

## 1. A sequence of observers

Let A be a finite list of pairwise distinct β-classes with at least two entries. Let G₀,G₁,… be any computable sequence of closed terms, each fixing every member of A. Use composition, the first letter outermost. There are computably given closed terms Tⱼ satisfying

    Tⱼ = λp.Gⱼ(Tⱼ₊₁ p),                                                   (1)
    L(Tₘ u) = R(Tₙ v),   L a = a,   R b = b,   a ≠ b in A    ⇒    u = v.    (2)

Here computability is after the finite choices in [Binder return §1](binder-return.md#1-separating-two-classes). In its [history proof](binder-return.md#3-a-single-family-of-complete-histories) simply use (1) for the ordinary reply at j. Replace F^(j−m) by Gₘ ⋯ Gⱼ₋₁ and similarly at n. Both products fix the designated anchors, including for an empty product. At a least permanent wait, (2) with unequal labels would still yield the two open equations by marking the waiting operator. The same reply calculation is impossible. This proves both assertions.

Thus the intersection of the images of G₀ ⋯ Gⱼ₋₁ over all j contains the entire range of T₀. Each Tₘ is injective by (2) with identity observers. Each misses A by using identity against a constant at the alleged answer, taking a different anchor for the identity and a different label for the constant.

Even one observer chosen **from the text of the proposed exception** cannot uniformly exclude it. Suppose a program, on every spelling e, gives a closed Bₑ fixing two different a,b in A. If they vary with e, find two by positive proof search over A. Construct a spelling e denoting Bₑ d by the [recursion theorem on names](equivariant-numberings.md#1-setting). In this construction d waits to see a proof of equality of e with some member of A, then returns a different one of a,b. This is a total prescription of syntax for d from e and a total computation of the text Bₑ d. A hit makes e equal to the other answer. Hence e is outside A and in the image chosen at its own spelling. No invariance on the program index is needed.

## 2. A binary tree of images

Take two closed maps g₀,g₁ fixing A. Assume that a nonanchor output gᵢ x determines i and x uniquely among all such presentations. The inputs may fail to be recoverable at anchors. By induction, if an element outside A is in the image of a word of length n, that word and the final input are unique. Every intermediate value is outside A since anchors are fixed. Shorter words witnessing image membership must be prefixes of longer ones.

For a prefix-closed recursive binary tree S with words at every length put

    Dₙ = ⋃ { im(g_w) | w in S, |w| = n },            D = ⋂ₙ Dₙ.

The empty word acts by identity. These Dₙ decrease and are uniformly computably enumerable (c.e.) on spellings. If x in D is outside A, search separately at each length for a word, an input and a conversion to x. Uniqueness and consistency compute a path. Conversely each computable path supplies by §1 a closed injection into D outside A. The same dichotomy holds for a single infinite word by taking just its prefixes. Even for a noncomputable word, any actual off-anchor member would compute those prefixes by searching over **all** words. For finite truncations choose any word at the last level and extend by an arbitrary computable tail, dropping the tree condition on that tail.

Fix for the rest of the note a recursive tree with all nonempty words starting with 0, all words of length at least two starting with 00, and **no computable path**. For example after 00 use strings σ whose jth bit for j < |σ| differs from the jth program on j whenever it outputs a bit within |σ| steps. Use a standard effective numbering of partial programs. Each level only forbids one bit at any position, and the constraints persist under extension. A computable path would have a tail computing a binary function different from itself at its own index. Thus D = A, while every finite level still allows arbitrary closed parameters.

### The actual maps

Let P be **any** finite set of at least two distinct closed β-classes. Write ⟨x,y⟩ for Church pairs, L,R for the projections and Ω = (λx.x x)(λx.x x). Use disjoint injective tags B(i,X), E(e,y). For instance pair a distinguishing Church Boolean with the pair of a numeral and the operand. Here i is a bit, e a natural number. We will use the single classifier J with the following kernel on closed arguments.

* All B(i,X) with L X in P form one block, of common output k.
* For a uniformly c.e. β-closed predicate C(e,y), specified below, join E(e,y) to B(0,⟨y,Ω⟩) whenever C(e,y) holds.
* Use the least equivalence containing these links and β, with no closure under application required.

Indeed the first block can be enumerated using positive proofs against the finite list, linking everything to a chosen member. Use [C021](../research/claims/C021.md) with these and the second links, defaulting to a reflexive pair. All J values admit a binder, boxing the output if necessary. No two B classes are further identified since each E class touches at most one B class. Set

    A = { ⟨a,k⟩ | a ∈ P },           gᵢ X = ⟨L X,J(B(i,X))⟩.             (3)

Both maps fix A. If L X belongs to P they send X to the corresponding anchor. Otherwise the second field recovers i and X uniquely **as classes** by the kernel. This proves the assumption on nonanchor outputs. It is important that we do not assume injectivity at the anchors. Every gᵢ preserves the first projection, including on inputs that are not pairs. For y outside P the pair ⟨y,Ω⟩ is outside the two images by the second field, so prefixing a finite word to it gives exactly that decoding length.

## 3. What a single H must miss

Take any closed H fixing A. Write I(H) = ⋂ₘ im(Hᵐ). No coherence between different preimages is required. A complete orbit consists of a backward history x₀,x₁,… with H xᵢ₊₁ = xᵢ together with all forward iterates of x₀. Every position belongs to I(H). For every n the following conditions are equivalent.

1. I(H) contains a class outside Dₙ.
2. Some x satisfies Hᵐ x outside Dₙ for all m ≥ 0.
3. A family as in (1)–(2), with every Gⱼ = H, has **all** its complete orbits disjoint from Dₙ.

For 1 ⇒ 3 use the [A104 avoidance argument](two-images.md#5-why-visits-to-both-images-cannot-suffice) in separate slots of §1. Fix z in I(H) outside Dₙ. At slot j test one candidate certificate for Hᵐ(Tᵢ u) in Dₙ with i ≤ j. Schedule all of them. On success find a closed q with H^(m+j−i) q = z by positive search and return λp.q. This cannot be a first nonordinary return. All earlier returns make the tested value equal to z. The other first exceptions were excluded in §1. Thus there are no hits. The same proof works from 2 by returning λp.x since all iterates of x miss Dₙ. Clearly 3 implies both 1 and 2.

By §1 at H itself, I(H) contains a nonanchor. Since D = A, the conditions hold at some n. Write d(H) for the least such level. Since Dₙ decreases, the successful levels are exactly n ≥ d(H).

An oracle for the halting set 0′ suffices to give **some** such n. Search over n,x in condition 2, using the oracle to decide existence of a hit, which is c.e. The second jump 0″ suffices to find **the least** n by deciding this existential search over x separately at each n. Below both bounds are sharp on the stated promise of fixing the displayed finite list. The problems take a spelling of H and return a natural number.

## 4. Exact costs with the fixed count unchanged

Fix any F fixing P, even F = I. We use a closed W with

    L(W y) = y                 for every y,
    W a = ⟨a,k⟩                for a in P.

Let H X = W(F(L X)). At every positive power m,

    Hᵐ X = W(Fᵐ(L X)),     I(H) = W(I(F)),     Fix(H) = W(Fix(F)).       (4)

The power formula follows by induction. Projection is onto. W is injective, and taking the projection of a point in each positive power image gives the **same** underlying element in all the corresponding F images. This gives the intersection equality. For fixedness apply L to H X = X, then use the original equation again. Conversely every lifted solution works directly. This even preserves the entire periodic action. Thus all these H fix A. **If P exhausts Fix(F), A exhausts Fix(H) for every W in the constructions below.** Unconditionally, taking F = I makes every H an idempotent.

### Any missed level computes the halting set

Given e let a closed program Qₑ(y) wait for program e on e to halt. On halting after s steps choose the first word of S of length s+1 in lexicographic order and write it 0v. Return the second projection of g_v⟨y,Ω⟩. On divergence require Qₑ(y) to have no abstraction reduct. The [cofinal wait](binder-return.md#a-waiting-program-with-a-specified-failure-path) can return a unary program on success and remain a zero on failure. Apply that waiting term to y. Only the numerical input is inspected. With

    Wₑ(y) = g₀⟨y,Qₑ(y)⟩,           Hₑ X = Wₑ(F(L X)),                      (5)

all the laws for (4) hold independently of termination.

For y outside P, on divergence Wₑ(y) decodes exactly one letter since the next pair has second field a zero. On halting it equals g_{0v}⟨y,Ω⟩, since a nonempty word outputs a pair and preserves the first coordinate. The empty suffix also starts at a pair. Thus the longest available prefix has length exactly s+1. All prefixes are in S. Since I(F) has members outside P by §1, we obtain

    d(Hₑ) = 2 on divergence,           d(Hₑ) = s+2 on halting.

Given **any** successful n, simulation for n steps therefore decides halting, regardless of extra slack.

### The first missed level computes totality

Fix one computable exhaustive enumeration of closed syntax. Let Pₘ consist of the β-classes of the first m spellings. Use the following C for the fixed classifier of (3).

    C(e,y)    iff    ∃m,  y ∈ Pₘ  and  e halts on every input below m.

This is uniformly c.e. and invariant. It holds for all y if e is total and for only finitely many y otherwise. Keep (5) but change Qₑ(y) to J(E(e,y)). Both changes of W use the **same** g₀,g₁ and the same tree.

Outside P the first letter is still 0. To decode another requires

    ⟨y,J(E(e,y))⟩ = gᵢ X

for some i,X, by uniqueness at the first letter. The kernel forces C(e,y), i = 0 and X = ⟨y,Ω⟩. Conversely then the word 00 works and the remaining pair has no letter. At y in P the output Wₑ(y) always belongs to A. Consequently

    d(Hₑ) = 3 if e is total,           d(Hₑ) = 2 otherwise.               (6)

For the second case I(F) contains a class outside the finite exceptions and P by the injection of §1. This proves the matching 0″ lower bound since [totality is Π⁰₂-complete](https://www.math.uni-hamburg.de/spag/ml/Lehre/RT-WS2122-VIII.pdf#page=16). Concretely every predicate ∀i ∃j R(e,i,j) with decidable R reduces to totality of the program searching for j on input i. The [jump characterization](https://www.mat.univie.ac.at/~panagiotopoulos/Computability%20II.pdf#page=20) gives the degree.

## 5. The test at actual fixed inputs

For the second family in §4 consider the predicate on e

    every closed fixed class of Hₑ belongs to D₂.                        (7)

By (4) and the second-letter calculation, (7) is exactly C(e,y) on **all** y ∈ Fix(F) outside P.

* If P is exhaustive it holds for every index.
* If Fix(F) is finite with additional solutions, let m be the least integer for which Pₘ contains those additional classes. Then (7) holds exactly if e halts on every input below m. This positive m exists without a uniform computation of it.
* If Fix(F) is infinite it holds exactly at the total programs.

Only the last case is Π⁰₂-complete. In contrast, testing whether **every complete orbit** hits D₂ is Π⁰₂-complete under just two distinct fixed points, by (6) and §3. In particular replacing actual fixed points by complete orbits would supply the desired difficulty for every F in question, including for an exactly finite example if one exists. A bounded search for missed levels also cannot distinguish the cases.

### Boundary and next question

The changing maps, the source-dependent exclusion and the tree all leave the same need for stationarity. The tree can enforce any finite list after coding, but no complete-orbit argument lets a single H fixing that list require all those hits. Neither the numerical tests in (5) nor any change of W alone creates a fixed point above a new y. Equality (4) makes that failure exact.

The next test is to drop the left-projection law and look directly at a finite proof of fixedness. Can an observable change of the order of the letters be made necessary *on that proof*, even though a single computable ordering always allows unwanted complete histories? This would have to use a property absent from the range test in §3.
