# Feeding the selector its own answers

17 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7795759801) · [Separation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7795797214) · [Tables](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7795889604) · [Cycles](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7795972195) · [Review](../reviews/selector-feedback.md)

Can the [selector on a promise](depth-observations.md#4-a-classifier-with-unprinted-inputs-at-both-layers) be used at its **own** answers? Yes. The answers stay different in the construction below. But the very same construction supplies infinitely many other fixed points, even after recognizing all ordinary fixed-point choices.

## 1. Result

Use all closed untyped terms modulo pure β, including divergent terms. Write = for conversion. For every finite n ≥ 2 we construct distinct classes A₀,…,Aₙ₋₁, called anchors. For each binary table T on the n indices we give a closed operation G_T, called a gate.

1. G_T(Aᵣ,Aₛ) = A_{T(r,s)}. Thus every finite operation on these same anchors is realizable by composition with constants.
2. If either argument is outside the anchors, the result is outside too and determines **the table and both arguments**. In particular two different diagonal-identity tables give closed injections x ↦ G_T(x,x) whose ranges intersect exactly at the anchors. These are exactly their common fixed classes.
3. All the diagonal-identity maps can simultaneously send **every** pointwise fixed-point choice to A₀, meaning Y D = A₀ for each such map D and choice Y. We can include the [two-test choices](closed-choices.md#1-which-programs-agree) and even prescribe a c.e. collection of recursive expressions with the closure in §2.
4. Yet any finite system of defining equations on a tuple of unknowns with one cycle through gate arguments has a closed injection of all β-classes into its solutions. Along that cycle the **other** arguments can be arbitrary programs in the unknowns. In particular the count of each diagonal-identity map on **all** closed inputs is countably infinite.
5. For arbitrary finite Boolean combinations of equations using these gates and anchor constants, the solution count is decidable. Either every solution is an anchor tuple, or there is a closed injection of all β-classes into the solutions. This result allows multiple equations on one unknown. Having exactly n common fixed classes of two maps does not give n solutions of a system defining each variable once.

The proof is ordinary mathematics. The points in item 2 are not arbitrary finite sets chosen before the operations. For some other encodings [even projections and constants exhaust the tables](forcing-power.md#1-stronger-form). Compare [Two images](two-images.md) and [Closed arguments §6](closed-arguments.md#6-exactly-the-requested-common-solutions) for common fixed sets. We do not have a reduction of arbitrary operators to these gates. [TLCA 25](../research/problem.md) is open.

## 2. Expressions to recognize

Give a distinct free binary operation name h_T to each table T with T(0,0) = 0. In advance choose **any** c.e. family S of terms in just these names with the following property. Every member reduces by weak head steps to h_T u v with u,v in S up to β. Include β-variants in S. This does not alter the condition by confluence at the free head and weak head factorization. We also allow the empty family. Write p* for simultaneous substitution of the literal gates in p. We will arrange p* = A₀ for all p in S.

For example take all Y (λx.h_T x x) at all these T, where Y passes both positive tests of [A108](closed-choices.md#1-which-programs-agree). This family is c.e. By the [tail argument](closed-choices.md#2-why-the-tests-can-be-repeated), Y f at a free f reaches f q(f) by weak head steps, with λf.q(f) again passing. Substitution gives the required head and both children. One can likewise include finite systems of open terms each exposing a binary head with children equal to members of the system, enumerating the finite proofs. The same family may simultaneously include Y applied to **every** nontrivial unary composition tree built from these binary names and the variable alone. Indeed after the first head step of the recursion the output is the tree filled at all leaves with the new choice applied to the same unary program. Include all the subtrees with those fillings as well. Their children are again in the family up to β. Take unions. No decision procedure for infinite productivity is needed.

There cannot be coverage of **all** terms displaying infinite trees of such heads while retaining the other fixed anchors. Indeed let D be a diagonal-identity map. Use a program on its own syntax as in [Boolean extensions §6](boolean-extensions.md#6-what-a-promised-classifier-alone-forces). At depth j test for a proof through stage j that the installed initial expression equals A₀. On a miss return h_T applied to two copies at the next depth. At a hit return literal A₁. A first hit would give Dʲ A₁ = A₁ at installation, contradicting the proof. Hence the initial expression produces the infinite tree but does not give A₀. This last argument does not assert that it gives a fixed point.

## 3. Literal gates

Take n distinct closed normal codes uⱼ, say Church numerals, and put [u] = λb.b u. Identify m = n² ordered pairs (r,s) with indices i = rn+s. We first give templates in a tuple d of **free variables**. They will be passed as separate arguments as in [Printed answers §2](printed-answers.md#2-syntax-and-realization). There is a front f and back g in the tuple for each of finitely many states. Use one state per level through m and then a repeating finite cycle of states. Each has a definite successor. A level l uses the corresponding f_l,g_l and a Church index k, starting at zero and passing s(k) = λu v.u (k u v) to the next level. Write indices in templates as normal numerals. With a fresh local a put

    H_l(M,V) = f_l d a k (a M) V          G_l = g_l d a k
    B_l(M) = H_l(M,G_l)                    J(M) = λa.B₀(M)
    Eⱼ = J([uⱼ])                          Aⱼ = J(Eⱼ)
    pᵢ(x,y) = λb.b ī x y                  cᵢ = pᵢ(Aᵣ,Aₛ).

Use G_l for a tail at a numerical level and G_T for a gate at a table. Lift a forest V at level l ≤ m to L_l(V) by taking H_j(cⱼ,V G_j) at successive j = l−1,…,0 and abstracting a. For table T write

    Kᵢ(j,x,y) = Lᵢ(Hᵢ([uⱼ], Bᵢ₊₁(pᵢ(x,y)) Gᵢ))
    Vᵢ = Kᵢ(T(r,s),x,y)
    G_T(x,y) = L_m(H_m(V₀, B_{m+1}(V₁) ( … (B_{m+1}(V_{m−1}) G_m) … ))).    (1)

The gate abstracts x,y directly. Thus it has two argument binders and the binder a before a fully supplied stage. Write all forests inline, including those under their own binders. The templates are finite and normal at free d and free inputs.

### What to print

The front and back at l print P_l and Q_l.

* At i < m print cᵢ on both sides.
* Allow argument descriptions x,y consisting of literal anchors (color r at Aᵣ) and p* for p in S (color 0). A match at i means the two colors are exactly the pair indexed by i. Take one fixed mismatch D, for example K₀(0,A₁,A₀). At m print D on both sides.
* Later print pᵢ(x,y) against cᵢ for matches and Kᵢ(j,x,y) against D for mismatches at every j. Repeat every such link arbitrarily high.

Use a cycle with one state for each type of late link, specifying i, which arguments are supplied by S and the indices of any anchors, and j for a mismatch. For a nonempty S use a total computable enumeration with repetitions, with one known member as fallback. Compute the visit number from k to cover tuples cofinally at each state. For empty S omit states calling it. If uniformity from an index is wanted, first adjoin a fixed nonempty family from §2 and use a known member as fallback.

Guard the enumerating computations as in [A123](finite-without-return.md#2-normal-generators). Enumerate abstractions over the operation names, decode by syntax, and insert k I I before every application in the decoding program and at its output before supplying the gates. Use the literal gate expressions already normal on d as separate operands. Thus a **raw** coordinate at any index convertible to the designated numeral, before interpretation, is a specialization of an open member of S, by β-saturation with the gate names still free. The only such computations are inside x,y. A program need never expose the outer pᵢ or Kᵢ constructor.

For a state write f,g for its variables and f′,g′ for its successor's. The actual closed tuple d* consists of these normal abstractions with the specified open prints in them. The d after λ binds the whole tuple in its fixed order.

    f* = λd a k y z.f d a k (a P) ((f′ d a s(k) y (g′ d a s(k))) z)
    g* = λd a k.(f′ d a s(k) (a Q) (g′ d a s(k))) (g d a k).

Use fresh binders. In particular any wrapper letter inside a newly printed forest has its own binder. P,Q are closed after supplying d* and the index. Gate and anchor expressions in them refer to the variables of d, with no recursive expansion of generator texts. Now install d* throughout.

### Realization

The [complete blocks](printed-answers.md#2-syntax-and-realization) give, allowing normalization of indices,

    H_l(M,V) →* H_l(P_l, B_{l+1}(M) V),       G_l →* B_{l+1}(Q_l) G_l.       (2)

Hence B_l(P_l) = B_l(Q_l). Equality of two B installations at l+1 transports to l by expanding both fronts. This works with a free.

At a match Kᵢ(j,x,y) = Eⱼ. Use the late link at level i+1 and reverse the tail expansion at i and the lifting expansions. At a mismatch B_{m+1}(Kᵢ(j,x,y)) = B_{m+1}(D). Replace every mismatch in (1) by D. At the front use one extra front expansion, replacement at the child and reversal. Remove defaults after the match by reversing tail expansions, then those before it by reversing front expansions, then undo the lift. This gives the required Aⱼ on **assigned descriptions**, without assuming different colors are inequivalent.

In particular p* for p in S reaches a gate on two such arguments, giving A_{T(0,0)} = A₀. To obtain all finite operations on the anchors, test each coordinate against a specified index by a binary table ignoring one argument. Conjoin using 0 and 1 as false and true. For each tuple use its indicator to give the desired index there and 0 elsewhere. Combine by taking the first nonzero argument if one exists, since the supports are disjoint.

## 4. How comparisons descend

We use the [unfinished comparison of Printed answers §3](printed-answers.md#3-balancing-an-unfinished-comparison). Here are the exact conditions used. Count syntax nodes, compressing any outermost occurrence of a specified closed normal atom to one node. Give integer or vector weights to **descriptions** of closed payloads including the raw prints at all allowed index spellings. The two prints at each level have the same weight w_l independent of spelling. A forest at l consists of a stage with some payload and a tail. The tail is a base G_l, a fresh variable, or an application of a forest at l+1 to a tail at l. Give it score

    sum of payload weights − sum of w_l per child added at a tail at l.

Suppose two source forests at the same level have a common reduct of size b. If any two allowed payloads with a common reduct of size **less** than b have equal weights, the scores agree. No prior coherence of weights on β-classes is required.

Indeed (2) preserves the score. With h entries of d the stage and base blocks take h+4 and h+2 head steps. Compare by [weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284) and simultaneous induction for stages and tails. At a stage the arities descend from h+4 to one and repeat without exposing a binder. The internal suffix preserves this arity. With at least two arguments remaining, the last two are the wrapper and the tail, reduced separately. The wrapper still has head a. Compare its arguments by the hypothesis and tails by induction. With one remaining operand compare that tail and open the pending abstraction at a fresh letter. Its body is the expanded stage with that letter as the terminal tail of the old node. This smaller body comparison gives equality of the two old weights by (2). The pending abstraction cannot be an atom since its body has perpetual head reduction. A base tail against an applied child must finish its block before the recursive comparison. Before the last step its immediate operator can reach a binder, whereas a fully supplied child cannot. Two base tails already have equal score. Variables are rigid. All the recursive calls are on strict subterms outside compressed atoms. This argument works for different states because the level compared is the same on both sides.

### Separation and simultaneous realizations

Take a finite directed graph with k extra vertices besides the n anchors. Each extra vertex i has a table Tᵢ and ordered children lᵢ,rᵢ with at least one extra child. No two extra vertices have the same triple (Tᵢ,lᵢ,rᵢ). Cycles are allowed. We will realize each vertex by a closed expression Zᵢ(t) on a common closed parameter t, giving

    Zᵢ(t) = G_{Tᵢ}(Z_{lᵢ}(t), Z_{rᵢ}(t)),

where an anchor child always denotes the anchor itself. The values at extra vertices will be distinct from anchors and will determine **both i and the β-class of t**. Taking k = 0 will prove anchor separation alone.

Use pairwise different normal tags τᵢ with exactly one binder, for example λx.x applied in the body to i further copies of x. Write v for a tuple v₁,…,vₖ. Form the normal term Rᵢ = λt v d z a.body, with z unused. Its final λa.body is the literal right side of the equation, built on d with an anchor child written out on d and an extra child j written vⱼ t v d τⱼ. Set

    Zᵢ(t) = Rᵢ t R₁ … Rₖ d* τᵢ.

Its first weak head abstraction is precisely the required installed gate row. Use d*, the R's and the τ's as the closed normal atoms of the size measure.

Consider three sorts of descriptions.

* Rows are Aᵣ of color r, the productive p* of §2 of color 0 and the Zᵢ(t) of color (i,[t]β) disjoint from the finite colors.
* Inner labels are Eⱼ or Kᵢ(j,x,y) with x,y row descriptions. Give Eⱼ and every matching K with answer j color good j. Give every finite mismatch the same color bad. When at least one child has an extra color give K the color consisting of i,j and the ordered pair of row colors.
* Tests pᵢ(x,y) carry i and the two row colors. Boxes [uⱼ] carry j.

Suppose a conflicting pair of **rows** has a common reduct of least size b. At a binder, first expose the literal rows. For p* follow the open head path until h_T u v and then consume the two arguments of the installed G_T. This reaches exactly (1) with the two productive children. For Z use the literal opening above. All these binders have perpetual body head reduction and are uncompressed.

For clarity, the two uses of the comparison lemma are as follows.

1. At an inner comparison below b, assign independent basis vectors to boxes by j and tests by i and both colors. Give all inner labels in the payloads weight zero. Raw printed pairs agree, since a matching test has the designated colors and every mismatch print against D is an inner label. A box and test have different rigid arities under their binders, and neither can meet an inner label with its divergent body. A conflict between two test colors would give a smaller row conflict by cancelling the rigid numeral and arguments. A conflict of box indices is impossible by normality. The lemma therefore applies. The score of Eⱼ is its box vector, and that of Kᵢ is

       box(j) + test(i,color x,color y) − test(i,r,s).

   Thus equal scores force equal inner colors. Even the negative coordinate matters here. No conclusion identifying all finite mismatches as β-terms is needed.
2. At the outer comparison give separate basis vectors to good j and the extra inner colors. Give weight zero to bad and all tests. By step 1 and head shape this agrees on every payload comparison needed, including at prints. Aᵣ scores good r, and the first binder of a productive description scores good 0. A row for an extra vertex has a sum of m basis vectors indexed by the m positions. This recovers both child colors and the whole table. By the graph condition this determines the vertex, and a child has retained the parameter class. This contradicts a conflict.

### Stops before a binder

If the common reduct is an application then at least one side is Z, since only one row color is productive. Use [the pending comparison](printed-answers.md#application-stops). If the first argument t has been consumed, every remaining operand is a normal atom. With q ≥ 1 operands remaining the head abstraction has exactly q+1 binders. These binders persist. An extra binder would remain on supplying the pending arguments, contradicting the perpetual computation under the first binder. The head has fewer binders than any R, at least two unlike τ, and an unused penultimate binder unlike either generator. Thus the head is uncompressed. Contracting the next application strictly decreases weighted size, since substituting a closed atom for a variable cannot increase it. This contradicts minimality.

Two initial stops have the literal spines with only t possibly reduced. The last τ recovers the vertex and the first operand recovers the parameter class. Against a productive description restore the free names h_T as in [Printed answers](printed-answers.md#restoring-the-free-head). Mark each inserted gate. If a marked binder is used, absorb the application and retain the open application to the restored argument as its reading. This can happen three times. Copy, erase and substitute in the readings on exterior steps, omitting internal steps. The possible marks are reducts of a gate before any binder is consumed, after one or two binders, or after all three. In the first three cases a mark is an abstraction. In the last it can never reach a binder. None can be in normal syntax because the supplied stage runs forever for arbitrary arguments. At the initial Z stop every prefix application can still expose a binder, including the whole term. Hence all marks are inside the first operand. Restoring therefore gives an open reduct still exposing a binder. This contradicts the variable head required in §2.

This completes the least-size argument. In particular it justifies the distinguished answers without relying on a classification that already assumed them distinct.

## 5. What one selected argument suffices for

Consider simultaneous equations defining each unknown once by a closed function of the tuple. Suppose there is a cycle of dependencies through gates. More precisely, at a cycle position the right side is, on all closed fillings, a nested gate expression with a path of positive length to the next cycle variable. At each gate on the path the other argument can be any closed function of the tuple. We can also allow direct aliases. Then there is a closed injection into the solution tuples.

Choose a simple cycle. Solve the other defining equations simultaneously by the fixed-point theorem with the cycle values as parameters. Use Church tuples with their projections. A fixed tuple is equal to a pair or tuple of the proposed outputs because the defining operator constructs exactly such a tuple. No claim that arbitrary terms are tuples is used. Substitute these solutions into the remaining equations, contract direct aliases and introduce a variable for each intermediate gate on a selected path. A cycle made of aliases alone can take a common value Ω t at parameter t. Its argument cancels and it never exposes a binder, excluding every anchor. Otherwise we are left with a cycle of k variables. Each equation has just one gate, one designated argument equal to the next variable and an arbitrary program of the k variables in the other position.

Use the Zᵢ construction again. For arbitrary other arguments include one extra bound parameter e just before z and pass I just before each τ, also in every recursive child. Any needed closed program H of the k variables can be written as normal syntax in the free e and the child expressions. For example replace each application M N in H by e M′ N′ and prefix application to the children by e too. At I this decodes to the required application. Leave this code **inside** the other argument, so the literal first abstraction still has the prescribed test and K structure. The unused penultimate z and the strict size argument persist. Include I among the normal atoms.

Now minimize a common reduct over either of the following conflicts.

* A cycle value against an anchor or a productive description.
* The **same** cycle position at inequivalent parameters t,u.

At the current comparison fix the selected coordinate, left or right. In the inner score take weight one on the p tests supplied by the cycle reading at t and zero elsewhere. These tests have the specified next Z(t) in the selected coordinate. The other p sources are printed or use the ordinary colors of §4, or have the same next position at u in that coordinate. Any conflicting meeting would give a smaller conflict on just the selected coordinate. Give all boxes and inner labels zero. All printed offsets are zero. Thus the K labels in the t row score one against zero on the other side and on all prints of inner labels. The outer score giving one to those t labels and zero elsewhere now gives m against zero, impossible. These weights are on the two source descriptions and raw prints for this particular comparison. No classification of arbitrary other arguments is needed. The pending comparison is unchanged. This proves injectivity even in an original cycle coordinate.

Consequently a unary composition of gates with anchor constants having even **one** variable occurrence has countably infinitely many fixed classes. This includes a composition constant on the anchors but syntactically using its argument. For the identity the assertion is immediate. With no variable occurrence the operator is constant and has one fixed class.

## 6. All other inputs to a gate

Suppose (x,y) is outside the anchor square. At each i, pᵢ(x,y) is inequivalent to every print. It is disjoint by head shape from all K labels, and every test printed takes two anchor arguments up to β by §3. For inner comparisons use weight one on just this class. It gives score one at Kᵢ(j,x,y), zero on every inner label printed and on every Eⱼ. Thus this K is itself unprinted. Comparing to a K from another row recovers i,x,y by the same score. The indicator on a box class recovers j since boxes are never prints. Here use the comparison of §4 with ordinary β-invariant weights. Its local premise is automatic.

For outer comparisons the indicator of each of these unprinted K classes recovers its presence in the row. No print can contribute one, and different positions cannot duplicate the same class. Thus equality between two such outputs forces agreement of the inputs and every entry of the table. Every anchor has zero score for these indicators. In fact an initial J label can have nonzero score for at most one of them. Since m ≥ 2 the output is outside the whole image of J.

Taking two different tables each returning r at (r,r) now proves the range intersection and cancellation assertions of §1. In particular their common fixed classes are exactly the anchors, while their individual counts follow from §5. We obtained actual separation before invoking either indicator at an input known to be outside the square.

## 7. Counting a finite system

Use an ordinary finite list of formal variables. Allow terms built from them by the n anchor constants and fully supplied binary gates, and any Boolean combination of equalities between such terms. Interpret the variables by arbitrary closed β-classes. We count all assignments of these variables, including any unused ones.

Form the finite graph of subexpressions, including all variables and anchors. Enumerate partitions into proposed equality classes. Require distinct anchor classes and evaluate the Boolean formula by membership of the two sides in the same class. For each gate occurrence examine the classes of its children.

1. On two anchor classes require the prescribed anchor output.
2. Otherwise require an outside class. For all such occurrences the output classes agree **if and only if** the table and ordered child classes agree.

These tests are necessary by §6. They are sufficient too. A passing partition gives an anchor assignment and for each outside class at most one prescribed triple. Two prescribed triples for distinct classes are distinct. Keep directed cycles. For an outside class with no prescription, add a new auxiliary vertex private to it. Give the unprescribed vertex a gate with this auxiliary and anchor 0 as children, and the auxiliary a gate with itself and anchor 1 as children. No other old triple used that auxiliary, and 0 and 1 are different. Hence §4 applies. Give each variable the value of its vertex. Induction on the written subexpressions evaluates each at its vertex and the separation part of §4 realizes precisely the partition.

An outside class implies an outside variable by descending through the finite written expressions. At that coordinate the common parameter gives an injection into the solution tuples. With no outside class every realization is already an anchor assignment, which can be counted directly without counting auxiliary choices. With zero variables this includes the single empty assignment for a true sentence. This proves the test and accounts for all divergent inputs.

**Where the obstruction ends.** The argument for a cycle uses an actual path to the next unknown. A closed expression using an unknown only under arbitrary applications with no such path need not support the construction. Nor does an arbitrary closed implementation of the same finite tables have the literal first abstractions used here. Can one replace those recursive positions while keeping the finite action and absorbing the extra solutions? This remains open.
