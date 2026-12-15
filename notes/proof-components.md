# Which calls does a proof of fixedness have to connect?

15 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7729659331) · [Changes](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7729730767) · [Calls](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7729757517) · [Predecessors](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7729955266) · [Durations](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7729980604) · [Checks](../reviews/proof-components.md)

Take any closed λ-term F and closed X. Consider **any** finite proof of X = F X by a join

    X →* R ←* F X.

Equality is β alone. There is no normality restriction. Join the following sites into components by finite unions.

* Use one vertex per application and abstraction of X. Use that vertex also for the corresponding occurrence on the right. Give F and the extra application a single vertex 0.
* During reduction copies keep their original vertices. At each contraction connect the application and its operator abstraction.
* Connect corresponding sites of the two copies of R.

Call the component containing 0 ground. In a new run of X, a binder and its calling application might come from different components. We also give a test when they always match.

**Result.** Suppose F has finitely many closed fixed classes. In every ordinary head computation from X, also inside arbitrary ground contexts, **every pop matches components**. All displayed binders, all applications pending at rigid heads and all permanent pushes in divergence are ground. This holds after arbitrary finite descents, including into arguments of permanent pushes. If the ordinary Böhm tree of X is finite then **every nonground push returns within one uniform bound** on syntax visits. The bound may depend on the proof. For an infinite tree the durations of such calls still have bounded averages of every positive power, with the prefix convention for divergence in §5.

Even **one** computable β-invariant classifier total and injective on the fixed promise forces the matching, ground and finite-tree bounds. Their failure gives a single closed injection of all closed β-classes into the fixed classes. Any two distinct values then agree under **every** partial computable β-invariant classifier total on the fixed promise. Indeed precompose with the injection and use [precompleteness](marked-answers.md#2-what-a-classifier-can-see). A finite exhaustive list would give an injective classifier by positive search.

The moment estimate below uses actual finiteness. These are ordinary proofs. Connectivity inside a conversion does not decide equality of solutions. [Q001](../research/problem.md) remains open.

## 1. What can be changed

Give each component its own color. In colored syntax contract an application only when the binder and application colors match. Equality here means conversion by such steps. Forgetting colors gives ordinary steps. The given proof lifts literally. Conversely any coloring with ground F and outer application that permits both paths to end at the same colored term identifies every pair we joined. Substitution moves or copies entire constituents and creates no new application or binder vertices. The construction also works with F iterated any positive number of times, keeping the entire exterior ground.

One can even **change active sites**. For each nonground color i choose closed terms Eᵢ,Dᵢ satisfying

    Dᵢ (Eᵢ f) a = f a             openly in f,a.                        (1)

Translate a binder of that color to Eᵢ applied to the binder with translated body. Translate an application m u of that color to Dᵢ m′ u′ on translated children. Keep variables and ground operations. This commutes with substitution by induction and freshness. Thus (1) replays each contraction up to β. At a fixedness proof the translation gives another fixed point of the same F. For example with K = λx y.x take E f = λk.k f t and D z = z K, with arbitrary closed t. Simultaneous variations work. This goes beyond replacing applications [none of whose copies fire](pointed-decision.md#2-why-both-sides-of-the-test-matter).

A finite fixed set makes each closed parametric family of these reconstructions constant on closed parameters, again by precompleteness. This does not connect every choice to the original point. In fact in any such family satisfying (1) at every closed parameter, the head arity of D z a at fresh z,a is constant. At Ω = (λx.x x)(λx.x x) it has to expose z with some number of arguments. Divergence, a binder or head a would persist after substitution for z, contrary to (1). This computation never consults Ω and persists at every parameter. Thus even a finite chain of such families cannot connect the identity decoder of arity one to the pair decoder above of arity two.

**One binder both fires and survives.** Take F = λs r.s r and X = λw.w ((λx.x x) I), with I = λx.x. On the left reduce the inner self-application to I I and then I. On the right first reduce to λr.X r and inline X, then use the same two steps. Give the inner x x application and the binder of the indicated I a common nonground color. All other sites may be ground. The copy of I in operator position fires and the second becomes the value at the join. With the pair choice in (1) the reconstruction reduces to λw.w (λk.k I t), since applying the decoder to the first copy recovers I. Apply the reconstruction to I and then K I to recover t. Thus it injects even nonnormal labels.

For a general test we use a different family independent of the colored proof.

## 2. Tracking the whole computation

Use the [ordinary closure machine](pointed-tests.md#1-the-cost-of-an-observation) with no sharing, retaining colors. Start a segment with empty stack. An application pushes an argument closure. A binder pops a pending argument or is displayed if none is pending. A bound lookup follows one link. A rigid name displays its pending list. Count one visit per dispatch. Descend by opening a displayed binder with a fresh name, selecting a pending operand at a rigid head or selecting a permanent operand in an infinite segment, as in [the divergence test](divergent-cost.md#1-the-machine-and-its-observations). The last choice is a mathematical condition. No algorithm for recognizing permanence is required.

Here **run even mismatched pops** as in the ordinary machine. Only conversions used in the proof have to respect colors. Call a push nonground according to its application site, regardless of the term it carries. Its duration L through the pop includes the visits at both ends.

Along a colored conversion of b ordinary contractions in either direction, the following hold for corresponding segments.

1. Mismatched calls correspond in both directions with both colors preserved. Displays and their pending lists, and permanent pushes in divergence, correspond with their colors.
2. Completed pushes with L > 2·4ᵇ survive with both colors, distinctly, in the same order. Their durations change by at most a factor 4ᵇ.
3. Counts of visits to a finite segment change by at most that factor. An unbounded sequence of prefix lengths in an infinite segment can be pulled back to unbounded prefix lengths with the same factor up to an additive constant. Completed pushes surviving the conversion and ending in the pulled back prefix have their images within the original prefix.

Indeed at one forward step [delete visits](long-arguments.md#1-a-configuration-preserved-by-conversion) to the contracted application, the consecutive pop and the lookups of the removed binder. A deleted call has matching colors and duration two. Substitution preserves the colors of every retained visit, including copies made by other contractions. It preserves the stack of previously pending calls at that visit. For a reverse step insert the same groups. No display or permanent frame is deleted. Start the same comparison on each chosen descent using the corresponding stored closures. For prefixes, when pulling back from a contracted trace stop just after its last retained visit. In the other direction count retained visits in the given prefix. Between consecutive retained visits and before the first, at most three were deleted. Thus lengths in either direction are within the asserted factor up to rounding, and the prefix assertion composes.

A ground context uses only operations of color 0. The input may occur several times, with extra free variables renamed apart.

## 3. A collision only needs ground answers

Use the [closed family S and its packet congruence](open-stacks.md#1-the-terms). The family depends only on F and always gives F-fixed points. Assume **one** collision S(a) = S(b) at inequivalent closed labels and put U = S(a). We use two facts.

* Each finite part of the ordinary Böhm tree of U occurs on Fᵏ Ω for all sufficiently large k. For a solvable node this tree shows its entire leading binder string and the variable head with its applications, then recurses on the arguments. Use [the depth reading of marked packets](open-stacks.md#2-two-uses-of-a-marked-packet). In a finite reduction exposing a prefix take the cutoff above all generations used. A surviving marked packet has a redex on its head spine and cannot form part of a displayed head. Changing the reading to the cutoff with terminal Ω keeps the prefix. The result agrees by β with Fᵏ Ω. A displayed prefix persists to common reducts.
* For some positive n, writing G = Fⁿ for iteration, there is a ground template M with

      M(z,U) ≈ G z ≈ M(U,z)                   with z free.                (2)

  This is the [two independent readings](open-stacks.md#3-open-equations-from-a-collision). The congruence ≈ allows packet exchanges with arbitrary open labels in addition to β. We do not cancel those equations in β.

Here **ground refers to colors**, not to absence of variables. Run H[G U] for any ground context H. Record each query of the indicated input U. Expose a head of its open subtree before supplying the current bindings. At a binder consume a pending argument or display. At a variable head supply its arguments and look up the variable or display. A divergent open weak head computation counts as a bottom query. Record the address in U, stack height, displays, and whether each supplied argument remains pending at display or forever.

**Every requested subtree supplies a complete head normal form. Its leading binders are consumed and its supplied arguments are popped in this segment.** Here is why the [two-input proof](paired-inputs.md#2-every-query-returns-control) applies with ≈.

An exterior β-step with z free preserves the record at the filling U by the local replay of §2. Packet exchange also preserves it. Entering an exchange site compares the same instructions on both sides. The internal self-application, I and discard pushes are consumed without inspecting a label or core. Only the recursive argument handed to the receiver can escape. On entry it starts paired successor packets with the same exterior frames and control. An occurrence of z in a changed label is never consulted. Substitution or copying into a label does not change this fact. This is [the packet comparison](open-stacks.md#4-reading-an-operand-despite-the-extra-equations) with extra dispatches to z recorded, including descents. No statement equating the syntax of the stored operands is needed.

Run H[M(U,U)] with the two inputs distinguished. Projecting either copy as queried and the other as literal gives the same record by (2). Exposing an open subtree through a constructor before using its bindings gives the same outside execution, since the finite open prefix through that constructor runs unchanged under the bindings. A first bottom query for one copy would give endless literal divergence in the other projection and make its own bottom query impossible. With no bottom query, the projections continue through every finite prefix. An infinite sequence of requests means infinitely many literal visits as well. A displayed input binder would have to belong to both copies. An input frame pending at display or forever would need two owners at the same slot counted from the bottom. Both are impossible. Thus the leading binders are consumed, and there can be only finitely many before reaching a variable because the stack at entry is finite. All supplied arguments return. A rigid display from inside a closed input would require earlier opening an input binder. Repeat at each selected descent, since earlier displays and permanent frames agree. This proves the assertion.

## 4. No mismatch, even with a history in place of fixedness

Keep the one collision in §3. For the colored calculus put D₁ equal to the intersection of all finite images of F and D₂ equal to the intersection of all Fʲ(D₁), using colored conversion. Allow open inputs. This is the [C013 depth condition](../research/claims/C013.md#a-more-general-statement) in this calculus. Every colored periodic point qualifies. Having predecessors of all depths does not itself give the second condition.

Take X in D₂ and write X = G Y by colored conversion with Y in D₁. At any finite collection of solvable addresses of U including their ancestors, Y has **the same ground heads**, and all calls made in reaching them match colors. Indeed take k large enough for the first fact in §3 and use Y = Fᵏ Z in the colored calculus. On Fᵏ Ω the computations to those heads never enter Ω on the paths to a display. Thus on Fᵏ Z they use only the ground exterior. Transfer by §2. The same statement holds for X since it too belongs to D₁.

In H[G Y] answer every query in §3 by the corresponding part of Y. The finite address condition just proved supplies every required answer. The internal work before opening a binder or reaching a variable head is unchanged from the open reading, up to the binding used at that last step. The displayed binders now pop against ground arguments, since the exterior is ground and every supplied spine is ground. The variable lookup passes control back to the same exterior or to a further query. Thus all interactions match. Every displayed head and every permanent frame is ground. This reasoning is valid on an infinite run by its finite prefixes. Each query completes, so it cannot trap an internal frame. The argument applies again after each descent. Use §2 to pass to H[X].

In particular, taking H to be the hole, X and U have the same ordinary Böhm tree. If that tree is finite, choose one k supplying all its solvable nodes from Fᵏ Ω. More generally it suffices that one k gives their entire ordinary tree. In H[G(Fᵏ Z)] with Y = Fᵏ Z no terminal Z is ever entered, since **every** query used in the argument is already answered from the exterior of Fᵏ Ω. Choose a single colored conversion of X to G(Fᵏ Z), of length b. The target run has no nonground visit. Consequently all nonground pushes in H[X] have duration at most 2·4ᵇ, independently of H, the segment and the choices of descent. With several occurrences of X apply each conversion step simultaneously in the disjoint copies, using the [same factor four](pointed-tests.md#1-the-cost-of-an-observation).

In this last case there is also a finite-depth test with no history. Suppose Fᵏ Ω supplies every solvable node of U. Then **any** colored X with X = F^(n+k) Z for some Z satisfies the matching and ground conclusions and the duration bound from that conversion. Indeed the target G(Fᵏ Z) has the very same trace argument without using D₂. No agreement of the trees of X and U has to be established separately. In particular when U is unsolvable k = 0 suffices.

Contrapositively, take just one X in D₂. A mismatch, a nonground display or permanent frame, or unbounded nonground durations when X has finite ordinary Böhm tree rules out **every** collision on inequivalent closed labels. The variant with only a finite-depth witness instead needs the depth supplied by the putative collision. It follows that S is a closed injection into the actual fixed classes. The use of D₂ for a witness introduces no restriction on the fixed classes counted.

## 5. Long calls under finite exhaustion

Now assume actual finiteness of the closed fixed set and take a **closed colored periodic X** of positive period d. Use the same G as in §3. We can and do also arrange that G has the open equations of [the ordinary query matrix proof](paired-inputs.md#1-keeping-the-input-free), by increasing n if necessary. Indeed the packet equations hold for all sufficiently large n and so do the ordinary equations, by postcomposition. Use a separate center for the latter. It has the same ordinary tree as X by §4, since it is itself fixed with all colors ground.

For a solvable node p in this tree let c(X)[p] count visits to read its head normal form from its own address, excluding work at ancestors. Sum over the successive segments displaying its leading binders and then its variable spine. For every real q > 0 we have

    ∑ L^q ≤ C(q) c(X)[p],                                                (3)

over nonground completed pushes in that work. Constants may depend on F, X, its colored periodicity proof and q, but are uniform in p.

Take b ≥ 1 bounding the number of steps in a colored conversion X = Gᵈ X. For any j ≥ 0, each such push of length greater than 2·4^(bj) survives to G^(dj) X by §2. Count just the visits at the starting applications. All are distinct and nonground, so all are in the terminal X. The [query matrix](paired-inputs.md#3-the-graph-of-calls) counts **all** terminal work at p by (A^(dj)c(X))[p]. Indeed an entry of A counts the number of requests of one solvable node during an output node. Each request takes exactly its local cost, including pops instead of binder displays and lookup instead of a variable display, and further iterations multiply these counts. For a fixed template G the matrix is determined by the common tree. For j = 0 use the identity matrix.

Under finite count the [weighted comparison](paired-inputs.md#4-a-bound-on-paths-of-all-lengths) gives

    (A^(dj)c(X))[p] ≤ Cᵣ r^(−dj) c(X)[p]       for any r > 1.

The hypothesis applies to X after erasing colors. In this estimate the periodicity proof need not be the one we used for b. Intervals of length at most two contribute at most 2^q c(X)[p]. For each j ≥ 0 bound the next band above 2·4^(bj) through 2·4^(b(j+1)) by the preceding tail count times the qth power of its upper endpoint. Choose r with rᵈ > 4^(bq). Summing a geometric series gives (3).

**Other segments.** The same estimate holds in every finite segment of H[X], with the visit count there replacing c(X)[p]. In an infinite segment it holds along an unbounded sequence of prefix lengths, counting calls completed within the prefix. A single sequence works for every q.

First use H[Gᵈ X]. All nonground calls are internal to the completed requests at the terminal. Indeed the §3 argument applies with the previous d−1 blocks in the context. The leading binders and final spine of a queried node are ground by §4. During its internal work no external binding is consulted until reaching the open variable head. Every nonground push there has its pop in that same request with the same duration as in the node reading. Thus we can add (3) over complete requests. For a finite segment all requests complete. For an infinite one choose arbitrarily late cuts between requests or in the exterior, since each request is finite. These cuts are independent of q.

Pull back by §2 with the one conversion of length at most b. At a pulled back cut of length N, intervals of length at most 2·4ᵇ cost at most (2·4ᵇ)^q N. Longer ones occur distinctly within the chosen target prefix and their qth powers increase in the reverse comparison by at most 4^(bq). The two lengths are comparable up to an additive constant, absorbed for positive N. The same argument on whole finite segments proves the finite assertion. The estimate does not bound an arbitrary initial portion of one long unfinished request. For infinite runs it asserts a bound along the specified cuts only.

## 6. Two controls

**No mismatch needed.** Take any closed zero Z, meaning it has no abstraction reduct, and F x = Z x with the indicated ground application. Take

    D = λd.Z (d d),              X = D D.

Give the binder of D, the application d d and the initial D D one other color. The copies of Z and the application to its right operand are ground. Contracting D D and unfolding F on the other side gives the colored proof. The head run has a permanent ground frame with operand d d. Descend into it and repeat. After j descents the ungrounded self-application takes j+2 visits through its pop, since there are j successive lookups of d before the abstraction. All these calls match. Yet the ordinary Böhm tree is empty and their durations are unbounded. Hence the **same** S of §3 injects every closed class into the fixed classes, even when Z generates all terms. This example tests the mechanism. Infinitude for zero operators is already [known here](closed-choices.md#carrying-an-argument-around-the-recursion).

**Long calls at a singleton.** Let I = λx.x, F = λx.I and Xₘ = (Iᵐ I) I where Iᵐ I denotes m applications of I around I. Reduce the operator of Xₘ to I, then apply it to the final I. On the other side discard Xₘ. The final argument binder is ground at the common endpoint. The other applications and their firing binders may all have a second color. In the head trace the first push takes 3m+2 visits through its pop. For each m this coexists with a single fixed class. Hence neither disconnected active sites nor arbitrarily long calls across varying proofs imply a second class.

No argument here forces a mismatch or a long call from the mere existence of two different fixed classes. In particular a ground application may store nonground syntax indefinitely. Can the hidden, unused parts of an actual proof be changed to give distinct solutions even when every observed nonground call is short?
