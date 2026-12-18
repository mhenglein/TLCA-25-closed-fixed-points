# Simultaneous edits at the actual common reduct

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7827440740) · [First test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7827648127) · [Checks](../reviews/cross-readings.md)

If a finite list exhausted the fixed classes of F, one could label any fixed input by searching for conversions to the list. Could two changed histories of [A151](regular-separation.md#3-the-comparison) be used to present a new input to this test? The difficulty is fixedness after both changes. The [earlier selection theorem](fixed-input-tests.md#the-selection-theorem) required sufficiently many further applications of the operator at every changed clock. Here we remove that restriction, allow changes of individual halves and give an identity even for outputs that are never periodic.

**Result.** Every closed F has a closed presentation H with precisely the same periodic action up to bijection. Suppose any finite number of distinct binary calls at H reach the same literal term R. Mark just their descendants. Select one remaining whole call per history, before choosing any changes. At R allow a different arbitrary closed replacement at **every** remaining marked call. If the result is fixed by H, all selected replacements were fixed. At most one of them differs from the common answer P and the result is that one if present, P otherwise. Consequently two separate histories each changed to another fixed answer give a nonperiodic result. This holds even if both changes aim at the same answer.

The argument is more general. It only takes open equations on individual groups to certify the selection rule. A signed count survives all further forward steps and rules out many equalities even off the fixed set. In a finite system of these operations a fixed answer different from the common centre must come from an old input or pass through a simple cycle (§6). A single such cycle can carry *any* fixed class. For the overlapping tests at a formal fixed name we also obtain a nonnegative power on complete orbits (§§7–8). Arbitrary further observations remain outside this obstruction. [TLCA 25](../research/problem.md) is open.

Everything below is an ordinary argument in finite untyped λ-calculus. Equality means β-conversion, including in open equations. Use fresh binders and capture-free substitutions throughout. Points, operations and inputs are closed unless free names are indicated. No normalization assumption is made.

## 1. The presentation and its count

Use Church pairing ⟨u,v⟩ = λp.p u v, projections π₁ and π₂, and the [A123 list J](finite-without-return.md#2-normal-generators). Put

    H x = ⟨F(π₁ x), J x⟩.

For this J print pairs u,v with finite proofs of positive returns under H and π₁ u = π₁ v. Enumerate every such proof, also printing the diagonal for every closed input and using I,I on invalid trials, where I is the identity. Use the ordinary recursion theorem on the program index. From a proposed index one can write the literal list using a universal interpreter on that index, then write H and check the proofs. All trials terminate. The test requires no verdict on a failed search for a return.

All printed pairs have equal J values by the list links. Thus H u = H v on a successful trial. Iterating to a common positive return gives u = v. **Every printed pair already agrees by β.** Therefore J is injective by the A123 score, and so is H. Two periodic points with equal first projections are equal by the same trial argument. For a point y of F with positive return d take a fixed point w of λr.π₂(Hᵈ ⟨y,r⟩). The positive iterate is a pair with entries y,w, giving a lift of y. Projection intertwines the actions, so preserves and reflects every return time, including least periods and fixedness. We never infer that an arbitrary term is a pair by its projections.

## 2. Reading a finite forest

A finished forest for the list is as in [A123 §2](finite-without-return.md#cofinal-finite-forests). Use the literal normal generators with five and three arguments. Under the outer λa keep every wrapper a U, admitting arbitrary U, also open in the surrounding names. At level zero count one symbol [U] per payload. Subtract [Pₖ] per attached child at level k, where Pₖ is the first print at that level. Symbols are basis elements of the free abelian group on β-classes. The second print would give the same symbol.

This score is invariant between convertible finished forests. The two complete blocks move the old payload once or leave it in place and add one print with its offset. For the reduction to a finished target the head arities force whole blocks at a five-argument node. In a tail the operator of an applied child cannot reach a binder, while the operator at a base tail can. These are the [finished-target comparison](finite-without-return.md#reading-a-finished-forest) and cofinality of A123. They also work on open payloads since a is still a variable head. In particular from a finished forest each further reduct can be completed to another finished forest. In those comparisons each old wrapper travels whole, once, and its argument can only reduce internally. Prints are closed. One may count open classes, or apply the **same substitution** to the payload terms on both sides before counting. The latter operation acts on the contents U, without applying the forest to a receiver.

Define D on the free abelian group on closed β-classes by linear extension. For [T] use a representative

    λp.p L (λa.finished forest at zero).

Take the score with p,a replaced by I in each U. If no such representative exists set D[T] = 0. Confluence under the two binders and the score argument show that D is well defined. In particular D[H x] = [x]. This is a mathematical function. We do not require a program deciding when to use zero.

We use a simultaneous exposure fact. Suppose the free variables of T are divided into a positive finite number of nonempty groups. In each test keep one group free and put a fixed closed value P at all the others. If **each** test has a representative of the displayed form, T itself has such a representative with all its variables free.

Here is the reasoning to make explicit the use of [mask union](masked-returns.md#2-a-certificate-permitting-independent-fillings), also used for lists in [Depth observations §2](depth-observations.md#2-which-predicates-work). In T with all groups filled, mask the roots of the inserted copies for one group by free holes. The exposure property allows arbitrary data at the left field L and inside the wrappers a U. A surviving hole head with any operands can only be in the data. It cannot be a required binder, local variable head, numeral, prescribed generator or forest or tail spine. Thus witnesses replay with independent fillings, also if occurrences were copied.

Carry bits at masked nodes by union through β. A marked application marks the result root, a marked binder marks argument and result roots, and a marked variable marks its replacement. Other bits travel with their nodes. The exposure property of the masked term is unchanged by an underlying step with this transport. Outside masks, use substitution and the independence just noted. At a masked operator the old hole spine becomes a result hole. Under a mask the change is covered. This uses β-invariance for the unmasked exposure, which follows by confluence and completion of a forest. The bit transport commutes with union. It has labelled confluence by parallel substitution and complete development, with the bits on each node joined by union. In detail, substituting for a variable prefixes its bits to the argument root. At a redex prefix the binder bits there too, and prefix application and binder bits at the contractum root. These operations commute with further substitution, since any bits added at the root of a redex also reach the root of its result. This is the [labelled reduction rule](labelled-cut.md) with bits in place of words.

Replay the individual witnesses in the filled term, carrying all bits. At each endpoint that group's bits are in data. This persists at a further finished endpoint by the old-wrapper property and the rigid outer pair. Join the finitely many labelled paths and finish again. All the bits are now in data. Mask their union and use the mask property back to the start. One may then restore the original variable names. Only this one level is required. No assumption is made about all prints supporting a deeper exposure.

## 3. A theorem about open equations

Fix H P = P. Let T have finitely many groups of variables zᵢₛ. On its ith axis substitute P in all groups except i. Require that on each axis the result be either

* active, a chain of dᵢ ≥ 0 steps ending in a single bare zᵢₖᵢ, or
* inactive, a chain of dᵢ ≥ 0 steps ending in P.

A step from child U has form λp.p L (J U), where L is arbitrary. Local names in U are allowed. J always receives U by capture-free substitution.

Require at least one group, allowing all to be inactive. Require T(P,…,P) = P. These are open β-equations on the axes, stronger than tests of all closed instances. Let uᵢ denote the actual closed filling at the indicated variable of each active group and V the value of T on the entire tuple. The unselected inputs are unrestricted. Put m = max dᵢ over all groups. Then

    Dⁿ([V] − [P]) = ∑ᵢ D^(n−dᵢ)([uᵢ] − [P])                  (n ≥ m).        (1)

Sum only over active groups. Moreover, if V = Hᵐ w, **at most one** uᵢ differs from P. If one does, V = H^(dᵢ) uᵢ. Otherwise V = P.

In particular at a periodic V all selected inputs are periodic. An input different from P is the predecessor of V at distance dᵢ on that orbit, by cancellation. This proves the stated rule at fixed points. If the selected inputs are fixed but two or more differ from P, (1) gives an obstruction even to agreement with an arbitrary forward shift of a different mixture. Indeed for large n the value of Dⁿ[V] is

    [P] + ∑ᵢ ([uᵢ] − [P]).                                              (2)

It does not change on replacing V by Hʲ V and using n ≥ m+j. Relative to the same P, different multisets of non-P selected answers have disjoint forward orbits. Neither direction of this last argument tests fixedness of V.

### Proof

Proceed by induction on m. If some axis gives a bare variable, run weak head reduction on T openly. The run cannot diverge since the indicated instance reaches its variable. A binder is impossible. A head in another group would persist on its own axis, impossible there unless that axis is also terminal with no operands. In that case T already gives that other variable, contradicting the first axis. A head in the indicated group must be exactly the chosen variable with **no** operands. Thus T is that variable and no other group can be active. Both conclusions follow.

At m = 0 with only inactive groups, all axes equal P so T equals P by perpendicularity, detailed below. Otherwise assume all active depths positive. Use §2 to expose a common pair and finished right forest with payloads Bⱼ. Substitute I for p,a in the payloads, obtaining expressions Eⱼ in just the grouped variables. The subtraction terms are fixed. On axis i the score before the subtractions is

    [Uᵢ] + the multiset of subtractions,

where Uᵢ is the child on that axis, with the same closing of the local names. At an inactive axis of depth zero use P = H P and put Uᵢ = P. This is an equality in the free abelian group **on open classes**. All children equal P at all P by taking the score there. On an active axis the child still contains a bare variable at the bottom of a chain of length dᵢ−1. It cannot equal a closed term. Indeed every exposed list preserves that old wrapper. Equivalently, comparing with a closed term at the outer pair would give a closed score equal to [child] after opening the right field and closing the local names. Descend until a bare variable would equal a closed term. Whenever Uᵢ is nonclosed up to β, there is exactly one position j(i) where the ith axis of Eⱼ equals Uᵢ. All other positions are closed up to β on this axis. An inactive axis can also have a nonclosed child through a left field lower down. Assign its position in that case too. For Uᵢ equal to P all positions are closed on this axis.

Whenever a position is closed on an axis it equals **its own** all-P value on that axis, by specializing the remaining group. This avoids any inference about the ordering of equal multisets. At every selected position the all-P value is P. At an unselected position the whole expression Eⱼ is constant. We use [perpendicularity](depth-observations.md#1-one-open-test) for exact answers. For each group lift a reduction on its axis to a closed representative. On the open term this leaves occurrences of that group only below spines headed by other groups, since those are the only heads supplied by the substitution. Continue to a common open reduct. The coverings persist since free heads cannot contract. An outermost occurrence of any of the group heads is impossible. This gives a closed term, identified by specialization.

At each selected position j, the groups assigned to it retain their status in Eⱼ with depth reduced by one. All other groups there are inactive with depth zero. This includes the possibility of only inactive groups. Write Vⱼ for the actual value there. Subtract the all-P score to get

    D[V] − [P] = ∑ over distinct selected j of ([Vⱼ] − [P]).                (3)

Applying D another n−1 times and using induction proves (1).

If V = Hᵐ w put Y = H^(m−1) w. Then D[V] = [Y]. If Y = P, comparison of coefficients in (3) gives Vⱼ = P at every selected position. Otherwise exactly one gives Y and all the others P. Induction applies even in the changed position, since the remaining maximum there is at most m−1. At an unchanged position no uᵢ can differ from P, as the induction conclusion and H cancellation would then force uᵢ = P. At the unique changed one (if present) some active uᵢ must differ and Y = H^(dᵢ−1) uᵢ. This proves the stronger image assertion. In particular the asserted conclusion for arbitrary inputs uses induction at the individual slots. Signed counts at level m alone would not justify it.


## 4. Overlaps and actual reductions

Allow a finite set of labelled places in E, a label usable more than once. At all P let E give P. Use a nonempty finite cover of the places by nonempty subsets A. In each test fill the places of A by a **single** free z and all others by P. Suppose the open answer is a chain to z of length d(A).

**One place per set.** There is a subset K of the places meeting each A exactly once. A selected place s has one depth dₛ, equal to d(A) for **every** A containing s. Conclusions (1) and the image assertion hold with one contribution per place in K, counting a shared place only once, and m the maximum supplied depth.

First split the variables on just A. Join its one-variable test to its chain and complete all the old right forests on that path. From the chain side each old wrapper retains its argument once up to reduction. All other payloads at that layer descend from closed prints. The terminal z is still bare. From the test side one may rename the occurrences of z independently by initial place before replaying this forward path. Identifying free variables created no β-redex. At the endpoint the only changes are in left fields and at that one terminal. Local binders were chosen apart. Reconstruct the chain up to conversion by the same forest expansions from inside out, using the changed left fields and terminal. In particular no local binder of J was introduced into its supplied child by the renaming. This gives a chain on independent variables with one selected place.

Now read each singleton with all other places P. The selected one is active of depth d(A), every other one in A is inactive of at most that depth. A singleton cannot have incompatible readings. Open the pair steps and use the right scores, closing the local names by I. Since P = H P, any inactive chain can be extended at its terminal. A bare variable cannot equal another variable, a binder or P. Thus selected status and active depth agree in every set containing the place. Apply §3 to all singletons. If several inactive depths are available use any one from the tests.

It is important that inactive chains can have positive length. For the constant base F = λt.I use P = ⟨I,J P⟩ up to β. The term

    ⟨I,J(⟨π₁ y,J x⟩)⟩

has a two-step diagonal ending at the selected x. At x = P the outer right field can still vary with y, by injectivity of J. The inactive singleton at y has its variable in a **lower** left field.

### Getting a chain from a history

Take a closed marked application in one of finitely many phases. Require every internal step to leave one marked non-abstraction phase, or to give a context of successor marks which on filling those marks by one fresh z equals H z openly. Count the latter as one generation. For the applications below there is one successor. Outside steps copy and erase marked occurrences by substitution. No marked phase can supply a binder to an exterior step.

At any reduct, replacing all surviving phases by distinct free names gives an open chain ending in a bare name at one site, of length its generation. Initially the chain is just the variable. A phase change preserves the reading. At an unfolding substitute the new readout at that site. If the site was the terminal this adds a step by H z = ⟨F(π₁ z),J z⟩. Otherwise only left fields can change. Several successors of one unfolding can be separated by the splitting argument above. At an exterior contraction first keep the old names on all copies. The open contraction preserves the chain equality. Join and finish as before and replay with distinct names on the new sites. The selected name comes from a copy of the old terminal, retaining its generation. This proves the assertion even when the path worked inside an operator before supplying its arguments. An empty set of survivors would contradict the chain equality.

Take ordinary paths to one R from calls giving P. Suppose their surviving sites coincide or are disjoint pairwise, with the values there all P up to β. In R make a place at each distinct site. The sets of surviving sites cover the places. The preceding assertion gives the test on each set, since filling other places by P restores their β-values. We therefore get §4 at the **actual R**, without any continuation from R, generation padding of the inputs, or decision about whether an input is fixed. Even the union of all such histories to a given R can be used when this positional condition holds. Take one path for each of the finitely many sites in the union. Any further path on those places has to agree by the singleton test. This last union need not be computably recognizable.

## 5. Examples and limits

For the binary family take the literal [A151 §2](regular-separation.md#2-fixed-points-indexed-by-binary-words) at H, including the normal code of the exits. Briefly, Wₛ is a normal program, Lₛ a normal word and

    Vₛ = λv p.p Lₛ (v v Wₛ),     Zₛ = Vₛ Vₛ,     Sₛ = Zₛ Wₛ.

The match gives Wₛ Lₛ x = H x at free x. A mismatch with Lₜ gives the low or high exit according to the order. Mark **Sₛ**. Its sole redex Zₛ contracts to give ⟨Lₛ,Sₛ⟩ Wₛ, and ⟨Lₛ,x⟩ Wₛ = H x openly. On a reduction every old Zₛ mark has the immediate Wₛ operand until unfolding. The whole marked calls for different words cannot nest or coincide, since each contains only its own redex with two normal halves.

For example replacing the second Vₛ alone by Vₜ at such a site gives the new value

    Vₛ Vₜ Wₛ = Wₛ Lₛ (Zₜ Wₛ) = H (Wₛ Lₜ Sₜ).

A fixed exit therefore gives that exit. The theorem also covers replacing either or both halves, the operand Wₛ or the whole call independently at each marked site. Distinct words always select distinct places. Different paths from the **same** word may overlap. The contribution from a shared selected place is counted once. Two demands for incompatible fillings at a shared position cannot be imposed on one term.

The [bare calls](replication-rate.md#1-calls-and-two-ways-to-use-the-input) with normal tags also have the required unfolding. The [phase clocks](fixed-input-tests.md#the-operation) do so after the initial sequence of single-redex phases. The new result gives selection for either family without imposing any lower bound on the number of H applications at a site.

If all sites on one history are given the same fixed Y, with all others unchanged, the value is Y. This follows by replay from the initial phase, using H Y = Y at each unfolding. In particular the one-change rule is sharp. In contrast, changing two disjoint histories to fixed targets different from P gives no input to a classifier promised only fixed terms. Forward application of H cannot repair it, by cancellation. Even perfect classification on **all** fixed inputs would leave this case uncovered.

The shifting zeros in [A151 §5](regular-separation.md#5-the-proposed-general-separator-is-false) defeat an argument based on finite states of individual halves. We never assign such states. Formula (2) uses exact β-classes after the changes. It is consistent also with [the example defeating every binary spelling](binary-spellings.md). Changing the presentation preserves counts and need not preserve the values of binary calls. This proof does not require two particular words to collide in an infinite example. At any finite count collisions among arbitrarily many distinct words follow by pigeonhole.

### A literal collision and an invalid double change

Here is a separate ordinary instance using just one repeated link. It tests the raw rule without assuming an unproved finite count. Use Church numerals τⱼ for j+2. In the following formulas f₀,g₀ are the two normal generators of A123 with receiver a and with the indicated endpoint programs containing h. The index letter is t.

    R = λq d u z i j w.d d I w              Vⱼ(h) = λv.v R h τⱼ (v v)
    front(t) = t I I V₀(h) V₀(h)           back(t) = t I I V₁(h) V₁(h)
    D₀ = λh i x.⟨I,λa.i f₀ f₀ g₀ 0 (a x) (i g₀ f₀ g₀ 0)⟩
    H₀ = D₀ D₀ I                           Uⱼ = Vⱼ(D₀) Vⱼ(D₀).

The numerals, R and D₀ are normal. The first step at Uⱼ is its only possible step, giving Vⱼ(D₀) R D₀ τⱼ Uⱼ. The remaining eight head steps give H₀ Uⱼ with the last argument intact, also with a fresh variable there. H₀ x reaches ⟨I,J₀ x⟩ with literal list J₀ having h = D₀ in the generators. At every index the two prints reduce to U₀,U₁. The tail expansion from the initial U₀ payload and the front expansion from U₁ give a common pair. Its right forest has root payload U₀ and one child carrying U₁. So U₀ = U₁ = P₀ and all print links are redundant. The score and selection proofs apply to H₀. This example does **not** use §1's periodic enumeration or claim the count of its constant first field.

For j ≥ 2 the Uⱼ are all different from P₀ and from each other. Every reduct of Uⱼ contains an inherited literal Uⱼ by §4. From any Uₖ we have cofinal finite displays with leaves among Uₖ,U₀,U₁. In one wave perform the A123 complete blocks at the old forest nodes and tails and unfold each old leaf to the initial pair and forest above. Finish the newly printed terms just to their indicated leaves. This extends a complete development, since the old leaf has just its root redex and the other old redexes are the generator redexes. Iterating is cofinal by [the development argument](finite-without-return.md#cofinal-finite-forests). A closed Uⱼ occurrence in a display can only be an entire leaf. Generator and numeral pieces are normal, exterior redexes have the local a free and the leaf redexes have normal halves. This proves the separations by confluence.

Change the two marked calls of the displayed common pair to U₂ and U₃. The score of its right component becomes [U₂]+[U₃]−[P₀], impossible for any H₀-image. Either change alone gives its corresponding fixed answer. The [literal traces](../results/cross-readings/check.json) check the common endpoint and placement. Distinctness and failure of image membership use the preceding unbounded arguments.

## 6. What finite feedback can do

Use a finite directed graph. At a vertex v its value is given by an expression of §3 or §4 in the values on its outgoing edges, with the **same** P throughout. A leaf has a supplied value. H itself is an allowed unary vertex. Use only the selected edges to form the dependency graph, retaining multiplicities of different selected places even when they lead to the same child. A solution of these simultaneous equations consists of ordinary closed classes. No particular fixed-point combinator for solving the equations is prescribed.

If the root value is fixed, all vertices reached by selected edges are fixed. At a P vertex all selected children give P. At a nonleaf with another fixed answer Q there is exactly one selected child giving Q, with the others giving P. Thus Q must either reach a supplied Q or run forever and enter a **simple cycle which is a whole strongly connected component**, with just one internal edge per vertex including multiplicity. Indeed all vertices in a component containing a Q vertex give Q, since no P vertex can reach Q. A strongly connected component with an internal cycle and just one internal successor per vertex is that cycle. The argument also works for a periodic answer by following its non-P predecessors along its orbit.

In particular, allow arbitrary fillings at the unselected inputs of a certified expression, including terms invoking the whole system at other arguments. Keep the expression and its axis proofs fixed. If every cyclic component of the selected graph branches internally, every fixed root is P or already supplied. In an acyclic expression, two evaluations giving distinct fixed roots already give distinct fixed values at some common selected leaf, by descending at a disagreement. With feedback, the corresponding disagreement can also run around a simple component.

A unary vertex v = H v shows exactly why this does not bound all fixed classes. It admits every answer, not only the one generated by a particular recursion. Nor can one discard the restriction to selected operations. Already λz.π₁ z applied to a chain can read its completely arbitrary first field. For example ⟨L(x,y),J x⟩ at both inputs P gives P whenever L(P,P) = π₁ P. Its right component gives no restriction on how L can act at other inputs.


## 7. A test using a formal fixed input

Here is a way of obtaining the open chains without having the reductions of §4. Introduce a formal constant c with c → H c, as in [the formal two-axis test](axes.md#overlapping-groups--approach-before-proof). Keep β as the only other reduction. This is just a hypothesis on **proofs**. The conclusions about ordinary terms below use pure β.

Suppose the unary closed term E satisfies E c = c in that calculus. Then there are effectively obtainable integers N ≥ 1 and b ≥ 0 with

    E(Hᴺ z) = a chain of b+1 steps ending in H^(N−1) z             (z free).    (4)

Consequently on **every** x in the image of Hᴺ,

    E x in the image of H^(b+1)   implies   E x = Hᵇ x.                         (5)

Indeed for a chain of r steps in the image of Hʳ, compare with the r literal layers of the iterate, reading the right payload each time by J cancellation. This recovers its rth predecessor. In particular every closed E passing this test and carrying complete orbits to points on complete orbits acts there as one common **nonnegative** power, even on the nonperiodic points. Agreement only on all fixed inputs would not supply the proof at c.

### Cutting a formal proof

Parallel β with the extra expansion of a constant has the diamond property by complete development. The extra rule has a closed right side, commutes with substitution and has no overlap at a β root. Take a join of E c and c. On the first arm fill a residual of c after k expansions on its ancestry by H^(N−k) z with N above all such k. Each expansion respects this reading and each β-step replays. We obtain a reduct of E(Hᴺ z).

Independently, on the second arm read the occurrences of c at the join as distinct variables. By the one-history argument of §4 this gives a chain ending at one of those variables. The argument applies to a constant as well as to a non-abstraction phase. Substitute the first reading at each position. This gives an open β-chain to z of some length d. By exposing extra iterates at z, increasing N by r increases d by r. For a fixed N the length is unique by the right scores down to a bare variable. This alone would allow negative d−N. Once the join and N are known, one can also find d by searching ordinary open β proofs of a chain.

### A layer cannot be removed

We show more generally that if E(Hᴺ z) equals any chain of length d to z, then d ≥ N and (4) holds with b = d−N. Expand Hᴺ z into nested pairs, with first entries Fᵏ(π₁ z) for the successive remaining heights k = N,…,1. This is valid by the pair projections. For each J use the literal list abstraction with its input installed. Take a common reduct with the target chain and finish its d right forests, following their old payloads to the bare z.

Follow this occurrence back on the E side. It cannot come from a first entry. Each z there is permanently the operator of z (λu v.u), whereas the designated occurrence is bare, at the root or the operand of its wrapper. E itself has no free z. Thus it originates inside the N **bodies** of the list abstractions on the right, each starting as a level-zero stage. All N persist as strictly nested subterms above this occurrence.

Here are details of persistence. Such a body remains a reduct of the stage at an arbitrary receiver, since substituting for the list binder just supplies that receiver. Every such stage has infinite weak head computation, independent of the receiver. It cannot supply a binder to an exterior contraction. While tracking a chosen descendant of z, copying keeps the containing body together. Within a body the old whole field a U may undergo arbitrary computation when a is replaced. It remains at a proper position of the stage exterior, even if its root fires. For a local check regard whole fields a U, a E(t), a D(t) in the A123 notation as opaque of sort B and index pieces as opaque of sort I₀. Use sorts R for stages, T for tails and the following finite application table for partial applications.

    f₅ takes f₅,g₃,I₀,B,T successively to f₄,f₃,f₂,f₁,R.
    g₃ takes f₅,g₃,I₀ successively to g₂,g₁,T.
    R takes T to T.

Give the visible binders of the two normal generators the corresponding f and g sorts. Their bodies check directly, with occurrences of the whole field parameter used at sort B. No binder is introduced at R or T. The table is preserved by substitution at visible contractions, including under pending binders. External names occur only in opaque pieces. Substitution into a piece and reduction inside it retain that piece as opaque. In particular neither B nor I₀ is used as an exterior operator, nor can B be the whole stage of sort R. Follow just the ancestry from the supplied old field. Each enclosing stage stays strictly above that field's surviving contents. The inner marked stage in turn cannot supply a binder, so cannot be consumed from outside its own body. This proves the nested assertion without assuming any normalization of the opaque fields or of the skeleton.

On the completed target path a marked body can only be a **level-zero stage at one of the d layers**. This is the [applied-body arity check](contractive-tails.md#3-when-the-outer-binder-can-be-used). Pair and wrapper heads, binders and the bare variable have weak head forms. A proper stage prefix can reach a binder. A nonempty tail application has six operands at its displayed binder head. At a head stop of the source stage there are five to one, and the restricted suffix preserves arity. A base tail has no selected variable. A full stage has five, forcing a block boundary and index convertible to zero. A child stage has positive index. This leaves just one possible place per layer. Thus d ≥ N.

### The first matched layer

Number the target layers from one. Let the outermost of the N marked bodies occur at layer q. The body supplied on the source side is the one for J(H^(N−1) z), possibly at a substituted receiver r. Use the enclosing target list variable a. At the block boundary the surviving first generator with receiver r reduces to the prescribed generator with receiver a. In its body the field at a fresh index t is protected by a variable head. It follows that

    r E(t) = a E(t)

for the first endpoint expression E(t) of that generator, with t fresh for r. Here E(t) is the local print notation, independent of the unary map. This uses only the literal first generator forwarded at every full block. The list includes the diagonals on Ω and Ω I, where Ω = (λx.x x)(λx.x x). Specializing those indices gives r Ω = a Ω and r (Ω I) = a (Ω I). Lift a reduction to a Ω through the inert Ω. Its mark cannot disappear, since the second instance would also give a Ω. Its only possible surviving position is the final operand. Thus r v = a v with v fresh. Weak head evaluation gives r = a or r = λv.a v by pure β. This is the [receiver argument](contractive-tails.md#identifying-v), used with any other local names still free. With an unapplied list the same comparison just uses r = a.

In both cases the original stage at r equals the stage at a, since the receiver occurs only applied to fields. Comparing its score with the target forest at q gives the child H^(N−1) z there, up to open β. In doing this comparison one may keep all the surrounding names free. The old source field had no such names before any outside substitution and the occurrence of z is free throughout. The target chain below the matched layer therefore has length N−1 by uniqueness. Thus q = d−N+1, proving (4).

The integer b in (4) is independent of the chosen proof, by the length comparison at a common larger N. This is a restriction on what a proof can do on actual orbits. It does not assign a computable phase to arbitrary fixed inputs.


## 8. Overlapping formal tests

In §4 now require just E_A(c) = c by a proof with c → H c, where E_A denotes a one-variable test at A. The all-P baseline follows by interpreting c as P. The variable need not be a protected seed. For a finite cover take one N large enough for §7 on every set, and apply §4 to the expression with Hᴺ at each place. We obtain exactly one selected place per set, consistent on overlaps, and a nonnegative integer bₛ there. In particular E acts as follows.

* Fill each place by an arbitrary point wₛ with N predecessors. If the value is fixed, each selected wₛ is fixed. At most one differs from P and the value is that one if present. Indeed write wₛ = Hᴺ uₛ and apply §3. For the image conclusion at periodic values, a selected exception gives H^(bₛ) wₛ.
* For fixed fillings the multiset identity (2) holds with the selected wₛ. For less than fixedness, let all the wₛ be on complete orbits and write wₛ(t) for their position after t steps from wₛ, allowing negative t by cancellation. For all large n,

      Dⁿ[V] = [P] + ∑ₛ ([wₛ(bₛ−n)] − [P]).

  This follows from (1) with depths N+bₛ. The actual predecessor need not be computable by a closed λ-term.

Thus, for example, for any finite family of formal units in the [sense of the overlapping test](axes.md#overlapping-groups--approach-before-proof), the family on its union has a simultaneous solution to the equations

    ∑ₛ∈A kₛ = 1      for every unit A,        kₛ ∈ {0,1}.

Here one takes only the sites in the union and fills any others by P. In particular no three sites support all three two-element subsets as units. If two units select different sites, changing their union uniformly to another fixed answer makes the result nonperiodic. If they select the same site this conclusion does not follow. We have not derived this restriction from tests limited to actual closed fixed inputs.

**What remains.** The extra equations of §7 are proof hypotheses and there is no interpreter sending arbitrary closed fixedness proofs to the finite graph of §6. The formal unit and raw mark tests both stop at an unrestricted use of the first component. A next question is whether the action of such a use on a complete orbit, when its result has arbitrarily many predecessors, can be controlled without carrying a proof at c. A pointwise claim about arbitrary observers would already fail for constant maps. The full spectrum remains open.
