# One finite class containing all directed open returns

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7833218974) · [More general test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7833320770) · [Review and controls](../reviews/directed-fibres.md)

Suppose the free unary head f repeats a call after r outputs. A forward proof

    P(f) →* fʳ(P(f)),       r>0,                                      (1)

may consume many copies of the stored program and perform arbitrary work under binders. Even **all** these programs together can give the same fixed answer p at one closed β-injection F. This can happen when exactly **two** β-classes, both fixed, have complete histories in the class of p after identifying all closed zeros. There are still injections into fixed classes and cycles outside that class.

In fact the result covers a larger computably enumerable set. For example use arbitrary terms s and Φ, with

    D = λd s.f (d d (Φ s)),      P(f) = D D s.

A step on this stream need not repeat the starting term even up to β. With Φ=Ω and s=I the successive tails are all inequivalent at free f. They will all give p at F. The centre also includes the [previous guarded calls](passive-fibres.md#2-changing-the-releases), which use the internal implementation of F.

The point is to test which information about **captured arguments** could obstruct a finite count. Here even arbitrary changes inside operands never visited by the entire unary computation are allowed. The argument supplies a finite test for exactly which initial positions are visited on this promise. No claim that a general fixedness proof is directed is made. The total count in [TLCA 25](../research/problem.md) remains open. Results below are ordinary proofs. The separate [Lean tests](../experiments/captured-arguments/directed_lean.py) check parts.

## 1. Statements and conventions

Use pure β on finite terms, with no η step. Let P have at most the variable f free. Iterate weak head evaluation to a display of f with just one operand. Then start at that operand, with its environment and an empty stack. Call P productive if this continues forever. These computations are on **open** terms. Run the ordinary unshared machine. At an application push a closure and enter its operator, at a binder pop and extend the environment, and follow one binding per lookup. Retain full original addresses on closures. A visit is dispatch of a node. A push visits the application, without thereby visiting the operand. The segment numbered j starts after j outputs and ends at the next display, including the visit to f. A finite unary prefix can equivalently be observed by reaching fⁿ T by β-reduction, by weak-head factorization and confluence.

In the **pruning** keep exactly the visited nodes in the original syntax, using de Bruijn indices. Replace each maximal remaining subtree by a hole. A visit requires a visit to all its syntactic ancestors, possibly earlier when a closure was saved. In a productive term every kept application has a kept operator. Holes may occur under binders. Supply them independently with any terms in their respective scopes, with no other free name than f. This keeps every visit address, since each finite segment uses only the retained instructions. In particular the result stays productive.

Say that P has a certificate of period r if it is productive and

    P →* fʳ Q,      r>0,      Q and P have the same pruning.             (2)

The phrase “period r” describes this proof, not equality of the tails. In §2 this definition becomes an **existential finite test**. Write C for all programs β-equivalent at free f to some program with such a certificate. The following conclusions hold simultaneously for one F for each m≥2.

* F is a closed injection on the closed β-classes. Every P∈C gives P(F)=p. This includes every (1), at any period, and all its independent fillings at unvisited positions. It also includes every instance on arbitrary parameters of a forward law

      P(f,s) →* fʳ(P(f,Φ(f,s)))                                       (3)

  proved at free f and a free tuple s, with r>0. Here all substitutions for s are allowed to involve f. The program Φ can itself compute with those parameters. Indeed on fresh s iterate (3) by substitution to get arbitrarily many unary outputs. Every finite segment on those same fresh names must therefore end in f. Dispatch of any parameter, with any pending stack, would stop at that free name instead. Up to and including each successive display the filled execution consequently follows identical dispatches, storing different closures in place of the parameters but never entering them. This proves the claim by induction on the finite prefixes, including when a stored closure is itself the next operand. The two ends after removing the r displays therefore agree in pruning.
* Put R equal to the least congruence over β equating all closed zeros. A zero has no abstraction reduct. Write D(F) for the intersection of all closed power images, equivalently here the classes starting complete predecessor histories. With p and m−1 further distinct fixed points Xᵢ we have

      D(F) ∩ [p]ᵣ = {p, X₁, …, X_{m−1}}.                               (4)

  Already the single additional equation Ω 0̄ = Ω 1̄ suffices in place of R. As in [the earlier example](passive-fibres.md), count β-classes inside the indicated set. The operator still gives p on every specified earlier rotating, Turing, parameter and delayed guarded program. Finite bit tables can be retained.
* There is a total computable bound B(H). Suppose L is p or a name in its specified spelling. If L →ᴴ U by H parallel β-rounds and y reduces to a term obtained from U by any disjoint replacements of closed zeros by closed zeros, then

      y unlisted and y ∈ im Fⁿ  imply  n ≤ B(H).                         (5)

  Here unlisted means outside the finite right side of (4). Each round can contract any subset of the redexes present at its start, inside first. No bound on the y path is needed. The single-edit quadratic **lower** example still applies. We make no quadratic upper claim for this larger set of programs.
* For every positive r there is a closed injection of the closed β-quotient into pairwise disjoint cycles of exact period r elsewhere. None of their points is P(F) for **any** productive P, even one without a certificate. In particular the total count of fixed classes is infinite.

For the divergent example above let Tᵢ = D D (Ωⁱ I). The successive last operands Ωⁱ I are distinct by rigidity and confluence. In a common reduct of Tᵢ and Tⱼ, before supplying the last operand it is still that literal term. After supplying it the head is f with one operand, and the operator of a pending call cannot become f, since D D reaches a binder. Thus for i≠j a common reduct must give a strictly smaller common reduct of Tᵢ₊₁ and Tⱼ₊₁ by exact head factorization. This is impossible.

## 2. A finite test for all visits

Fix a finite reduction P →* fʳ Q, r positive. For each position a of Q take the **word** W(a) of positions of P given by inverse deletion along this path, at that occurrence below the r heads. In particular different copies of an operand are kept separate. Use the [word calculation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/diagonal-choices.md#4-from-a-fixedness-proof-to-linear-equations) on actual runs.

For clarity, for a single contraction assign a singleton containing the source position to each retained node and each copied node. At the root of each substituted copy prepend the replaced variable occurrence. At the contractum root prepend the original application and its binder, in front of any such lookup. Compose by concatenating words through the finite steps. When the application is entered, its push and pop are consecutive. The copies of the operand are entered by exactly the indicated lookups, with the stored environment, including lookups reached by later descent. No other visit changes. In the reverse comparison every dispatch of a retained position has just these additional visits in the original run. Reductions inside a never-entered subtree contribute nothing. In the unshared machine there is no compression of chains of lookups. Applying this rule to a whole segment after the r displays gives

    visits(P,j+r) = W(visits(Q,j)),                                    (6)

whenever Q produces that segment. The r earlier applications on the target path are excluded. Each descent starts at the saved closure, so those applications do not introduce extra dispatches in this segment. If a step is internal to unused code, its new letters are never consulted in (6). This is a statement about one given reduction. It does not assign a predecessor to an arbitrary captured operand in an unrelated history.

Check the following finite evidence.

1. The first r segments of P terminate successfully. Take S to be their set of visit positions.
2. Give a finite E containing S. At each a∈E, P and Q have a node at the same address with identical kind, index or free name. For every a∈E every letter of W(a) belongs to E.

Then all segments exist and those of P and Q agree as words of addresses. For the first r segments use 1 and agreement on E. Inductively segment j+r in P exists by the observed segment j in Q and (6). Its positions stay in E by 2. The path to it, including all captured environments, therefore replays on Q. Conversely when (2) holds, taking all visits in P as E passes both tests by (6).

In fact the exact support is the closure of S under the finite rule a ↦ letters of W(a). Every finite iteration is justified by (6) and the equality of segment words. Each visit is obtained this way by induction on segment number. Hence we can compute the support and **a finite number of segments covering it**, for instance r times one plus the number of positions of P, by breadth-first iteration. The search for the certificate can instead start by following the rule, rejecting a mismatch. Only successful finite data are needed for enumeration. These steps do not compute the unvisited parts of an arbitrary productive program.

## 3. Stability under reduction, masking and specialization

### Prunings and developments

Write star for one complete parallel development. The following facts also explain why only a promise on the open program is needed.

* Equal prunings can be advanced through any specified forward path on one side, obtaining equal prunings by a forward path on the other. For a step at a never-visited root, skip it. If the root is visited, the operator binder is visited, so do the corresponding contraction on both sides. All visits after contraction come from visits before by deletion. The corresponding bound occurrences still refer to corresponding binders. Substitution copies or removes unused pieces without bringing any such piece onto the path. This is the [pruning simulation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/diagonal-ranges.md#2-what-can-be-changed-without-being-visited) specialized to the single unary path.
* For star we can use the **actual full development on each side**. Order all initial redexes deepest first. On retained nodes the same roots are selected, since a visited application visits its operator. All other selected sites lie inside unused pieces. One can first develop those pieces internally, then process retained roots in a common inside-first order. None of the internal steps can create a redex required in the old selection. Newly unused sites may be developed independently. Equivalently, contract the common old sites in the syntax with opaque holes, allowing the holes to carry their separately developed fillings through substitution. By deletion none of these fillings is visited in the result. In particular star preserves equality of prunings, without forcing identical contractions in the unused subtrees.
* Arbitrary new fillings in P of (2) give a new certificate. Simulate its path on this altered P. The r displayed heads and applications are retained, and the rest has the same pruning as Q. This yields (2) again. In particular, one can project a path to retained contractions by this same simulation, skipping steps at omitted sites as the path proceeds. One must not demand the old partners or a literal (1) from the changed text.
* If P satisfies (2) then star(P) satisfies (2) with the same r, since star(P) →* fʳ star(Q) by [monotonicity](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/finite-without-return.md#cofinal-finite-forests). Here f is free. Any literal leading fᵏ can be stripped from a certified source. Its partner Q starts with the same literal fᵏ by pruning. Reductions below a rigid prefix are entirely in its operand. Removing that prefix gives another certificate of period r.

In particular C is closed under taking tails. If P is certified and P =β fᵏ T, take a common reduct and advance to star iterated sufficiently many times from P. On the branch from fᵏ T none of the displayed heads or their applications can change. Thus the result has literal form fᵏ V with T →* V. Strip this prefix as just proved. The same conclusion holds starting with any member of C. This uses no extraction of a literal directed return for every representative.

### Installing a protected argument

Write F for λz.F[z] where F[z] is the literal list layer of [the previous construction](passive-fibres.md#2-changing-the-releases), with the further instructions of §4 below. Each layer uses z once, under its protected pair. For a certified text first replace f by λx.f x, obtaining P⁺. Then P⁺ →* fʳ Q⁺, using substitution of the path and contracting the r new prefix applications. The two prunings remain equal. Each display now pops the new binder against the one argument, then presents f with an operand whose entry performs a lookup to that saved argument. All other old visits agree. At the actual operator F this preprocessing preserves β by contracting λx.F x internally to a renaming of the literal abstraction F. There is no general η equation.

In P⁺ and all its reducts every f has an immediate parent f T, possibly in a larger application. The insertion is global, even in unused code. This holds initially inside λx.f x. An f T root cannot contract, and substitution can only retain, duplicate or erase the f together with that parent, also when the new binder itself is contracted. At a **visited** such site there can be no further syntactic operand, as that would leave at least two pending arguments when f is displayed. On the pruned syntax each f T is consequently a unary constructor for this calculation. Replace it by the inlined layer F[T], recursively on T. One can do this by finite reductions after substituting F throughout P⁺. Omitted subtrees may be installed as they actually occur.

This restriction is needed. In general taking star does not commute with inserting the binder F. An occurrence (f x) y would create an extra redex after inlining. The computation below allows such a change in **unused** syntax.

### A wave on the installed program

A layer Fⱼ[z] is the age j expansion on a free argument of [the list in Passive fibres §4](passive-fibres.md#4-changing-closed-zeros-at-a-bounded-price). We recall that it has exactly one old argument, inside a rigid pair and its wrapper headed by a local variable. A wave extends star on the open layer and carries that argument once to the next age. For **any** argument A, including one with bound names from outside,

    star(Fⱼ[A]) →* Fⱼ₊₁[star(A)].                                      (7)

Indeed the placeholder is never an immediate operator in Fⱼ. Substitution creates no redex across its boundary. Thus star commutes here with the substitution, and the remaining path is open. No equality with a new layer is inferred by cancelling an arbitrary closed filling.

Start a released P⁺ at local time zero with the inlining just described. At time h use as reference the open text Pₕ = starʰ(P⁺). The following presentation can be maintained by waves extending star on the actual closed term.

* At visited nodes use the pruning of Pₕ, replacing each unary f T there by a separate Fₕ layer around the reading of T.
* The omitted pieces have **arbitrary actual syntax** in the corresponding open scope. Putting a reading into a layer shifts its indices without capturing any names. It cannot refer to binders introduced by that layer. In particular there is no coordination between two copies even from the same omitted site.

Here is the induction. On the open pruning put a fresh letter w in the holes. Every kept application except a unary constructor has matching initial redex status in the installed term and this open pruning. Its operator is neither an omitted subtree nor a complete unary constructor. A kept lambda and a kept occurrence of a bound variable remain the same kind. Take the full developments, using (7) at each unary constructor. In a corresponding contraction, substitution of the developed operand into the developed body preserves this reading. Bound indices are shifted on both sides, the open argument of any layer receives the substitution, and erased, copied or substituted pieces at w are still arbitrary. The two kinds of application that would invalidate this reasoning are exactly the two excluded operators. The [stdin test](../experiments/captured-arguments/directed_lean.py) proves this induction for actual terms, using the predicate Safe before the round and a weaker relation Pack after it.

The resulting open reference star of the pruning has the same pruning as Pₕ₊₁ by the simultaneous star property. No w is visited there. Forget the newly unused parts in the reading. In particular if a unary constructor has become the operator of a larger application in unused syntax it is forgotten with that syntax. The next round starts with the same restrictions. This proves the induction. Each wave is finite, advances all existing list layers at visited sites and extends the actual full development. It need not be just one parallel round.

## 4. The list and the two separations

Use [the construction of Passive fibres §§2–3](passive-fibres.md#2-changing-the-releases), including the separate tagged calls Rₖ(t) for arbitrary k,t and their normal guarded Q built for this new list. The numbers of names and reserved leaf assignments, action links, anchor, switch and private leaf are as there. The ordinary rotating, Turing and parameter calls can be included by their old instructions or simply by (1). Use the latter convention for them, except for the literal U=S₁ in the switch, private leaf and its own release. Add the following instructions at separate addresses.

    ⟨2,I⟩  to  ⟨0,P(F)⟩    for every successful certificate (2).       (8)

These are instructions in the **list defining F itself**. Use a bounded finite description per address, including the step certificate or a trace of its check, with an unused filler on failure. A check at one address never has to decide eventual production or enumerate the actual solutions. As before each entry can be printed by the normal generators and the literal self-numeral construction. For a new release print an evaluator at the numeral for λf.P⁺ applied to the literal F. P⁺ is the preprocessing of §3. Use a decoder with **forward** recovery. For instance recurse by a fixed point on the finite syntax code and a list of terms for its environment. A variable projects its entry, an application builds the two recursive calls side by side, and a lambda builds a lambda over the call with its bound variable prepended to the list. Induction on the code, working under binders without firing reconstructed applications, gives a path to the literal text. In particular the comparison spelling is a productive specialization since the decoder reduces at the free variable to P⁺. For the uniform bound b to the comparison spelling, finish only the fixed operator and evaluator schema on the literal numeral. Build that numeral before the packet binder by the Scott loop. No upper bound on the price of interpreting an arbitrary source code is needed. For the separate cofinal wave construction, after the compulsory pending steps finish the decoder all the way through P⁺ and the inlining of §3. This takes finite but possibly unbounded work in the last decoding wave. Keep the special switch and literal U release unchanged.

The tag-0 **argument** of every new instruction already equals p as a consequence of the whole list. Indeed if P is certified, P →* f T with T∈C by the tail lemma. Thus

    P(F) = F[T(F)] = p,

by the link for a certified representative of T. The second equality uses only realization of that link, with the argument on the right of F. It does not assume T(F) is fixed or equal to p. This also covers every member of C by congruence. Now apply the packet kernel exactly as [before](passive-fibres.md#2-changing-the-releases). Every tag-2 link still connects to the **same** tag-0 vertex in β, each name still connects to its own single vertex and each private leaf is assigned consistently. Hence F is injective, the listed values are fixed and the orphan at b(1) is outside im F. The two paths for the quadratic lower example remain available.

### The names and p remain distinct

Recall the left comparison price d(A,B), the least number of parallel rounds from A to a join with B without a bound from B. At an action of address k against a differently coloured packet, following its field saves at least k+2−b on this price, and we take k+2−b>4. At a literal old packet against a print the extra cost is at most b+1. Against another literal old packet there is no extra cost. These are the [ordered comparisons](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/moving-phase.md#2-which-collisions-are-possible), with leaf colours as in [Repeated inputs](repeated-arguments.md#separation-with-infinitely-many-names). Each new release has default colour. A leaf on an existing key can cross no colour unless its normal bit data change, which cannot occur in a β-join.

For a possible equality of a name Xᵢ to a different name, p, a guarded call or **any productive specialization**, minimize d from a name over all such comparisons. A productive specialization P(F) has first weak-head binder exactly F[T(F)] with T productive. Indeed before f is used, substitution lets the same open head steps run. The first display is unary, and the application of the literal F then exposes its binder. Against a name the endpoint is a binder, so use exact factorization at that endpoint. There is no cost for this change of right source. A guarded Rₖ still costs at most one to pass from its first binder to the literal F layer. All old tag-0 fields of such right opponents are again allowed opponents. The crossing from the name thus yields a strictly smaller comparison as in the earlier separation. This proves separation even from all productive specializations. The argument does not assert they all give p.

### A family that escapes every productive program

Fix r>0. Let H_e denote the guarded layer used in [Passive fibres §2](passive-fibres.md#2-changing-the-releases). Use a new normal program with the label **last**. Choose k with c=k+2 and ρ=c/r>b+3. For each closed t put w=Ω t and

    Qᵣ = λe z.H_eʳ[z],
    N  = λu₁…uₖ d h v.h Qᵣ I (h d Iᵏ d h v),
    Z(w) = I N Iᵏ N I w,          Zⱼ(w)=Fʲ[Z(w)]     (0≤j<r).            (9)

We may use any reduct of w. After c head steps the substitution for d has just finished. Supplying I and w then gives I Qᵣ I (Z(w)). The first binder is H_Iʳ[Z(w)], which yields Fʳ[Z(w)] in one parallel round. Thus these classes return at r.

Before c rounds all that can happen on the left, apart from internal work in w, is a prefix of the sequential head steps. Indeed Qᵣ is normal. The variable e guards each stage and terminal head in every copy and the inner argument is never an operator. In N the two other spines are headed by the bound h. Before supplying d the unused binders leave this normal body unchanged. Inserting d=N also leaves the head h in place. Thus only a single spine redex is available outside w up to the cut. No endpoint this early is a binder. No such endpoint meets Rₖ′(t′), since the early last operand w is a zero whereas every application reduct of Rₖ′ has a last operand admitting a binder. For Rₖ′ every pending weak-head stop has last operand I or the recursive call itself. At a non-binder reduct exact factorization leaves a suffix acting only in the operator and operand of such a stop. Confluence preserves the possibility of exposing a binder in the operand. After the weak-head binder the reduct itself must be an abstraction. This is the [weak-head stop test](passive-fibres.md#unlisted-cycles).

Nor can there be such an early endpoint against a productive specialization. We give details since arguments in an arbitrary productive program need have no normal form. Mark the literal F substituted for f. Mark its whole first contractum on supplying its argument, and the whole next contractum on supplying the local observation argument. Use [the open reading](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/printed-answers.md#restoring-the-free-head) with the actual list here. A mark can be read back as f with zero, one or two supplied operands. On absorbing an operand keep its open reading, including inner marks. Internal steps can be ignored. Copy, erase and substitute in all readings at external steps. With arbitrary arguments the list body after both supplies has an infinite sequence of head steps. Its stage blocks always continue without entering either argument. It cannot supply another binder. The first two kinds of mark are abstractions. None of the three admits a normal form, since even under open binders the stage computation never head-normalizes.

Consequently in an early endpoint every mark lies within the last w. Indeed the other constituents are normal. No whole application on the spine can be a mark either. Every incomplete application prefix on that spine reaches a binder by supplying just its available arguments to I or to the remaining binders of N. The whole application also reaches one by (9). Thus none is an abstraction at that stop, excluding each of the first two mark types. The possibility of exposing a binder excludes the third. Read back the surviving marks within w. The resulting open reduct of the productive P still reaches a binder, for the head calculation in (9) does not depend on the last operand. This contradicts productivity at free f. In particular no bound on the cost of a productive opponent was assumed.

Now minimize d(Zⱼ(w),Y)+jρ over all t, allowed w, phases and Y a name, p, an earlier guarded call or any productive specialization. As before any finite comparison would yield a minimum. At j=0 the early exclusion forces c left rounds. Cut at the actual substitution for d and advance the new left source freely to Fʳ[Z(w′)] with w′ a reduct of w, keeping the remaining budget by the parallel rectangle. At j>0 there is a literal F layer already. The endpoint is then a binder. A productive opponent goes for free to its first F layer by exact factorization. A guarded opponent costs at most one. Follow the left old field. A printed field costs at most b+1 extra to recover and is one of our allowed opponents. An old right field is again allowed. The phase decreases by one modulo r, saving ρ in the weighted price, including at the wrap because c−(r−1)ρ=ρ. This is impossible. Thus all phases are unlisted and avoid every productive specialization.

To verify injectivity and the least periods use the [coincident-wrapper argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/moving-phase.md#aligning-one-layer-without-changing-the-endpoint). At two literal outer F layers on unlisted cycles it strips a layer with no increase in price, since all prints are listed. If phases disagree, cancel common layers by injectivity to get Z(w)=Fʲ[Z(v)] with 0<j<r. Choose the least left price allowing both labels to reduce. Strip the c compulsory steps on the left as above and compare the two inlined powers. Strip j layers. The resulting endpoint is a binder on the left since r−j>0. Bring the right Z(v) to its first binder, paying at most one to remove the guards. Strip r−j layers. This gives the starting comparison at smaller left price.

For equal phases and unequal labels it suffices to compare Z(w),Z(v). At any application stop before the last operand is supplied that operand is a reduct of the original label. After its supply and before the binder the last operand is a reduct of a recursive call admitting a binder. These are all the stops by exact factorization. An early endpoint on the left against a right stop of the first kind equates Ω t and Ω u, hence t=u by cancellation. Against a later stop it contradicts the zero test. Thus again c rounds are compulsory. Advance the left to r literal layers, pay at most one on the right and strip r layers. This contradicts minimality. This proves the last conclusion of §1.

## 5. A computable bound for the enlarged list

Fix H. In each release address k≤H for (8) record the particular certified text P⁺ and its period r. The text and a certificate can be recovered by the bounded instruction check at that address and the finite preprocessing. Take L(H) to be the maximum of H+2 and

    r (1 + size(starʲ(P⁺)))                                            (10)

over this finite list and 0≤j≤H. Count all syntax nodes. There is no assertion about the efficiency of this computation. Take B(H)=H L(H).

### A prescribed forward tree

Continue the specified root through H waves as in [Passive fibres §4](passive-fibres.md#4-changing-closed-zeros-at-a-bounded-price). In a list, finish one block at every old stage or terminal, normalize the keys, advance old pending prints by one compulsory step, leave new prints raw and advance all previously decoded children by a wave. Finish each decoding in its last wave as in §4 of this note. In an old U release or a guarded Rₖ(t) use the earlier waves. For (8) use §3. No new child starts before its decoding. Every wave extends the actual full development by the preceding proofs and therefore gives cofinality at the stated price. More explicitly, from a path of H rounds from L, the endpoint reduces to the result of these H waves by the triangle and monotonicity. In an old layer of age j a decoded child at address k still has age at most j−2k−4. A layer can have age j even if its current occurrence arose recently by copying. The bound refers to the layer's own expansion. All addresses of decoded children in the argument therefore satisfy k≤H.

Replay the cofinal continuation externally at the disjoint closed-zero edits. A mark cannot supply a binder, cannot acquire a free name and can be erased or copied. Skip interior steps in the changed zero. This leaves disjoint closed-zero edits in the chosen tree, allowing separate new fillings in different copies. There is no backward transfer of marks or of ages through a conversion.

At these stops every closed-zero edit to a list away from its old field must be inside decoded data. The [earlier prefix check](passive-fibres.md#a-chosen-forward-continuation) applies with the same normal generators and the same ignored argument before a packet binder. In particular a pending print is still untouched, including its interiors. The code of a new release contains no raw free-running evaluator during that pending interval. The decoder is installed by normal programs and finishes before the age-zero child is recorded. The old argument sits in a normal pair structure with a bound head. There is no larger closed zero across that boundary. For U and the guarded calls the other possibilities are exactly the ones already treated there, including unrestricted changes inside a label.

Here is the additional check for (8). In the presentation of §3 at age j one can edit unused parts freely. **No closed zero can cover a visited node of the exterior syntax** outside a layer. To see this, consider a dispatch at that node on the open computation of starʲ(P⁺), including the actual environment and pending stack. Up to the next display, the same run is possible on the installed syntax when starting with the corresponding closures. If a layer itself is reached, the installed run stops at its binder. Indeed a displayed f had exactly its own one operand. There are no extra pending operands at that stop. The same holds when the starting node is the unary constructor, represented by the whole layer. A closed subterm at such an entry does not use its environment. If it were a zero, no finite list of arguments could lead it to a binder. This is impossible. The argument uses the **unedited** presentation. It proves that edited presentations have the following form.

* Every initial used output position in the reference text has one possibly changed layer G[z] in place of Fⱼ[z]. Its old argument is presented separately, with its own possible edits.
* All visited exterior nodes are kept. Everything in the holes of the pruning remains arbitrary in scope.

This statement does not classify zeros buried inside unvisited syntax. They may contain many additional layers.

### Following the actual old field

Let Wⱼ now denote the classes obtained by these edits on wave trees of age j from p, a name, U, a guarded release with any closed label, or any (8) from the finite list in (10). Only the children in **tag 0** at decoded prints are subsequent roots. W₀ contains only listed values. At that age there is no decoded child. For (8) the only relevant change is arbitrary filling outside the pruning, covered by §3 and (8).

Use [the comparison at a finished shape](passive-fibres.md#what-an-unlisted-predecessor-can-meet). In an unlisted equality

    G[x] = F[w],

the right predecessor w is unlisted. Its unique old wrapper cannot meet a future fresh print or one pending when G was stopped, since these either have the wrong tag or print a listed value. If it meets a decoded changed field, then w belongs to Wᵢ at a **strictly smaller age** than that of the layer. Otherwise it meets the old wrapper, yielding both x=w and G[z]=F[z] on a **free** z. The latter conclusion follows by replaying exterior blocks to the common shape with both coincident old fields replaced by z, omitting their internal reductions. It is not cancellation at a single closed value. At a p or name root the old tag is different, so the jump to a younger field is forced.

We prove, for j≤H, that an unlisted member of Wⱼ in im Fⁿ has n≤j L(H). The base was just checked. Suppose n>j L(H) and j>0. In the first L(H) tests, jumping to a younger field contradicts the induction hypothesis. Thus the old wrappers must agree every time, and every predecessor is still unlisted. For U the first j exposed layers and both stored copies are covered in j+2 tests. For a guarded release after j layers the residual call already gives p with its current label. Both cases are as in the earlier proof.

For (8) consider **one initial presentation** of age j with the marked layers G. Follow the ordinary open machine on the reference text starʲ(P⁺). The edited closed computation up to its next layer has the same exterior steps. A stored operand may be copied, passed through many binders or erased. At a read of a unary constructor the current closed class has the form G[x], where x is precisely the installed reading of the next closure with its environment. This follows by the usual substitution of the actual stack and environment into the expression at dispatch. The only changing operand of an open layer is its separate argument, so substitution does not change G[z]. That display consumes no further operand. If there is no jump, the actual predecessor is x and **that original occurrence's layer is certified openly**, even if the occurrence was copied in reaching the display. Continue at x. No new decoding of G or reduction inside the saved environment has been required.

By §2, (10) covers every visited initial output site, since starʲ(P⁺) still has a certificate of period r. We have consequently tested every G of the original presentation on the pruned syntax. Restore the literal F at all those sites by open equality, using congruence even under local binders. Fill the omitted pieces with their actual syntax, now regarded as terms in the open scopes, independent of f if necessary. We have a specialization of a masked certified text, hence the original edited value was p. This contradicts its being unlisted and proves (5).

Finally, for R-equivalent terms take reducts that differ in disjoint closed-zero edits, by [Repeated arguments §7](repeated-arguments.md#7-an-exact-count-inside-a-quotient-class). A finite path on the p side has some finite H, so (5) excludes every unlisted class in D(F) there. The original leaf links already identify all m listed values using Ω 0̄ = Ω 1̄. This proves (4). The [single changed leaf construction](passive-fibres.md#5-a-single-edit-reaches-quadratic-depth) uses only the unchanged switch, private leaf and U links. It still gives depths at least quadratic in the allowed price for all large prices.

## 6. A converse test for arbitrary operators

Here drop the construction and take **any** closed F. It need not be injective. A closed binary H has the following update law when, for all closed s,x,

    H(s,x) = F(H(s,s x)).                                               (11)

For example, substituting F in an open program with (3) for r=1 and state change (s,x) ↦ (s,s x) gives (11). In this example §1 forces constancy for our constructed list. Below we only assume the law on closed pairs. A complete history means a sequence aⱼ with aⱼ=F(aⱼ₊₁). We say two meet if their forward orbits meet, allowing different nonnegative times. This definition gives the same meeting test after shifting either start to any position in its complete history, by taking further forward steps.

**Theorem.** Suppose H is nonconstant in β on closed pairs. There is a closed zero W, unequal in β to the closed zero W W, such that in the least closed congruence over β with

    W = W W,                                                            (12)

the class of one actual fixed answer p contains a computable sequence of pairwise nonmeeting complete β-histories. One may take p=H(W,a) for a given by Curry's or Turing's choice at W. The choice is held fixed across all rows. Moreover,

* if every H output is fixed, the selected starting values already witness infinitely many distinct **fixed** β-classes there,
* if even one output is not fixed, one can arrange that **none** of the selected values ever reaches a fixed point.

We may at the same time require that (12) preserve any prescribed computably enumerable family of true β-inequalities. In the second case a proper period is not excluded in general. For any positive r with a supplied witness H(s,x)≠Fʳ(H(s,x)) one can also exclude **every eventual return at r**, simultaneously for any computable list of such witnesses. These assertions concern unequal terms in β, even if no finite observation separates them.

Under finite fixed count, H(s,aₛ) is the same p for every s, where aₛ is produced by one chosen fixed point combinator. This follows by the finite-range argument since every such value is fixed by (11). Thus in that case a nonconstant H forces the second alternative at that **one** p, and (12) can still preserve all distinct fixed answers. In particular, finiteness of complete histories in the R-class of that p would force H constant.

### Independent choices from one equation

Choose a relation of protected pairs. Include two unequal H outputs, any desired adjacent or other period inequalities above and the prescribed external list. Use β-closure in each component. There is a closed zero W such that **for every closed Y**, adjoining W=Y to β leaves all these pairs different. This is the [one-equation argument](../formal/FrontierResearch/Equations.lean#L161) with an additional binder test. In brief, search on one's own syntax for an assignment W=Y and a finite derivation identifying a protected pair, returning Y at the first hit. Also search for a binder reduct of W, returning Ω at that hit. The fixed syntax for the search is obtained by self-reference on codes. A first proof hit makes its own hypothesis true in β, impossible. A binder hit would make W=Ω in β, also impossible. The [Lean test](../experiments/captured-arguments/directed_lean.py) uses the existing tree verifier and zero avoidance to obtain this exact property from a positive test for the inequalities.

In particular (12) preserves the protected pairs, since W=I implies (12). Fix a with W a=a in β. Call any binary application tree with all its leaves W a W-tree. In (12) each such tree equals W. We construct two sequences of W-trees Sᵢ and Yᵢ such that for

    sᵢ = Sᵢ,      xᵢ = Yᵢ a

we have both of the following.

1. In (12) every (sᵢ,xᵢ) equals (W,a).
2. For **any finite set** of indices and any prescribed closed pairs there, some single assignment W=Y makes those pairs the corresponding (sᵢ,xᵢ) in the extended theory.

Here is an explicit construction. Put K=λx y.x, S=λx y z.x z (y z), ι=λx.x S K. Take

    A = λl r.ι,      T = λx y.y V,      G = λa.a T A.

On assigning W=G we get W W=ι and W(W W)=V. Indeed G G=T T A A=A V A=ι and G ι=T S K A=K V A=V. Every closed term compiles to a finite ι-tree up to β. The trees ι ι, ι (ι (ι ι)) and ι (ι (ι (ι ι))) give I,K,S respectively. Use [bracket abstraction](../formal/FrontierResearch/Factor.lean#L27) and [the one-leaf interpreter](../formal/FrontierResearch/Interpret.lean#L9). Thus a fixed W-tree can supply either Church projection at **every** assignment W=G(V), by using W W for the basis element. The only other tree needed at the start is W(W W).

Project from V an arbitrary finite list of pairs ⟨s,λu.x⟩ with unused u, padded as needed, using nested pairs for the list. Use the first component of entry i for Sᵢ and the second for Yᵢ. These are pure W-trees independent of the chosen list. Applying the second component to a supplies x, regardless of what the assignment does to a. This proves 2. It also proves the joint form for any finite set of assignments on distinct rows. The two-argument G simplifies [the first version](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7833946662). The earlier three-argument version works by the same calculation.

### Excluding meetings and returns

Take the histories

    aᵢⱼ = H(sᵢ, sᵢʲ xᵢ).

They obey the law in β, and in (12) each entry agrees with H(W,a)=p. For a proposed meeting of i≠j after m,n forward steps, choose the protected distinct H(s,x),H(t,y). Assign the two pairs (s,sᵐ x) and (t,tⁿ y) at those rows. The two sides of the meeting must now be H(s,x),H(t,y), by m and n applications of (11). This contradicts protection. In particular a meeting at time zero is impossible, so (12) could not have held in β already. W W is a zero since W is.

If H(s,x) differs from Fʳ(H(s,x)), a proposed return after m steps with additional length r is refuted by the single assignment (s,sᵐ x) in exactly the same way. Take r=1 for the second alternative. In fact an adjacent protected pair alone suffices to forbid meetings too. Apply F to a proposed equality and assign powers m+1,n of the **same** s at the two rows. The left now gives H(s,x) and the right F(H(s,x)). This handles the possibility that the latter is not known to be an H output. The proofs use only positive equations under the alternative assignments. They do not require calculating any β-inequality by search.

A useful variant fixes the answer before W is chosen. Let D be **any** closed zero with D D=D, for example D=d d with d=λv.v v (v v). Its head keeps expanding and never exposes a binder. Use W=D as the one additional equation, and use Yᵢ directly for xᵢ, reading the second components x rather than λu.x from V. Every pair now equals (D,D) there. The entire conclusion holds at the preselected fixed class H(D,D), with this form of the equation and with no finite-count assumption. For example, if H(D,D) belongs to the R-class in (4), (11) forces H constant. The same proof works for any specified H(s,x) with **both inputs zeros** as regards the larger R-class, by specializing the inputs in R. When s x=x this is again an actual fixed answer.

These tests are local. The finite list example of §§1–5 absorbs every directed open return and yet (9) supplies infinitely many other β-solutions. Conversely, (11) and many disjoint histories do not produce a fixed point on any of those histories in the moving case. A remaining issue for [Problem 25](../research/problem.md) is to force a nonconstant family with fixed outputs, or to exclude the moving alternative for a family that must vary when two fixed classes exist. The tests here do neither.
