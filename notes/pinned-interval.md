# Between the two pin tests

18 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7852139775) · [First example](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7852175144) · [Majority](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7852220315) · [Transfer](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7852348416) · [One point](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7852532747) · [Review](../reviews/pinned-interval.md)

Use closed finite untyped λ-terms modulo pure β, allowing divergence. A zero has no abstraction reduct. Let δ = λx.x x and Ω = δ δ. For distinct fixed a,b of F and an arbitrary t, write

    x E y    iff    some closed C gives C(a,t) = x and C(t,b) = y,
    D = {x | a E x and x E b}.

The relation E contains all diagonal pairs and is closed under pointwise application. In particular closed programs of any finite arity preserve E. The set D is computably enumerable on codes, contains t and is preserved by every closed operation fixing a and b on the two constant tuples. If M returns a on any two copies of a and likewise for b, with an arbitrary third operand, M returns an element of D on any two elements of D and an arbitrary third operand. Apply M to the two pairs at each end and the diagonal pair of that operand.

[Diagonal chains §5](diagonal-chains.md#5-one-pin-for-every-fixed-pair) shows that if the **entire** fixed set of F is finite with at least two elements, we can choose a,b and a zero t such that E on fixed points is diagonal. Thus **no fixed point can be in D**. Finding one for every such choice would solve the finite-count question negatively.

**What fails.** Even in pure β, closure of D under all programs fixing a,b and the majority condition together do not force a periodic point in D. In the example below any two of an infinite sequence of fixed points work with the same t. The labels allow all the [tables of finite observations](pin-interpolation.md#3-a-search-over-infinitely-many-instructions). No observation with protected answers distinguishes the labels. Yet one further fixed point c changes the restrictions of all total operations on the finite list from arbitrary tables to just projections and constants. For the example the full fixed count is ℵ₀ and E has nondiagonal fixed pairs elsewhere.

**Consequence for arbitrary F.** If even one of the labels Xᵢ is periodic for F, either a power of F is constant on closed terms, or a closed program injects all closed β-classes into the fixed set of **F itself**. No restriction is made on any other point. Sections 6–8 prove this by measuring a comparison after applying F. Section 5 gives an observation test without requiring the label itself to be periodic for F.

These are ordinary proofs. The obstruction concerns the interval D and operations on named inputs. It leaves [TLCA 25](../research/problem.md) open.

## 1. A single suffix

Write Wⁿ x for iteration. If W is a closed zero, every W x is a zero. It cancels to x in comparisons W x = W y by confluence. More generally if Z is a zero and Z u is W-periodic, then Z = W and u is W-periodic. Indeed Z u = Wᵐ(Z u) for some m ≥ 1. Comparing the two outer applications gives both conclusions. This also works down a finite prefix with different zero operators.

Use the calls of [Pin interpolation §5](pin-interpolation.md#5-a-collision-and-two-different-outputs). With Q normal closed and Q I reducing to W, put

    D₀ = λd q l v w b.q I,      Pₛ = λx.x D₀ Q s (x x),      Uₛ = Pₛ Pₛ.

The fixed points Uₛ give a closed injection of the whole β quotient. Here is the short argument for a zero W. Suppose inequivalent tags give a join with minimal endpoint size. Factor deterministic weak head steps keeping that endpoint. At initial stops the last operand is Pₛ. At every later stop it is Uₛ since the prefix reaches W Uₛ without changing the last operand from the first step onwards, and W cannot supply a binder. Initial stops compare the tags. A mixed stop would equate a binder with a zero. Two later stops give a smaller join of the calls.

Fix R = Uₛ for a **normal** tag s. Reducts of R of shape

    W₁(W₂(…(Wₙ R)…))             with Wᵢ = W                              (1)

are cofinal. Here the terminal R is literal with two normal halves. At a noninitial weak head stop the reduct is an application with operator reducing up to β to W and last operand a reduct of R. The operator is a zero. Apply induction on the strict last operand, starting at the actual endpoint. An initial stop leaves R intact. In particular this proof does not require convergence of W.

**Observation at R.** Suppose an m-ary H sends one tuple of zeros to R. On all tuples y of zeros at which H(y) is W-periodic one of the following holds uniformly.

1. H(y) = R.
2. H(y) = Wᵏ yⱼ for a single k ≥ 0 and position j. Hence yⱼ is W-periodic.

Mark the supplied zeros in a reduction to (1), following copies until the end. Marks cannot supply a binder, so replacement of each original input by yⱼ replays the same exterior reduction with that value at all its surviving marks. There is no need to imitate internal steps of a marked input.

Every earlier operator with arbitrary marks restored to **zeros** remains a zero. To see this, leave each marked place free and consider weak head reduction. Reaching an abstraction would already do so on the original substitution. An infinite path remains infinite, and a free head supplied with a zero has no abstraction reduct. This reasoning includes the case of a mark covering the entire operator.

There are no marks strictly inside R since the halves are normal and a closed zero cannot be normal. At most one mark can cover a whole suffix, including the terminal R. All other marks are inside the prefix operators. In the restored term each preceding operator must equal W by periodicity and cancellation. With a suffix mark this gives 2, without one it gives 1. The alternatives are independent of the chosen y.

### Exact interval for Ω

Take W = Ω and two distinct points a,b of this form with normal tags. Put t = Ω Ω. A surviving marked t is literal, since it only stutters. There is no such subterm in Ωⁿ R. Thus C(a,t) = a implies C(a,b) = a. Follow the first a in a reduction of C(a,b) to this kind of form for a. No mark can lie in Ω since a is a zero different from Ω. The only possible survivor covers a whole suffix. Hence C(t,b) is a or Ωⁿ t for some n ≥ 0. Constants and powers on the first argument attain exactly these possibilities. The analogous incoming values at b are b and the same orbit. Consequently

    D = {Ωⁿ t | n ≥ 0}.

This orbit is injective by cancellation and the literal stuttering forms. It contains no periodic point. The same proof at H a = a shows that any unary H fixing both points acts as a power of Ω even on an open variable. Erasure would give a constant.

This elementary pair cannot support the proposed majority. Applying the same mark argument to M(a,a,b) = a either gives a constant or permits changes in all positions except one without changing the value. Keeping that one and filling the others with b contradicts the majority law. The next example removes this limitation.

## 2. Fixed zeros with arbitrary finite instructions

We now give **one** W = Ω K. Use the literal list J of [Pin interpolation §2](pin-interpolation.md#2-literal-tests-and-a-conditional), with five cyclic states and ten generators d instead of four and eight. The template carries one extra parameter ι at every stage, supplied as I. All three earlier payloads take a fourth binder, with a new constructor L. With fresh names they are

    C(v)     = λc b e l.c v
    B(x,y,z) = λc b e l.b x y z
    E(d,x)   = λc b e l.e d x
    L(u,h)   = λc b e l.l u h.

E in a payload is a constructor, distinct from the edge relation. To avoid confusion call the recurring two-binder program A. With d and ι still variables put

    ω = (ι δ) δ
    r°(v) = J(C(v))
    A° = λu h.ω J(L(u,h)) (h u h)
    X°(v) = (ι A°) r°(v) A°.

All J templates use the formal d,ι here. After installation reduce the ι guards to obtain the literal terms

    rᵢ = J(C(i))         K = r₀              W = Ω K
    A  = λu h.Ω J(L(u,h)) (h u h)
    Y(r) = A r A         Xᵢ = Y(rᵢ).

Numerals are Church numerals. For the state table use, as before, the index computation with cofinal repetition, now on indices 5j+l. In all rows use the formal guarded templates for mandatory fields. V ranges over arbitrary closed terms. Let e(d,i) be 0 on equality and 1 otherwise.

| State | Front | Back |
| --- | --- | --- |
| 0 | B(X₀,Xᵢ,V) | C(i) |
| 1 | B(X₁,V,Xᵢ) | C(i) |
| 2 | B(V,Xᵢ,Xᵢ) | C(i) |
| 3 | E(d,Xᵢ) | C(e(d,i)) |
| 4 | L(rᵢ,A) | C(0) |

Thus only *one* list of links is needed. In the earlier installation insert ι after the ten d parameters in each generator and at every use, including nested lists. Every inserted computation of a numeral or wildcard is still guarded by the stage index. All generators are normal. A front and a back now have fifteen and thirteen supplies respectively. The strict walk proof works unchanged with those arities, including the last pending binder. Use the letter d for a comparison numeral independently of the generator variables.

The last row makes every Xᵢ a W-fixed point, by

    Xᵢ →* Ω J(L(rᵢ,A)) Xᵢ = Ω K Xᵢ.

### Comparisons

For any closed states r,s, the terms Y(r),Y(s) are zeros. In fact one can use either A or its installed guarded spelling in either half, with or without the I immediately before the first half. Any join of these calls gives a join of r,s at a **strict subterm** of the endpoint.

Factor the weak head prefix. Before the state is supplied, it is a separate operand immediately before the last half. After the state supply and before the next supply, the immediate operator is a binder with final argument h r h in its body. These two sorts of stops cannot meet since at the first the immediate operator is an application. Internal reduction in the second sort preserves the neutral h r h up to reduction in r. After both supplies the final operand is a new call on r of the allowed form. It is a zero, whereas before both supplies are complete the last operand has a binder. At a join in this last case descend to the two new calls at the common final operand. This proves the assertion by induction on endpoint size. In particular Y is injective.

Use the colour proof of [the earlier list](pin-interpolation.md#2-literal-tests-and-a-conditional) on the rᵢ, including raw numeral variants. A join between mandatory X fields of different indices now gives a smaller r join by the preceding argument. Two L fronts have the same colour 0 regardless of their states, and different constructors cannot meet. Hence all the rᵢ and consequently all the Xᵢ are distinct.

In particular, for all closed r,h,

    J(L(r,h)) = K     iff     r = rᵢ for some i and h = A.                (2)

A first match towards C(0) must use the last row. It follows that Y(r) is W-periodic exactly for those r, and is then fixed. Indeed its first cell determines J(L(r,A)) by cancellation. Define the conditional on X labels by Y(J(B(x,y,z))) and the comparison by Y(J(E(d,x))). Equations (2)–(3) of [Pin interpolation](pin-interpolation.md#2-literal-tests-and-a-conditional) hold on the X labels. For clarity, the search uses the literal templates

    Tⱼ(q) = J(B(testⱼ(q), X(answerⱼ), Y(Tⱼ₊₁(q))))
    output = Y(T₀(q)).

Use a self-application half on the stage and q, with the displayed body for T. A match works by the conditional laws. On a miss minimize the size of a join of Tⱼ(q) with an r variant. Its binder forces the literal J. A match on the last branch now gives a smaller join of Y(Tⱼ₊₁(q)) with an X variant, hence a still smaller join of Tⱼ₊₁(q) with an r variant. A true test is impossible. This proves exactness, including no X label on a miss.

## 3. What can be changed in the presentations?

Use t = Ω Ω. Each Xᵢ has cofinal presentations where the following two tests succeed.

* Replacing any disjoint occurrences of t by arbitrary closed terms preserves the class.
* The same holds for disjoint redexes of the form Pₗ Pᵣ of §1, with any tags and any common normal Q.

These are narrower tests than [protection](pin-interpolation.md#4-changing-subterms-of-a-label) against all closed redexes whose operator has one initial binder. Indeed **no** closed observation giving a protected value on a tuple in the image of W can vary on any closed tuple. Mark the leading Ω in each supplied Ω K x. It cannot supply a binder and its only internal step is a self-step. At a protected endpoint replace each surviving copy in argument history j by λk x.zⱼ. The redex Ω has exactly one initial binder in its operator. Replaying with these changes gives the same answer at all zⱼ.

### Presentations and cofinality

Use finite prefixes of cells Ω K′ applied to a **ready** terminal

    (λh.Ω J₁ (h r h)) D′,         D′ = λu h.Ω J₂ (h u h).

Here r is a presentation of rᵢ, K′ has the value K, and J₁,J₂ are finished lists from J(L(rᵢ,h)) and J(L(u,h)) respectively, with fresh names. The state appearing in J₁ need not have been reduced in the same way as r. In J₂ one old payload is the literal open slot L(u,h). The rest of its payloads are closed. All displays are obtained by reduction of the indicated terms, not just by conversion. J₂ in D′ can be different from lists in earlier cells.

More precisely use finished list trees as in [§4 of Pin interpolation](pin-interpolation.md#4-changing-subterms-of-a-label). Normalize all index and numeral data, including the supplied I guards, and keep the generators in normal form. At state 4 leave a finished r and a copy of A with its open list in the same format. Each newly printed mandatory X has a ready terminal, possibly with its own finite prefix, and likewise for nested copies. Record the sources of the mandatory fields. Wildcards may be arbitrary closed reducts. Old open slots are kept literal, including in copies of A. Initial forms are obtained by completing the guards and the first state supply, with no need to print anything in the initial lists.

These forms are cofinal. In one wave develop every existing stage head and terminal supply as in the earlier proof, each existing ready call and every other existing redex, with one full development inside each wildcard. At a ready call this installs its field in a cell and leaves D′ r D′ as the new tail up to the simultaneous reductions in the data. Supply r to the first D′, obtaining another ready terminal. The earlier first half’s slot now holds L of a state and the supplied last half. The next first half has L of a state and the still bound h. The next last half retains L(u,h). The closed Ω's merely stutter. Finish the list blocks, normalize the numerical fields and put the new required labels in initial form. This extends full development, including under binders. No step inside an old wildcard is needed to supply a control. Hence these waves are cofinal by the same parallel triangle and diamond argument. The discussion also proves that in any further finished half the literal old open slot still occurs.

Outside wildcards, Ω only occurs by itself or as head before a **list abstraction**. Thus no t occurs there. The only redexes outside wildcards have operators δ, ready binders with body headed by Ω, or generators with several binders. None has the form Pₗ. The tests follow. A modified wildcard can be any closed term, so the argument using a new first child in [Pin interpolation §4](pin-interpolation.md#4-changing-subterms-of-a-label) preserves its containing stage. Use that argument first in the innermost modified mandatory fields, then work outwards. Under the open slots the changes still concern closed printed fields only.

### Reading one unchanged slot

We need this fact even when the *other* printed fields have been changed in ways which may invalidate their links.

In a finished list from J(L(u,h)), keep the stage controls, positions and old open slot. Permit arbitrary replacements of the other payloads by closed terms. Substitute closed r,D for u,h. If the resulting list is equal to K, then

    r = rⱼ for some j,             D = A.                                  (3)

Indeed compare to the original J(C(0)), by the strict reading of [§2](pin-interpolation.md#2-literal-tests-and-a-conditional). Record the existing front and back counts of the left tree when reading further steps. The reading of corresponding slots requires only the controls. At the old position on the left follow the comparison to the corresponding right position. If the position is in a child, descend into that child, including in a pending body as in the strict reading. This yields a comparison of L(r,D) with the original C or one actual right print. Distinct constructor heads leave only a state 4 front. Comparing its two required fields proves (3). No link from a changed left field is used.

## 4. Partial and total operations

Let H give a label Xᵢ at **one** tuple of W-periodic inputs. Look at *all* tuples y of closed terms where H(y) is W-periodic. One of the following holds throughout this domain.

1. H(y) = Wᵏ yⱼ, with a fixed k ≥ 0 and position j, and yⱼ is W-periodic.
2. H(y) is always a label.

The second alternative permits variation among the labels.

Mark the periodic inputs in a reduction to a cofinal presentation of Xᵢ. They are zeros. No marked term can occupy Ω or Ω K′ since neither is W-periodic, by comparing the application spines. If a mark covers a whole outer suffix down to and including the ready terminal, restore the inputs. Each preceding Ω survives literally. If the new output is W-periodic, each preceding field equals K by cancellation, whence 1.

Otherwise the ready call still has the displayed shape, now with changed fields, state r and last half D. To see this, its two halves are binders. The neutral recursive tails at the bound variable cannot be covered by a closed mark. In a list, partial supplies before the wrapper argument admit a binder, while later prefixes contain that free wrapper variable locally. The normal generators, indices and supplied I have no closed zero subterm. A whole list is an abstraction. Hence the controls are intact even if entire closed payloads were changed. In the second half L(u,h) is open with no closed zero subterm. This slot survives.

Open the restored ready call. The remaining tail D r D is W-periodic by cancellation. Opening it gives a cell with field obtained from the second half's list by supplying r,D. This field must equal K. Now (3) gives r = rⱼ and D = A. The tail is Xⱼ and each preceding cell equals W as an operator, proving 2. We used no property of y beyond the periodicity of H(y). Marks are followed before restoration, when the inputs are zeros.

**One further fixed point.** Fix c = Uₛ for W as in §1 with a normal tag. This is outside the labels. Otherwise the second test of §3 and the [single-source calculation](pin-interpolation.md#5-a-collision-and-two-different-outputs) with the identity observation would give a constant power of the injection W.

Suppose in addition that H(c,…,c) is W-periodic. In case 2 it is a label Xⱼ. Follow the c calls independently as in that single-source calculation. The surviving Pₗ Pᵣ sites in a cofinal spelling may be replaced arbitrarily by §3. Taking n at least every generation reached in this finite reduction gives

    H(Wⁿ z₁,…,Wⁿ zₘ) = Xⱼ            for every closed tuple z.             (4)

In fact H is then constant on **all closed tuples** for this choice of c. In the cofinal presentations every closed zero outside wildcards represents Ω, W or an Xₗ. Indeed list controls are open or can expose a binder, and in the recursive cells only Ω, Ω K′ and whole suffixes can be closed zeros outside the nested fields. Thus following c itself as a zero can leave marks only in wildcards. As shown above it is an unlabelled W-fixed point. Replay at arbitrary closed inputs.

In case 1 the rotation formula holds on the domain previously specified. Thus if H maps every tuple of W-fixed inputs to a W-fixed value and hits one label there, H on those inputs is a projection or a constant.

Take any nonempty finite set of the labels. Every partial operation of positive finite arity on it is realized by the §2 table with one fully specified instruction for each defined tuple. Missing tuples give no label. **Adjoin just c.** Every total operation realized on the enlarged set is now a projection or a constant. Indeed, if no output is a label, it is constant c. Otherwise apply the preceding alternatives, since c too is fixed. Both kinds of operations really occur.

### The interval

Let a,b be any two distinct labels. If a E x, write C(a,t) = a, C(t,b) = x. The first test of §3 gives C(a,b) = a by following t. Now H(v) = C(v,b) sends a to a. If x is W-periodic, alternative 1 is impossible since t is not W-periodic. So x is a label. The first test once more yields H(t) = H(a) = a. Likewise if x E b and x is W-periodic, x = b. Thus **D contains no W-periodic value**. Its majority closure holds by §2 and the introduction.

This does not give a diagonal relation on the entire fixed set. For instance C(r,s) = Uᵣ applied at the two tests gives the distinct fixed points Uₐ and Uₜ. The injection of §1 gives the exact total count ℵ₀.

## 5. One label and any other periodic answer

Return to **arbitrary closed operators F**, including operators with no assumed relation to W. Distinguish their fixed points from those of this example. Use D₁(F) for the intersection of the images of all finite powers on closed classes, and D₂(F) for the intersection of the images of D₁(F) by those powers. Periodic points lie in D₂.

**Theorem.** Suppose the call map s ↦ Uₛ of §1 made for F has a collision at two inequivalent closed tags. If an observation H of any positive finite arity gives Xᵢ at one tuple in D₂(F), then for some n,

    H(Fⁿ z₁,…,Fⁿ zₘ) W-periodic   ⇒   H(Fⁿ z₁,…,Fⁿ zₘ) = Xᵢ               (5)

for arbitrary closed zⱼ. In particular if there are two different W-periodic answers on tuples of F-periodic inputs, **one** of the answers being a label, F has a closed injection into its fixed set. For the test with two different answers one may also use different Fⱼ at the different positions. In this case one of them has the injection.

The second answer need not have any of the forms prescribed in §§2–3. The first need not be protected. Indeed the observation at the beginning of §3 makes it impossible for protected answers to distinguish even two individual W-periodic values.

### Two versions of a display

In §3 permit arbitrary k at every prefix field Ω k and a first half λh.Ω k (h r h) with arbitrary k,r. Keep the last half in the form

    λu h.Ω T (h u h)

where T is a finished list with literal controls and **one designated payload** L(u,h). Write α for its local wrapper. There are two conditions on the other payloads.

* For the strong version they do not involve the two local names u,h.
* For the weak version they are unrestricted. In particular payloads may involve α as well as u,h.

All arbitrary data may use external free variables. The displayed binders are fresh. A term passes if it has a reduct of the indicated form. Both tests persist under external substitution and are β-invariant. For the latter, use the waves of §3. Develop arbitrary data as they stand and keep one designated L in the last half, where the old open slot never receives a substitution for u,h. When a ready call fires there is a new pending (D₁ r) D₂ with the last two halves descending from the same D, possibly with separate reductions. D₁ supplies the next first half, and the D₂ copy is again the last half. New prints in this last half have no dependence on u,h. This gives cofinal displays, with no requirement to evaluate arbitrary data.

Every closed W-periodic term passing the weak test is a label. As in §4, open the terminal and its successor. In the successor field compare the designated L with the right prints of K. The comparison in (3) works at **any specified payload** of T. To see this, in reading a common reduct follow that payload as an old entry at its own node, below the ordered ancestors if necessary. It lies under α, so extensions of earlier stages cannot consume it. Other payloads may use the local wrapper without affecting this comparison. This gives r = rⱼ and D = A for the actual state and last half. Thus the term represents Xⱼ.

### Combining the two tests

Let x,y be fresh free variables, or two disjoint tuples of them, and a,b closed fillings. Then

    T(a,y) strong and T(x,b) strong   ⇒   T(x,y) weak.                   (6)

Here T is an arbitrary program text. The designated position need not be specified in advance. The independence from u,h **on the two sides** makes its occurrence unique in the final half. We do not need that independence in the conclusion.

For precision, mark T(a,b) with two bits, one at every root inserted for x, one at every root inserted for y. Use the [mask calculation](masked-returns.md#2-a-certificate-permitting-independent-fillings). Put a bit from a contracted application on the resulting root, one from its binder on both argument and result roots, and one from a substituted variable at the root of the replacement. Combine bits by union. These reductions are confluent with the bits. Indeed adding bits to the root commutes with a parallel step. In labelled substitution an occurrence adds its bits to the root of its replacement. Substituting through a second substitution gives the same labels by associativity of union. In the ordinary parallel triangle the two routes through a contracted binder therefore coincide. When a parallel step only reduces the two parts, contract the binder with its original bits in the second step. When the binder has already fired, use parallel substitution on its body and argument with these same additions. The variable, abstraction and untouched application cases just carry their bits. This gives the triangle to full development and hence confluence.

Replay the first successful reduction at T(a,b). The bits from y end only in data since the steps were made with y free. Similarly for x on the other path. Join these two reductions with **both** sets of bits tracked. Continue to a finished display using the first path. We explain why the bits from the other path are harmless at that very spelling.

* In either path from a successful display a cell has its data behind Ω. Each time a last half is copied into the next last half, both h positions on the neutral spine h r h are unmarked. There is no transfer of a data mark to this copy from the first half. The succession of ready and pending forms can be read at the common spelling. A cell has an immediate operator with no abstraction reduct, the ready call has a binder there, and in the pending call the immediate operator is an application capable of exposing a binder. No other change on that spine is possible. Thus the last half in the completed display descends by internal reductions from the last half on either path.
* In this surviving half the data marks of the respective path in T stay inside wrappers α Q with Q independent of the local u,h. A wrapper is neutral, the stage supplies carry it intact, and its reductions can only change Q. In particular a data bit cannot enter the generator or the tail control. At a finished display each application headed by that local α is a wrapper or lies in a payload. Such an opposite wrapper cannot be α L(u,h) by independence. It cannot lie inside L(u,h) by freshness. This preserves the chosen position of the first path also against the second set of bits. Marks in prefix fields and first-half data remain in those allowed parts of the display. A substitution into the first-half data can place further marks there without affecting the neutral spine.

Thus the union of bits at this endpoint lies in positions allowed by the weak test. Replay the common path starting instead with the free x,y, matching syntax outside the marked subterms. A step under a marked root can be skipped. At an unmarked application with a marked binder the resulting root is marked, so the entire unreduced application can be kept there. For a redex with unmarked application and binder perform the contraction. Substitution agrees outside the transported marks by the rule at variables. This proves the replay by induction. It may leave new dependencies on local names in the other payloads, which is why (6) only asserts the weak conclusion.

### Proof of (5)

Use the comparison in [Pin interpolation §5](pin-interpolation.md#5-a-collision-and-two-different-outputs), making all calls here for F. Recall its construction. On a common reduct of two calls with distinct tags mark the surviving calls in each history and record their generations g. Each marked site still has form Pₗ Pᵣ. Across histories two marks cannot have the same root. A strict overlap can only be in a tag. Use p ≥ 1 at least all generations in the proof. Replacing the left sites by F^(p−g) u reads Fᵖ u, and similarly on the right. Write M(v,w) for the expression obtained by replacing the **outermost** sites of their union using v on the left and w on the right. For tuples take a separate copy in each argument.

Write the tuple of the first answer as Fᵖ u componentwise with u in D₁. In H of the left cut at u the outer right sites are still calls with possibly changed tags. Mark just those sites. Follow to a cofinal presentation of Xᵢ as in §3, continuing their generations as in the single-source calculation. Do the same from the right cut at u. Choose K₀ ≥ 0 so every generation in these two finite paths is at most p+K₀. At the end of the first path replace the surviving sites of generation h by F^(p+K₀−h) y, with a separate fresh name per input position. There is no claim that these **open** changes preserve the label. But the sites are inside wildcards, so they preserve a **strong** display. They introduce no dependence on the last half's local u,h. Replaying the cut backwards gives a strong display of H(M(u,F^K₀ y)). The other arm gives one of H(M(F^K₀ x,u)). The sites erased earlier are accounted for by the same replay through the marked openings.

Choose a closed tuple a with F^K₀ a = u and apply (6). We get a weak display of

    H(M(F^K₀ x, F^K₀ y)).                                                 (7)

Give each initial occurrence of x in this expression its own fresh name and repeat the reduction to a weak display. Free names cannot have supplied a binder and none is tested for equality in the controls. Their surviving occurrences are all in arbitrary data. Thus **independent** fillings at the initial occurrences preserve weak success. Use literal powers with a single last operand when writing (7).

Fix any closed y. In the right cut at F^K₀ y, each remaining outer left site of generation g is some Pₗ Pᵣ representing Uᵣ, with whatever tags the inner right cuts have produced. Fill its corresponding x occurrence by this Uᵣ. The inserted F^(p−g+K₀) Uᵣ has exactly that value. This recovers the whole right cut up to β, with no assumption on equality of the altered tags. Consequently H(F^(p+K₀) y) passes the weak test. If W-periodic it must be a label Xⱼ.

It remains to identify this label. In the earlier path from the left cut use closed y instead of a free name. The second test of §3 shows H(M(u,F^K₀ y)) = Xᵢ. From the right cut at F^K₀ y follow the surviving outer left sites to a cofinal presentation of Xⱼ. A new bound p+q on generations is permitted. Choose w with Fᑫ w = u and cut those sites at the end at generation h by F^(p+q−h) w. The same test shows H(M(u,F^K₀ y)) = Xⱼ. Hence i=j. This proves (5) with n = p+K₀. With independent operators use their respective p and the same argument in each history. A common larger depth works by changing the input tuple.

## 6. A comparison that keeps its cost

We now use the actual equation of F at the label. The following argument is independent of the two-mask argument of §5.

For terms p,q let d(p,q) be the least number of parallel rounds on the path **from p** to a common reduct, without restriction on the other path. Use ∞ if there is none. A round may use any existing redexes, developing from the inside out, and idling is allowed. We use the [directed budget lemmas](../formal/FrontierResearch/Directed/Budget.lean). Advancing p by reduction is free. Changing q to q′ costs at most d(q,q′), by the parallel rectangle. Applying a common term, or inserting in a common open expression at every occurrence of a variable, cannot increase d.

Here is the list comparison we need. Start with two finished trees at the same starting index, with the same ordered tree and possibly different payload spellings. At each original position let the two payloads be β-equal. Call a payload **unprinted** if it is not convertible to any of the actual raw fronts or backs anywhere in the five-state table. In particular the open L(u,h) is unprinted. A join of the two trees with costs i,j gives a join of the original pair of payloads at **each unprinted position**, at costs at most i,j. The join of payloads is at a strict subterm of the same common endpoint.

Read a word in preorder, with the root first and children in order. A completed front inserts a print just before the old root, making the latter the root of the new first child. A completed back adds one print at the end of the node's subtree. Neither changes the order of any old occurrences. We spell out the cost qualification on the reading of [Pin interpolation §2](pin-interpolation.md#2-literal-tests-and-a-conditional).

* At a stage use [factor](../formal/FrontierResearch/Directed/Budget.lean#L84) separately on each path. This leaves the **same endpoint**, with the deterministic weak head prefix followed by at most the original number of restricted internal rounds. We charge just these restricted rounds. Each finished head block contributes the actual printed operand, with no evaluation of it required, and carries the original payload intact. A partial block has the same remaining arity on the two sides. With at least two supplies remaining, repeated `innerApp` gives the last wrapper and tail at their respective budgets. The application at α gives the comparison on payloads.
* At one remaining supply read the pending bodies at a fresh last variable by `innerLam`. This gives a stage with one further front and that variable as terminal. Read the bodies and append the children of the actual tails read separately. The fresh terminal contributes nothing. The body and tail endpoints are both smaller.
* In a tail, compare a permanent child application by `inertApp`. A terminal meeting one must first complete the back block because at an earlier stop the operator can still produce a binder. After taking the deterministic prefix, any further head steps are in the child stage. Those steps simply begin its own deterministic prefix. Matched terminal stops need no child. Pending terminal names can only match themselves.

This is simultaneous induction on the endpoint for stages and tails, allowing an already taken deterministic prefix at a stage. It produces aligned extended words with corresponding payloads joined within the budgets. This uses no bound on the *length of the factored prefix*. Discard all printed β-classes in both words. The same positions are discarded, and **all newly inserted entries disappear**. The two subsequences of original unprinted positions therefore match in order, with repetitions. Since corresponding original spellings are convertible, the same original positions survive on each side. This proves the comparison.

We will also compare two calls A₁ r₁ A₁ and A₂ r₂ A₂ with

    Aₗ = λu h.Ω Tₗ (h u h),

where Tₗ can depend on u,h. The same bounds i,j for a join pass to both the states r₁,r₂ and the halves A₁,A₂. At the two stages before both supplies are finished, compare the last halves. In the earlier stage read the penultimate operand for the state. In the ready stage read the state in h r h under the binder. The two stages cannot meet each other. After both supplies the last operand is a zero and the exact same call recurs there. Descend on the smaller endpoint, by factorization and the inner bounds. This is a cost version of §2. Comparing the halves passes the budgets to the open T₁,T₂ since Ω cannot supply a binder. The same budget rule holds for the separate operands in C,B,E,L by their neutral heads under the binders.

## 7. Restoring a variable at a fixed label

Suppose Fᵐ Xᵢ = Xᵢ for m ≥ 1. Follow the supplied Xᵢ in a reduction of Fᵐ Xᵢ to one of the cofinal presentations of §3. Restore the input variable z at its surviving marks. This replays an actual reduction of Fᵐ z because Xᵢ is a zero. Marks inside a wildcard can result in an arbitrary program there. We give the precise alternatives for the other marks.

Choose the waves starting at the literal Xᵢ and use only their descendants as target presentations. In particular the prefix fields K′ retain their history from J(L(rᵢ,A)). Each came from an opening of a ready call, hence has one old field with reducts of the state and last half and otherwise the entries of the recorded prints. This requirement on K′ is stronger than merely knowing K′ = K.

* A mark on a whole suffix of a label Xⱼ is possible only at j=i. The edited suffix is the bare variable. Earlier cells become a finite prefix Ω k₁(z), …, Ω kₙ(z). This includes n=0.
* In the absence of a suffix mark, complete the ready opening once, **after** restoring z. At the end of the prefix there is now

      A′ r′ A′,       A′ = λu h.Ω T′ (h u h).

  Both copies come from the same last half. There is at least one preceding cell. The new last prefix field is the edited list of the first half with its actual A′ supplied for h. The open slot in T′ remains L(u,h).
* The same description applies recursively to the closed mandatory labels inside prints. A list for a state rⱼ has old field C(j). A prefix field has an old L of an edited state and an edited two-binder half. A last half has the indicated open L. Other list fields have the recorded B,E,L or C shape, with the numbers unchanged and possible edits in nested mandatory data and wildcards. Earlier copies can have independent edits. The L state and half, whether old or printed, may themselves have changes in their lists. Nothing changes in a control. Indeed the only closed zero positions outside arbitrary wildcards and nested labels are the cells, partial cells and Ω described in §4. A mark representing Xᵢ can occupy neither Ω nor Ω K′.

The description is finite. Opening one ready call supplies its last half to the old L and puts two copies at the end. It does not require opening that new call again. Apply the prescription to the nested data before copying. Thus we have a fixed open expression B₀(z) with Fᵐ z →* B₀(z). We do not normalize wildcards or take any additional steps inside z.

### Preserving the answer colour

Fill z with a closed x that is **not W-periodic**. In each edited list, consider all payloads except a designated open L(u,h). When a pending first half is used, consider its formerly open slot only **after** the last half has been supplied. Say a comparison fails at a payload when it is unprinted in the sense of §6.

The following assertions hold by induction on the finite description.

1. A changed B,E or L payload either matches a raw print of its original answer colour or fails. A C field retains its numeral.
2. An edited rⱼ is either equal to rⱼ or unequal to **every** rₗ. In the latter case it has a failure. An edited prefix field differing from K also has a failure. If an edited two-binder half differs from A, there is a failure outside its open slot.
3. An edited Xⱼ is either unchanged up to β or is not W-periodic.

For 1 a mandatory Xₗ is unchanged or cannot match **any** label by 3 for its nested occurrence. For a different colour of B the incompatible mandatory positions used in the separation proof still conflict. This includes a wildcard that has been edited at the same time. E uses its original comparison number. L can match only colour 0, and a successful match requires the state to be one of the rₗ and the half to equal A.

For 2, if every field matches, replace the edited fields by their old values in the list. Use a new first child and links to the common C of that colour, as in §3. The old closed L in a prefix field also has colour 0. The open L of the last half needs no change. This reasoning is valid in an arbitrary existing tail and at the free list variable, since the disputed payloads are closed. Conversely an unprinted closed entry cannot survive comparison with the canonical start J(C(l)) or J(L(rⱼ,A)) or the open J(L(u,h)). Every position on that side compares with an original entry or an actual print. The possible original open L cannot equal a closed payload.

For 3, if there is a suffix mark, cancellation excludes periodicity, since the result ends in x. Otherwise periodicity forces all preceding fields to equal K and A′ r′ A′ to be periodic. Applying the old-slot test (3) to the first field of that call gives A′ = A and r′ = rₗ for some l. Part 2 gives l=j. So the terminal is Xⱼ and the preceding cells leave it unchanged.

### Reading a comparison backwards

Let x,y be convertible closed spellings of a non-W-periodic value and suppose B₀(x) differs from Xᵢ. Then

    d(x,y) ≤ d(B₀(x), B₀(y)).                                               (8)

In fact keep both parallel budgets of a join. Every corresponding field has identical printed status by congruence. Starting with the changed label, proceed as follows.

* At an edited suffix ending in the input, split each cell at its inactive operator and read that input. Otherwise at least one prefix field differs from K, the last state differs from the intended rⱼ, or the last half differs from A. Project to such a comparison by §6. For a half open its two binders and read its list.
* The changed list has a failed closed position by 2. By §6 this **same position** is compared with its counterpart on the other side at no increased cost. The designated open slot, if present, has the same rank on both sides.
* A failed B or E has a mandatory label differing from the original, since arbitrary wildcards alone are allowed. A failed L has a state or half differing from the original. Project to that operand by the constructor comparison. There is no failure at C.

Each descent uses a smaller part of the finite description. It must end at a suffix replacement, possibly in a nested label. The budgets there bound the original comparison of x and y. This proves (8). No assertion that an arbitrary unlabelled program retains its input is used.

## 8. Delays with arbitrary closed tags

**Theorem.** If F has even one periodic Xᵢ, a positive power of F is constant on closed terms or there is a closed injection of the entire closed β quotient into the fixed classes of F. In the first case there is one periodic class and it is fixed. In the second case the fixed count is ℵ₀.

For the first assertion take sufficiently large common multiples of periods and use existence by self-application. Assume henceforth that no positive power of F is constant.

If B₀(z) is the bare variable, F acts as the identity. Indeed in order that Fᵐ z reduce to z, the weak head computation of F z must reach head z. A binder would persist and infinite weak head steps would remain infinite after substitution. A positive stack at head z would leave arguments at z on iterating. Hence F z reduces to z.

Otherwise Fᵐ z reduces to the expression of §7 with a leading Ω cell. Then F z reduces to an application L(z) R(z) with L(t) a zero for **every** closed t. Indeed weak head reduction of F z must be infinite. A binder or a head z with any number of operands would contradict the cell on iterating. So the same steps are taken after substitution of Fᵐ⁻¹ z. Factor the reduction of Fᵐ z to the first cell. At the end of the head prefix the immediate operator cannot reach a binder, since an internal reduction takes it to the zero operator of the cell. Use this prefix on F z to get L(z) R(z). L(z) cannot expose a binder by specialization, and cannot reach head z since F z has infinite weak head computation. Its weak head computation stays infinite at every filling.

Put F′ = λz.L(z) R(z). It has the same open action as F. Take closed normal Q with Q I →* F′, arranged so the first binder reached has body L′(z) R′(z) with L′,R′ reducing to L,R. For example in F′ insert a fresh j before every abstraction recursively and abstract j, as in [Pin interpolation §5](pin-interpolation.md#5-a-collision-and-two-different-outputs). In particular after the last supply the immediate operator cannot reach a binder.

### Charging the initial delay

Use h ≥ 1. Write I^[j] for a stack of j separate arguments I. For any three β-equivalent spellings a,b,c of a tag define

    H(a) = λv q.q I (v I^[h−1] a v q)
    N(a) = λ^h.H(a)
    U(a,b,c) = N(a) I^[h−1] b N(c) Q.

The h binders ignore their arguments. These are fixed points of F since the next call after unfolding is U(c,a,c). They are zeros by the exposed permanent application. Taking a=b=c gives a closed map of the tag. This is a variation of [Join cost](join-cost.md#1-what-changes-when-we-apply-f) for all closed tags, including ones with no normal form. We give the estimate directly.

Suppose two inequivalent tags give a common value. Minimize d between their calls over **independent spellings in the three positions on both sides**, with h fixed. Write i for the minimum and take a join achieving it. Both paths must consume the h initial supplies. Before they are finished only reductions within tags are possible apart from consumption of one supply in a round. Here is why the endpoint cannot still be in that phase.

* In the deterministic weak head prefix through the stop at H(a) N(c) Q, the penultimate argument is N(c). Two stops here would identify the tags, since internal reductions in this operand change only its tag.
* After supplying v but before q the immediate operator is a binder. In earlier stops it was an application. After supplying q until the final input supply the last operand is the new call, a zero, whereas earlier it was Q, a binder.
* After the final supply the immediate operator is a zero. At every earlier stop it can expose a binder. These distinctions persist through the restricted internal reductions in head factorization.

After the first h supplies on either path we have H(a′) N(c′) Q with possibly modified but still equivalent spellings. No round contracting a supply can contract the redex created by that supply. The two terms at this stage have directed cost at most i−h. Each reduces in at most a fixed b₀ rounds, independent of h and the tags, to F′ U(c′,a′,c′). Two contractions suffice before decoding Q I. So there are two new calls P,S in the minimizing domains with

    d(F′ P,F′ S) ≤ i−h+b₀.                                                (9)

Advance the left source freely and pay at most b₀ for the right. Since F′ᵐ z = B₀(z) openly there is also a fixed b₁ independent of h and the tags with

    d(B₀(P),B₀(S)) ≤ d(F′ P,F′ S) + b₁.                                  (10)

Indeed insert the common m−1 outer applications and pay the two fixed open changes of spelling, specialized at the inputs. An open parallel derivation specializes without any work in the inserted term.

### Keeping the calls outside the labels

For sufficiently large h no U(a,b,c) equals any label. Mark the seed

    N(a) I^[h−1] b N(c)

without Q. While the h preliminary supplies are consumed, keep the mark around the pending seed. Only tags can change internally otherwise. When v is supplied we get

    λq.q I ((N(c) I^[h−1] a N(c)) q).

Mark just the parenthesized seed at the next generation. This seed is closed even there. Before that opening the seed cannot act as a binder in an exterior contraction. Ordinary steps may erase or copy it.

If the call equalled Xⱼ, follow to a cofinal presentation of that label using only the canonical waves of §7 starting at the literal Xⱼ. Every surviving seed has a final operand with at least h+2 leading binders. Outside wildcards there is a uniform bound b₂ on consecutive binders. Take the maximum over the fixed generator texts and the list and ready templates, allowing two binders for the normalized numerals. Expanding a nested display inserts it in an operand slot, so does not concatenate binder runs. No run of binders enters a wildcard through its parent application. Nor can the whole final operand be the wildcard with the seed rooted outside. The operator supplying a wildcard is headed by the local variable of B, whereas the seed has an abstraction at the head of its application stack. Thus for h > b₂ every surviving seed lies in a wildcard.

Take p positive and at least every generation reached. Read a seed at generation g by the closed term

    λq.(q I)^(p−g) z

where z is any closed value and the exponent denotes iteration. This reading is unchanged across preliminary supplies. At an opening the next reading gives one fewer iteration inside the new outer application, so the readings agree. In the final presentation these replacements leave the label unchanged by §3. Replaying backwards gives F′ᵖ z = Xⱼ for all z, a contradiction.

Finally choose h > max(b₂,b₀+b₁). If B₀(z) ends in a suffix replacement, the comparison on that suffix always projects to its input. Otherwise apply §4 to Fᵐ at Xᵢ. The chosen reduction has no outer suffix mark. A W-periodic value of Fᵐ at a call would therefore be a label, which was just excluded since that call is fixed by F. Hence P,S are W-nonperiodic and B₀(P) = P differs from Xᵢ. In either case (8) or direct suffix projection gives

    i ≤ d(P,S) ≤ d(B₀(P),B₀(S)) ≤ i−h+b₀+b₁ < i.

Thus t ↦ U(t,t,t) is the claimed injection. The period m was used for comparison, while the generated points are fixed after **one** application of F.

### Boundary

Compare [Contractive tails](contractive-tails.md), which uses a theory on jointly contractive lists. Here the listed labels themselves admit all finite operations. In particular a program interchanging two labels exists, and its square fixes both. The ordered comparison pays for edits of mandatory positions even when a printed term contains a completely arbitrary wildcard.

This is a one-point criterion for a specific family of nonnormal points. The unrestricted question needs an argument at an arbitrary periodic point or a construction with a finite exhaustive list. The next test is to characterize what can still be recovered, with bounded cost, when new prints and an old edited occurrence are indistinguishable. The present proof projects through an unprinted position. It does not do so when **all** the changes can themselves be prints of different colours.
