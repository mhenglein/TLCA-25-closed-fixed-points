# Which copies of a parameter supply an output?

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7843041006) · [Parity](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7843187652) · [State](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7843301056) · [Untagged calls](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7843401738) · [Review and checks](../reviews/parameter-residues.md)

Try to distinguish two fixed points by counting copies of a parameter a modulo two. One self-application carries a in its halves. Another passes a once at the end. Give each field a rigid output a so we can test which occurrence supplied it even arbitrarily far down a recursive path.

* In the list below, if the count is finite, **every direct state recursion (4) occurs among the prints**. In particular neither of the two self-applications can be protected by keeping it off the list. If all prints give one default, both equal the default. This allows arbitrary nonnormal states, changes of state returning only by β, and branching.
* Colour the occurrences of a independently at a finite reduct and read **all** later output colours simultaneously. Under finite count a single default has to admit the following behaviours on repeated fixedness proofs. One proof gives precisely the eventually constant sequences. Another gives precisely the eventually k-periodic sequences for any prescribed k. With two children even the test whether a stack is empty after a word of pushes and pops occurs, beyond finite memory. The proof can be changed on the **same spelling**.
* With possibly different printed classes, every fixed input still admits every example inside a printed alternative. At an unprinted class the behaviour along repeated old choices is independent of the proof.

The argument does not force every fixed point to be a direct state recursion. A normal program decoding the field only after self-application as in [Meeting prefix](meeting-prefix.md) need not have form (4). The unrestricted [TLCA 25](../research/problem.md) is **open**. These are ordinary arguments in pure β on finite untyped terms. All counts and comparisons include divergent terms.

## 1. One parameter, one list

Use a positive arity d. Write [v₁,…,v_d] for λk.k v₁ … v_d and Δv for the tuple with every entry v. Use fresh binders. Consider the following operator and open equation, with only a possibly free in x.

    F y = λa.Bₐ(y a,…,y a)                      x = Bₐ(x,…,x)           (1)

The closed fixed classes and open solution classes correspond exactly by application at fresh a and abstraction. A fixed y gets its outer binder from F, so β suffices for recovery. At address j and either side the list prints a term m(a) satisfying the open equation in (1). Say a class is printed if it equals such a term openly. Use any effective list of pairs meeting this condition.

Start with generator variables p,q. Write o for Church zero and σ(t) for λu v.u (t u v). Use b for the parameter and a fresh wrapper head c.

    G(t)       = q p q c b t
    H(t,w,v)   = p p q c b t (c w) v
    B_b(v̄)     = λc.c b (H(o,[v̄],G(o)))
    f = λp q c b t y v.p p q c b t (c (ΔE(t,b)))
                     ((p p q c b (σ(t)) y (G(σ(t)))) v)
    g = λp q c b t.H(σ(t),ΔD(t,b),G(σ(t))) G(t).

Install p=f, q=g. E,D may depend on the formal p,q and are normal on free p,q,t,b. After installation at the numeral they give the respective print at b. Use [A123 §2](finite-without-return.md#2-normal-generators) to decode closed abstractions on the numeral and apply to b. One may prefix the decoder with t I I for I identity. In particular c is absent from the prints.

Recall the elementary list facts from [Moving stop §1](moving-stop.md#1-the-observations) and [A139 §2](fixed-traces.md#2-two-positions-inside-one-output). They apply also with the extra argument b, including b open or reducible.

1. At the front a complete block moves the original wrapper c w to a new first child one address deeper and inserts a front print at the root. At a terminal G it appends a last child carrying a back print. A finished list has a stage H with such a finite sequence of children, each itself finished, followed by G. Old wrappers persist once each. Finite reductions extend to finished lists by completing old blocks and normalizing indices, allowing arbitrary work on b and on the payloads. Opposite expansions at the same address identify the B outputs on the two corresponding diagonal inputs.
2. For **either** end M at any chosen address a context K_b(v̄,w) has two displayed positions, [v̄] and Δw, with

       B_b(v̄) = K_b(v̄,M(b)).                                         (2)

   Follow the original through front steps to the address. For a front end use one more front, for a back end expand G there. Use the new print as the second position. Keep the actual raw term there for a forward reduction. The equation then holds for any convertible M(b).
3. In a join of B against B or K, **each selected position on the latter side** has a join with the original tuple on the first side or a raw diagonal at that side's parameter. The new join uses a strict subterm of the given common reduct. Local names stay free. Also if B reduces to a term omitting a free name, its old tuple has a strictly smaller reduct omitting that name.

For the strict comparison strip the output binder, rigid c and visible field. Factor the stage path by weak head steps. Full blocks have seven and five arguments. At every stop before consuming the wrapper the operator of the final application still ends in that wrapper. After consuming it but before the tail the operator is a binder, whose body has passed the wrapper into the first child. Compare two such bodies with their common final name, or strip two pending wrappers. A tail with a child reduces independently in its two operands since the child never gives a binder. G must finish its first block to agree with such a tail as its earlier immediate operator can still give a binder. Follow the selected child or remaining tail in the smaller subterm. This is the same descent for omission on one path. A copied b can reduce separately and is never asked for the next stage binder. A raw match at such a copy is still an instance at a term convertible to b. Strip the common tuple binder and head to compare entries. This uses the given endpoint without passing to a larger completion in the size argument.

## 2. A spare position

Take

    A_b = λr h.B_b((r r h)ᵢ)             Z_b(h) = A_b A_b h.             (3)

Here and below an expression indexed by i supplies all d entries. Suppose the count is finite. All Zₐ(h) for h open in a alone give **one** class. Indeed λt a.Zₐ(t a) is a closed family of fixed solutions on every closed input t. Use the [finite range theorem](../sources/README.md) and take t = λa.h. This also defeats a raw count of copies. Taking h=a or h=I changes the count by one at the start, and every prescribed opening along a single path still carries the extra copy in the pending call.

The class is printed. Otherwise compare h=I and h=λu v.u at a smallest common reduct. By exact weak head factorization before consuming the final operand it would end in both distinct normal operands. After consumption it is an abstraction on both sides. By §1 the old tuple can meet only the old tuple, giving a smaller join of the same calls. Thus take M and K as in (2) with M(a) = Zₐ(I). Substitution gives M(b) = Z_b(I) for **arbitrary** b.

In contrast, if h is a fresh variable unmentioned in b, then Z_b(h) cannot lose h. In a least reduct omitting h the last argument cannot still be pending. After consuming it, the omission test of §1 supplies a smaller reduct of an old call omitting h. This is the open-parameter version of the variation used in [A139 §3](fixed-traces.md#3-a-parameter-that-tests-closure).

## 3. Calls with no spare argument

Let O,G₁,…,G_d be closed and s=s(a) have only a possibly free. Require just the open β laws

    O s = a,                  Gᵢ s = s.

Use the following half and untagged solution.

    R = λr z.B_{O z}((r r (Gᵢ z))ᵢ)       X = R R s.                     (4)

The equations give fixedness. **At finite count X is printed.**

For each closed t form

    Rₜ = λr z.K_{O z}((r r (Gᵢ z))ᵢ,Z_{O z}(t r))       Xₜ = Rₜ Rₜ s.

The new position at s contains Zₐ(t Rₜ), equal to M(a) by §2. Thus (2) gives the fixed equation for Xₜ even though that equality need not hold under the r binder. At t=λu.I it **does** hold under the binder, by M(O z) = Z_{O z}(I). Hence Rₜ = R at this setting. By finite range again, X = X_I. The Z class in §2 need not be the X class.

Suppose X unprinted. Minimize the size of a common reduct over all joins of

    R R v,              R_I R_I w

where a simultaneous substitution fixing a makes v,w both equal to s up to β. The initial comparison qualifies. Use fresh variables for any new binders, keeping this substitution available only as a test.

* At two exposed output binders compare B with K. The old tuple on the K side cannot meet a raw print on the other side. After the test substitution the old entries equal X_I = X and that print is a fixed print at a. So the old tuples meet and their first children give a strictly smaller join with new states G₁ v,G₁ w. The same substitution qualifies.
* Before consuming the state the common reduct is an application. Its operator comes from R R on one side and R_I R_I on the other. If these have both reached the pending state binder, open the binders with the same fresh z. The preceding comparison of B against K works at z,z, testing by z := s. The new states are G₁ z on both sides. No substitution was made into the smaller endpoint.
* Otherwise both operators are applications still at their first redex. Hence R and R_I would be equal. Open the two halves at the same fresh r,z. The **second** position of K has to meet a raw print at O z or the old tuple with entries r r (Gᵢ z). A raw print can omit r and Z_{O z}(r) cannot. The old entry has head r whereas Z_{O z}(r) reaches a binder. Neither comparison is possible.

The shapes follow by factoring the two head steps. Unlimited work inside the halves or state cannot change the pending application to a binder before the state is consumed. This proves the assertion.

Two variants will be useful.

* At d=1 the written calls (λr.Bₐ(r r))(λr.Bₐ(r r)) and (λr z.B_z(r r z))(λr z.B_z(r r z)) a are also printed at finite count. For the first omit the state and use b=a throughout. For the second use literal z for O z,G₁ z. More generally use expressions O(z̄),Gᵢ(z̄) on a finite vector of arguments, allowing the held parameter a as well, and initial states satisfying the corresponding laws. Strip trailing applications in the pending case. Equal shapes force equal numbers of supplied binders since after each proper prefix of head contractions there is a binder with exactly the remaining applications outside, counting the initial self-application too. At a partial stop apply the test substitution on the supplied prefix and use the corresponding initial components for the fresh remaining names. The comparison before any head step still tests the two halves at fresh r.
* For the tagged version use R = λr z t.B_{O z}((r r (Gᵢ z) t)ᵢ) and end the call with the closed tag t. A collision for two β-distinct tags already puts their class among the prints, without finiteness. Minimize as above with the two tags fixed. A pending final operand equates the tags. After consumption the smaller old join suffices. Thus if any such tagged answer is absent from the prints, the count is ℵ₀ by finite range and countability.

## 4. Repeating one proof

Keep a free. A route selects one wrapper from a finished list, enters one of its d tuple entries and continues there. A finite prefix must be attainable by actual reductions. At any reached field of a solution, all entries are again solutions up to open β. To see this join with the B expression in (1), finish again and keep the old wrappers. The original tuple on the B side carries x. The others carry prints. Local names introduced along the way can be held free.

Use the [labelled route convention](key-feedback.md#4-routes-under-a-directed-bound). In brief give each syntax node an initial natural weight. In a contraction prefix an inserted root with the weight of the variable replaced and add both the application and binder weights plus one at the result root. Equality of routes means the chosen wrappers and child indices agree in a common labelled completion at every specified depth. The facts needed are labelled confluence and uniqueness of the projection of a surviving head at a common labelled endpoint. As proved there, two paths giving the same labelled endpoint for one initial weighting do so for every weighting. A displayed wrapper persists exactly once, and its rigid c supplies that same head. Thus a common labelled completion determines agreement independently of further completion, and transport along a **specified** reduction is bijective, with inverse given by prepending. The extra parameter does not affect these arguments. The ordered tuple survives on its own rigid head as do the visible output and its position.

A proof π goes by a finite β zigzag from x to Bₐ(x,…,x). It gives d maps on routes at x. Put a route into child i of the old wrapper at B, then transport back over π. Each map increases the length of any common prefix by one. For every finite word in the children, use these maps from the outside in to specify that many choices. This specifies a coherent tree of choices. The empty word gives the initial field. Different words need only use the prescribed child indices and the selected old wrappers, with the same choices on their shared prefix. For d=1 this is the single repeated route of the proof.

For **any specified reduction** from x, transport this tree, then give every free occurrence of a in the reduct an independent bit. At each selected field read the bit supplying the visible a, the first operand of c. Thus we get one function on **all** finite words, using one finite colouring. Call the set of such functions, over the reductions and colourings, the profile of the proof.

Here are the details of well-definedness.

* One may use two fresh variables for bits and forget the distinction to open fields. These variables never supply binders, so all the same steps apply. A visible output reduces to a at the uncoloured reading, hence to a single bit name in the coloured reading. At a common labelled endpoint, the bit is independent of the path. Indeed change the initial weight at a single free occurrence of a from zero to one. The difference is exactly one at its descendant free occurrences and zero elsewhere, by the contraction rule. The uniqueness for changed weightings applies. This argument uses the common labelled endpoint, allowing the two paths to the same **unlabelled** syntax to transport choices differently.
* A colouring pushes forward along any further reduction with the same whole bit tree. Check each finite choice by labelled completion. No inverse colouring across a duplication is needed.
* Transport the proof to another spelling x′ along a specified zigzag τ from x to x′. Use the inverse of τ, then π, then B acting on d copies of τ. Insertion in a child commutes with this last transport, so every finite choice is transported by τ. A peak in a zigzag can be replaced by a valley using a labelled join at its source. The two composites to the join give the same transport by the common endpoint property. Repetition puts a finite zigzag into one join, respecting all finite choices at once. Given a colouring at y reached from x, use such a join of x′ and y on the path through x, then push the colouring to its endpoint. This proves inclusion of profiles and the reverse follows by symmetry. In particular one can always use a single join as the new proof.
* If x is unprinted, there is just one possible old position in a common completion with B. The tuple there is the only one having entries equal to x. This position stays unique under further expansion. The same holds at each of its entries by (1). Induction forces every proof to make the same choices for a given word and transport. Hence the profile is independent of the proof there.

## 5. Exact calculation on states

Return to (4), with closed O,Gᵢ and no free a in R. Use the proof opening R R s, then using O s = a and Gᵢ s = s at the state positions. Choose any joins for these latter equalities. State arguments can be changed inside the pending call without changing the choice of the old wrapper when the call is opened. Write G_w for the updates in word order, so G_{wi} s = Gᵢ(G_w s).

Define L(s) by colouring the free occurrences of a in any finite reduct s′ of s. Write u for the coloured result. Include the bit tree

    w ↦ the bit to which O (G_w u) reduces.

These readings exist since erasing colours gives a term convertible to a. The normal form is unique by confluence. L(s) is closed under shifts to children. Indeed a shift starts at Gᵢ s′, convertible after erasure to s. Join with s and push the colouring to the common reduct.

**Formula.** The profile is exactly the union over m ≥ 0 of all trees with arbitrary bits above depth m and, independently at each word of length m, a subtree in L(s).

For inclusion of these trees, expand m levels along the old tuples. At the earlier levels expose the visible a. At a terminal word w the remaining call can be left at R R (G_w s). Join the argument to the chosen s′ at that word and push its colouring along the s′ arm. With R closed, repeated old opening supplies exactly the readings of O after the corresponding updates. A proof step changing the state by a join makes the same old choices. Indeed open the two head steps over the state comparison, carrying the latter separately into every copy. The stage and tuple carrying the recursive inputs are literal. At each finite depth the old wrappers on both sides therefore match in the projected diagram. Colour only after the finite expansion and the terminal joins. The visible outputs at earlier nodes and the different terminal arguments are disjoint.

For the reverse inclusion one must allow **arbitrary** reductions before colouring, including reductions inside the recursive half. Here is a cofinal expansion.

1. At a pending call R R v develop all existing redexes in one parallel round. This contracts the first application, advancing both halves by the same internal development, and develops v. While r,z are free the half body starts at B with the old tuple r r (Gᵢ z). Extend the internal development to a finished field by completing list blocks. The selected old entries are still r r Vᵢ(z), with Gᵢ z reducing to Vᵢ(z), and the visible value is a reduct of O z. The variable head r has not supplied a binder. Denote the resulting closed half by R′.
2. The developed halves agree after forgetting weights. Complete the right half and replay the open completion with it substituted for r, retaining each copy's inherited weight. Leave the newly exposed self-applications untouched. Consume the state. In the designated entries we now have R′ R′ Vᵢ(v′), with v′ the developed state. The new states equal s whenever v does. The visible value reduces to a. The same step works again starting at R′, keeping its old choices. Any further development and finishing in its body preserves these forms. All these choices are the transported old ones by the squares moving the two head steps before the internal reductions. No label from inside an argument is needed to identify the wrapper.
3. Perform the step at every terminal call, advancing the previously exposed levels through full development and list completion too. At a finished field its old entries can be developed separately and the surrounding blocks completed with those same results. Thus the whole wave extends full development. After m such waves we have a completion of any given m-round reduction from X, with inherited transport, by the [parallel triangle calculation](finite-without-return.md#cofinal-finite-forests). For the labelled version use parallel substitution with the additive prefixes, projecting the remaining rounds past the extra completion steps as in [Key feedback §4](key-feedback.md#4-routes-under-a-directed-bound).

Push the proposed colouring along this completion. At depth m all chosen terminal halves are closed. Only their states can carry colours for the later old choices. At one such call join the uncoloured state to s, pushing its colours forward, and observe that replacing the advanced closed half by R gives the same readings. At every finite depth its selected open entry is the advanced r r Vᵢ(z), and its visible value is a reduct of O z. Substitution therefore implements exactly the same probes and updates, even at coloured arguments. This gives the required membership in L(s) at every terminal.

## 6. Tests and counts

**One child.** Take s a Church tuple of k copies of a, O the first projection and G the rotation. The tuple is normal and rotates to itself. The independent colours on the tuple give all sequences with period k, allowing shorter periods dividing k. By §5 arbitrary finite prefixes can be grafted, giving precisely all eventually k-periodic sequences. The different k give different sets, by repeating one 1 and k−1 zeros. In particular at k=1 the only tails are constant. With the literal G,O projections the same conclusion follows by lifting the fixedness proof through the state rotation.

**Two children.** Use pairs with projections L,T. Write

    P = λr.⟨a,r r⟩             u = P P                 s = ⟨a,u⟩
    O z = L(T z)
    G₊ z = ⟨L z,⟨L z,T z⟩⟩        G₋ z = ⟨L z,T(T z)⟩.

The stream u unfolds to ⟨a,u⟩. Both changes give s up to β. Give the outer a of s colour 1 and both copies in u colour 0. The stream carries a prefix of ones followed by zeros. The two changes push one and remove the first digit respectively. Thus L(s) contains the exact test for a nonempty stack after the given word, starting empty with pop at zero allowed. No finite deterministic automaton reads this test. Two different positive push counts reaching the same state would give equal answers after removing the smaller number. In fact on the words with at most n pushes then at most as many pops the prefixes of 0 through n pushes require n+1 states. The bit tree is obtained with **one** finite colouring, without any initial graft.

Back in (1), if the count is finite, all these calculations take place at printed classes by §3. For each calculation choose one address printing its uncoloured X. Every solution has a presentation containing this particular print. Start at its B output and take (2). A conversion to X at the selected child lets one transport the desired fixedness proof there by §4. This also works starting from an arbitrary spelling by a join. Thus the behaviours occur in every solution after a choice of printed alternative. With a single printed class they occur on that very class **as profiles of root proofs**, by §4. These are different conclusions. When d=1, no test excluding a single prescribed eventually k-periodic profile from **every proof** on the default can hold at finite count with a single printed class.

### Controls on all solutions

Both of the following lists have just one printed class. They use the same visible parameter and the same old tuple rule.

* **Count one.** Choose a fixed default by ordinary self-application. Print all finite positive proofs of (1) against that default, using it on both sides for failed trials. This is an effective self-referential schedule as in [Key feedback §1](key-feedback.md#1-the-two-lists-and-the-upper-bound). Given a program index construct the two normal generators with that index in the numeral interpreter, hence the literal operator and default. Check just finite traces on their syntax, with a free. Use the recursion theorem on the program index. No trial has to run the schedule to get its own syntax. At a successful trial opposite expansions give equality of the two B outputs. By the fixedness proofs the input equals the default openly. Every solution occurs, so the count on closed classes is one. This realizes all the incompatible root profiles on one class.
* **Count ℵ₀.** Let V be the normal λr p q b.B_b((r r p q b)ᵢ) with the generator names p,q still variables in the body. Use E(t,b)=D(t,b)=t I I V V p q b in the generator templates. They are normal at free arguments. With f,g installed the only print class is U = V V f g a, which opens to Bₐ(U,…,U).

For the second count take W the corresponding normal λr p q b h.B_b((r r p q b h)ᵢ). The call W W f g a h is fixed for every closed h. Use hₖ with k leading lambdas returning the first variable. Every reduct of that call still contains the literal hₖ. At a least counterexample the last operand has to be consumed. In the resulting B field the old tuple reduces to a strict subterm by the same single-path descent as in §1, giving a smaller counterexample. This uses a closed normal hₖ, which stays literal under renaming and lifting.

There are cofinal reductions of U with a uniform bound on consecutive lambdas. Expand every old U to its literal field and advance all old list stages and terminals one block. Normalize indices and decode all new prints to literal U. Each wave extends full development, since old V,f,g and indices are normal and the head contraction at each old U is the only redex inside it. The finished presentations use only the fixed templates, their applications, tuple and field binders with rigid heads, and Church numerals with two leading lambdas. The closures of these presentations under grafting introduce no consecutive binders at the boundaries. Thus for sufficiently large k, equality with U would contradict persistence of hₖ. Finally the tagged descent of §3 applies with the extra fixed f,g,a arguments, so two different such tags cannot agree away from the prints. This gives infinitely many classes. Countability is by finite syntax.

### What remains

The raw parity test, the test by the supplying occurrences, finite periods, general state updates and a stack all fail to protect these direct calls at finite count. A more selective candidate would have to handle a solution **outside** §3. A concrete next test is whether a variation inside an interpreted normal program can agree before the decoding arguments have been supplied and still carry the extra position after decoding. The substitution in §3 puts K in an already available field. It gives no such variation of a normal code.
