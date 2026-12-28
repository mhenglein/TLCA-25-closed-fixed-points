# Identical observations and actions can hide a change from one to infinitely many

28 December 2026 · [Question](rows-plan.md) · [Lean input](Surface13.md) · [Review](../../reviews/moves28/rows.md) · [Replay](rows-replay.md)

All equalities below mean β-convertibility of finite untyped terms unless stated otherwise. Programs are closed except at explicitly open names. We call H_z a row of a closed family when there is a single closed operator O with O z = H_z for all z. Periodic means return after a **positive** number of iterations.

## 1. Statement

Let δ = λx.x x, Ω = δ δ, I = λx.x, π₀ = λa b.a, π₁ = λa b.b and Kᵢ = Ω πᵢ. These are the two rigid zero arguments of [the one-tuple construction](../keys28/probes.md). A pair is written ⟨a,b⟩ = λp.p a b.

There exist a closed family H_z, fixed actions F₀ and F₁, a reference parameter A and a state D with all of the following properties.

* (H_z U) Kᵢ = Fᵢ(U Kᵢ) for **every** z, U, i. Each Fᵢ is injective on β-classes and has countably many disjoint cycles of each least period p ≥ 1.
* The only pair of periodic values of the Fᵢ supplied by one U is (D K₀,D K₁). The two periods may be different. Consequently every periodic state of **every** H_z has this pair. No assumption on separation of U by the two probes is made.
* If z = A then D is the only periodic class of H_z and is fixed. Otherwise a single closed map embeds all closed β-classes into the fixed points of H_z. There are also countably many disjoint cycles of every least period p ≥ 1 in that row. Thus the total fixed-point counts of individual rows are exactly 1 and ℵ₀ respectively.
* Equality (H_z U) I = (H_w V) I implies z = w. When z ≠ A it is equivalent to z = w and U I = V I. Hence periodic states of inequivalent rows differ already at I.
* For **each** searchable β-saturated predicate P in the sense of `Histories.Search` and `ClosedUnder`, some closed r realizes P(x) iff r x = A. The family λx.O (r x) therefore returns a singleton operator on acceptance and an infinite one otherwise. The probes, actions, A and D are independent of P.

The checked statement is `W26.Switch.onePairEveryTest` in [Surface13](Surface13.md). Inspect `Answer`, `Profile`, `Conclusion.Spectrum`, `Engine` and `Spin.Cycles`. This classifies the operators **returned** by the family. For its own fixed points the equation is X = H_{r X}, quite a different equation. For a diagonal operator λU.H_{q U} U the equation is U = H_{q U} U. Neither total count follows from the family statement.

## 2. Two uses of one-block classification

Use [JointImages.Block](../../formal/FrontierResearch/JointImages/Block.lean) for the searchable β-saturated set of inputs whose first projection is either K₀ or K₁. Membership is witnessed by a finite conversion to one of the two targets. It is inhabited. Choose the resulting C and write

    T(f,z)   = C ⟨f,z⟩
    M(f,z,v) = Ω (T(f,z)) v.

The equality T(f,z) = T(g,w) holds exactly when both f and g are keys, or f = g and z = w. Indeed the kernel theorem gives joint membership or equality of pairs, and projections recover both entries of equal pairs. Thus all parameters agree at either key. At I the parameter is separated since I cannot equal a rigid zero. Rigid cancellation of Ω in M gives equality of both the label and the value. No projection out of Ω as a λ-program is assumed.

Independently choose B for the inhabited searchable β-saturated predicate that the two projections agree. Put A = B ⟨I,I⟩. Now B ⟨a,b⟩ = A iff a = b. By [JointImages.Main.equation](../../formal/FrontierResearch/JointImages/Main.lean) write the given P(x) as a x = b x. Use r = λx.B ⟨a x,b x⟩. This proves `Gate.allPredicates`. A is a parameter. Nothing here requires B A = A. Both choices are existential choices of finite closed terms from the library theorems.

## 3. Printing with the probe free

Use the [C021](../../research/claims/C021.md) list L_f with start Church zero, step Church successor, partner constantly zero and printer

    λn.M(f,A,E n f).

L_f(v) denotes literal insertion of v into its old position with the indicated data. In particular open f stays free during the insertion. Define

    H_z U = λf.Ω f (L_f(M(f,z,U f)))
    Fᵢ v  = Ω Kᵢ (L_{Kᵢ}(M(Kᵢ,A,v)))
    D     = (λx.H_A (x x)) (λx.H_A (x x)).

These are macros for the actual terms in `Loom` and `Switch`. Capture-avoiding substitution and `TagA.atKey` give the law in §1. The Fᵢ carry the new stamp. They are the **same across z**. They need not equal the unmarked actions in the earlier note.

Here E is a closed enumeration of programs whose pair of values returns, up to β. As in [the earlier compiler](../keys28/probes.md#6-supplying-the-list-from-finite-certificates), use Eₐ = (interpret a) (lit a). A trial at a Church numeral uses one finite tree encoding a candidate program, two exponents minus one and two finite common-reduct certificates for the positive powers of the **stamped** Fᵢ built using Eₐ. Check both by the finite syntax checker. Empty data at zero and any failed trial give D built with Eₐ. Otherwise interpret the accepted candidate. Compile the procedure in a and the numeral, then take a code a for that very procedure up to β. This realizes its own Eₐ. Every true pair of returns admits finite witnesses after replacing a program by its interpreted representative. `Make.compile` proves the program conditions including coverage, `Loom.build` and `existsReader` install the list. There is no assumption of a closed quotation function on running programs.

At parameter A, every U with a returning pair is printed against D with **f still free**. The two expansions `Loom.frontStep` and `backStep` at a link and lifting through its ancestors identify the two list outputs. Thus H_A U = H_A D = D under the binder. This does not use η. Since D is fixed it supplies a returning pair. At a coordinate, Fᵢ(U Kᵢ) = Fᵢ(D Kᵢ) with both arguments periodic. Apply a further common positive multiple of their periods minus one. This cancels without global injection, and proves U Kᵢ = D Kᵢ. All link endpoints now agree at that key. The [list kernel criterion](../../formal/FrontierResearch/Links.lean), then cancellation of the two Ω heads, give global injection of Fᵢ. Every H_z-periodic U has a returning pair by the law, so its observations are the same. For H_A itself cancellation on the periodic part yields U = D.

## 4. The actions still have many separate cycles

For a fixed i and a closed transition s use the delayed external key of [the earlier argument](../keys28/probes.md#3-hiding-an-arbitrary-state). Write W(x) = ⟨Ω,x⟩ and d(w) = ⟨Ω,s (w π₁)⟩. Put

    R = λr w.Ω (w π₀ πᵢ) (L_{Kᵢ}(M(Kᵢ,A,r r (d w))))
    J x = R R W(x).

The equation J x = Fᵢ(J(s x)) follows by contraction. The proof in [§§3–5](../keys28/probes.md#3-hiding-an-arbitrary-state) carries over with the following important changes, all checked again in the combined input.

* The old value at the literal list is now a stamp. It is a zero and remains wider than a whole-key edit since its recursive payload does. Thus `oldPair` finds an edited reduct of the stamp with the original size bound.
* On the other side the matching old or printed entry equals a stamp of a value. Peel the rigid head a second time to obtain an edit of the payload (`peel`). No equality of the edited C calls is required. The payload is strictly smaller than the original exposed term. The condition `Back` concerns the value **inside** the stamp. The second coordinate of every printed program returns.
* This gives the same impossibility of supplying a J value together with a return at the other key by induction on the original reduct size. The single-coordinate descent also uses the extra peeling operation. Equality J x = J y holds iff sⁿ x = sⁿ y for some n ≥ 0. A return after m steps holds iff sⁿ x = sᵐ⁺ⁿ x for some n ≥ 0.

For s = I this embeds the closed β-classes among the fixed points. Take the finite rotating packets of `Rotor.allPeriods` to obtain the asserted cycles. Only a supply of such cycles is needed. Countability follows from finite syntax. This part is packaged by `Conclusion.closedProbes`.

## 5. Many suppliers with exactly the same observations

Take z ≠ A. In the closed list at f = I every printed endpoint is convertible to M(I,A,v) for some v, including the partner. The old stamp M(I,z,u) cannot equal any such endpoint by §2 (`everyTag`, `missed`). If two row outputs agree at I, join their exposed lists. The [selection lemma](../../formal/FrontierResearch/FixedTraces/Select.lean) follows the old value in the first list. It meets an old or printed value from the second. Only the old one is possible. Cancel the stamp to obtain z = w and U I = V I. The converse follows by congruence. If just the second parameter differs from A reverse the comparison. If neither differs then z = w already. A periodic state is in the image of its row by choosing the predecessor along its period, proving separation for periodic states.

For arbitrary closed s set

    R_f = λr w.Ω f (L_f(M(f,z,r r (s w))))
    V x = λf.R_f R_f x.

This is `Switch.rise`, `trail`, `supply` and the closed map `offer`. Unfold under the abstraction to see V x = H_z(V(s x)). Equality V x = V y implies equality at I. Join R_I R_I x and R_I R_I y at any common reduct t.

By weak head factorization each path either stops before supplying the last operand, with that operand reducing independently, or has exposed Ω b p with p a reduct of the list on the stamped recursive call. In the first case the left child cannot have shape Ω b. The alternatives cannot mix. Two pending paths give x = y immediately. For two exposed paths the old entry must again meet the old entry by the mismatch with every print. The selection lemma gives their common reduct of size bounded by the list field of t. Peel the Ω of the stamp. Its last operand gives a common reduct of R_I R_I (s x) and R_I R_I (s y) **strictly smaller than t**. Induction therefore gives sⁿ x = sⁿ y for some n. Conversely iterate the equation for V. More generally, cancelling m row steps at I and applying the same descent gives

    H_zᵐ(V x) = V y    iff    ∃n ≥ 0, sⁿ x = sᵐ⁺ⁿ y.

See `examine`, `measure`, `recover`, `peelIter` and `exactMove`. Identity gives an injection of every closed β-class into the fixed points of H_z. Rotating packets yield the least periods in `Spin.exact`. No step assumes distinct finite observations or distinct Böhm trees. Together with §3 this proves the exact row counts.

## 6. Separation, recovery and the open implication

Here is a further **ordinary** consequence of [the earlier cover result](suppliers.md#3-what-a-collision-excludes). Fix U. The map J z = H_z U is closed and J z K₀ is independent of z. In particular J Ω K₀ = J (Ω π₀) K₀ with two inequivalent zero inputs and a zero argument. Hence no closed L can even satisfy L(J Ω) = Ω and L(J I) = I together. A decoder operating on J z I could be composed with evaluation at I and is equally excluded. The same argument applies to the injection V at s = I in any nonreference row since all its values have the common tuple. This uses the ordinary simultaneous collision theorem cited in that note, separately from the Lean proof of §1. Separation by equality is weaker than a uniform decoder.

For a finite counterexample one still needs to keep more than one class while controlling **every** solution. This family gives singleton on acceptance, infinite on failure. [The reverse and moving tests](moving.md) explain why simple gates do not change this into two fixed classes. The next question is whether choosing the parameter from the candidate itself can isolate exceptions while defeating the infinite family.
