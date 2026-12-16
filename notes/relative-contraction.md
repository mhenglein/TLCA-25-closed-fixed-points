# When every effective extension has infinitely many answers

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7759362433) · [Rules](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7759415448) · [Bits](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7759468932) · [Oracle](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7759507338) · [Fixed names](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7759538033) · [Hierarchy](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7759558150) · [Histories](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7759606941) · [Review](../reviews/relative-contraction.md)

Can the extra equations in a classifier argument be controlled by insisting on cancellation and asking for effective proofs? **They can force infinitely many solutions in every proper computably enumerable extension while giving no new solution in β.** We quantify the gap.

A theory is an applicative congruence on closed terms containing β. Proper means strictly above β and consistent. Use finite untyped syntax, including terms with no normal form. An injection cancels on closed inputs. The main question counts fixed classes **in β**, with no extra equations.

* For **any F with at least two distinct β-fixed classes** there is a closed β-injection H. First projection identifies its entire periodic action with F's in every theory. In every proper computably enumerable (c.e.) theory retaining H cancellation, there are infinitely many fixed classes. Any two different ones are effectively inseparable on names. Proper c.e. theories with cancellation always exist.
* **If F actually has finite count n ≥ 2**, we can choose H so that in proper theories retaining cancellation whose equations are c.e. in an oracle U the finite counts are exactly

      nᵏ, k ≥ 1    if U computes a binary diagonally noncomputable function,
      none        otherwise.

  Countably infinite occurs for every U. This concerns **one H** throughout. The condition on U means it computes a total bit d(i) differing from φᵢ(i) whenever the latter is defined, for a standard enumeration of programs.
* In the finite-count case, at **every rational stage** of a computable family of proof rules, there is a new fixed class in each such proper c.e. theory, different there from all answers provable using earlier rules and one specified new equality. Its representative starts a genuine complete β history. None of its forward iterates is β-fixed.
* The Boolean and oracle effects occur unconditionally for a system whose actual β count is two. We also get a criterion for [Q001](../research/problem.md) with a sharp oracle restriction in §4. Q001 stays open.

These are ordinary results. The earlier [extension criterion](boolean-extensions.md#1-result) counted in directly indecomposable quotients without bounding their complexity. [The previous oracle test](inert-extensions.md#4-what-it-costs-to-cover-a-computable-list) used fresh symbols and required settlement of a prescribed list. Here the operator is an ordinary closed term, with no settlement assumption.

## 1. What can be enforced by cancellation

Use a c.e. set K of ground rules, each with finitely many equations as premises and one equation as conclusion. Each is β-valid, meaning the conclusion holds in β whenever the premises do. Theories satisfying the rules will be called K-theories. Closing a set of equations under K and congruence uses finite proofs, even for noncomputable sets of equations.

Adapt the [all-theory classifier](passive-recursion.md#1-a-classifier-that-contracts-in-every-theory). Recall the list with input ⟨0,x⟩. For every proof that a finite tuple x agrees with y assuming

    J(h(x)) = J(h(y))    for all closed h,       p = q,                     (1)

and every closed h print two links. They join the ordinary inputs with values h(x), h(y) to respective packets ⟨1,m,p⟩, ⟨1,m,q⟩ with m identifying the proof and h. Multiple extra premises pack into p=q by Church pairing. Use two versions of the list of proofs, ordinary and allowing K steps. Give **all** instructions separate addresses. Also print for every rule of K with packed premise p=q and conclusion u=v the links

    ⟨0,⟨I,u⟩⟩  —  ⟨1,m,p⟩,               ⟨0,⟨I,v⟩⟩  —  ⟨1,m,q⟩.             (2)

Here I is the identity. As before, J x is the classifier applied to ⟨0,x⟩. The same literal construction works because all instructions are c.e. on the finite program.

In any theory T, adjoining the J equations of (1) cannot identify the tuple unless it already agreed in T. In a K-theory this is true even on allowing K in the enlarged theory. Indeed pack all T leaves. The packet links immediately supply every J premise in T, so replay. In β all new detours through packets preserve the original argument, using β-validity for (2). Thus J is a β-injection by the list kernel. The ground rules can destroy injectivity in theories generated by zero equations. For instance require any newly true equality to make a wait for its β-proof equal I, as in [the earlier obstruction](boolean-extensions.md#6-what-a-promised-classifier-alone-forces).

With l the first projection set

    H t = ⟨F(l t), J t⟩.                                                   (3)

As in [the lift proof](passive-recursion.md#2-preserving-periodic-points-while-preventing-rotations), first projection gives a bijection commuting with the periodic actions in **every** theory. For clarity, over a loop uᵢ₊₁=F uᵢ solve wᵢ₊₁=J⟨uᵢ,wᵢ⟩ by a tuple fixed point. Two lifts agree by (1), and every periodic point is a pair. H is a β-injection. Whenever H cancels in a theory, that theory satisfies K. In (2) a true premise makes the two J values equal, and H at those two arguments has the same first field. Cancel H and project.

There is an important order of construction. In **every maximal consistent K-theory** the new J is constant. Otherwise adjoining all equations between J values would give inconsistency, contrary to the K version of (1) on the two Boolean projections, which can be sent to arbitrary pairs by h. H cannot cancel there, since its inputs with equal first field now have equal outputs. Where cancellation is needed, maximize or split **after** adding the cancellation rule. Putting cancellation of this same J in the premises used to build it cannot be justified by the injectivity argument. Even the instance on the two projections would make the tuple proof fire with no extra premise.

## 2. Forcing binary choices

Write T₀,T₁ for the two binary projections, δₖ e = λz.e z … z with k copies. We call a solution of δₖ e = I a k-way choice in the theory under discussion. In β the choices are just the k projections. We use [the ground rules for splitting](boolean-extensions.md#2-selectors-and-products) for k=2 and all other arities needed below. In particular e applied to arguments acts componentwise on application, preserves constant tuples, obeys the diagonal matrix law, and e on the k projections returns e. Use the convention that bit 1 means true, interchanging the names of the two projections as needed.

Here are the properties used. A binary choice splits the algebra into two factors, possibly trivial. The first factor identifies u and v when e u v = v, with e written as selecting the first input on this part. Constant rows and the matrix law give substitutivity in that slot. The other slot gives the second factor. The pair of quotient maps is injective by the constant law and onto by combining representatives with e. The application law gives congruences. These facts also hold for k slots. Binary choices form a Boolean algebra by composition as conditionals. This follows by splitting simultaneously along any finite collection and checking the truth tables in the resulting factors. A k-way choice gives a partition of the unit into k labelled parts, allowing empty parts, by testing individual slots. Nested binary conditionals realize the converse. See [the calculation](boolean-extensions.md#2-selectors-and-products).

Include the localizations of the rules. For any binary choice e require the rule also with each equation a=b, including the conclusion, replaced by e a b=b, with δ₂ e=I added as a premise. Use both orders of the slots, and iterate this instruction. All rules remain c.e. and β-valid, since in β every such restriction is either unchanged or vacuous. This makes both factors satisfy the rules. Cancellation of H descends separately by filling the other component identically and using cancellation in the product.

For the two given different β-fixed terms A,B include A=B ⇒ T₀=T₁. They remain different on every nonzero part. Introduce these additional rules for every pair x,y and index i

    x = y    implies    δ₂(eᵢ(x,y)) = I.                                   (4)

On the literal syntax of x,y the term eᵢ races a β-proof x=y against φᵢ(i) returning a bit. The proof gives T₀, the bit gives its projection. Use a deterministic tie rule. This is the ordinary [totalizer on names](equivariant-numberings.md#1-setting), with no extraction of code from an unknown λ-argument. The rules are β-valid regardless of the winner.

In a proper K-theory choose x,y equal there and different in β. The eᵢ for these x,y are all binary choices. Whenever the diagonal bit is defined they are already its projection in β. If an atom exists in the Boolean algebra, restriction of each eᵢ to that atom is either the whole atom or empty. Hardcode a representative of the atom. With any oracle enumerating the theory, race the two corresponding equalities to determine the bit and complement it. This computes binary diagonal avoidance. Hence without that power the Boolean algebra is atomless. Applying its choices to A,B gives infinitely many different fixed classes by the application and constant laws, with distinctness witnessed on a nonzero part of disagreement.

For any two different fixed classes a,b, even if they coincide on some parts, the terms eᵢ a b are fixed. On convergent diagonal bits they attain the corresponding answer. Thus if the theory is c.e. the two classes are effectively inseparable. Explicitly, given disjoint c.e. supersets of their names, choose by the program recursion theorem an index i waiting for eᵢ a b to enter either superset and returning the bit for the other answer. Entry is impossible. This uses only the chosen extra equality and the two names. It works for H directly as well.

## 3. Exhaustion and names

Assume now that a₁,…,aₙ exhaust the distinct β-fixed classes of F, with n ≥ 2. Include the [actual assignment rules](boolean-extensions.md#5-where-actual-exhaustion-enters). Namely use a total computable operation s on syntax respecting β with s(aᵢ) the ith projection, obtained by searching for the class on the fixed promise. Outside the promise use the same wait with redirects to any strictly smaller equivalent name found first. Each such chain is finite and ends at a common minimum on a nonfixed class. Include the following rules in K before building H

    x=y           ⇒  s(x)=s(y)
    F x=x         ⇒  δₙ(s(x))=I,     s(x) a₁ … aₙ=x
    δₙ e=I        ⇒  F(e a₁ … aₙ)=e a₁ … aₙ,    s(e a₁ … aₙ)=e.

Split conclusions. These are β-valid. In each K-theory the fixed classes correspond bijectively to the n-way choices, by the last two lines. The condition that s is well defined in a quotient does not make it λ-definable there.

In a consistent factor with no nontrivial binary choice the count is exactly n. If there are k atoms forming the unit, each chooses one of n labels independently, giving nᵏ possibilities. In an infinite Boolean algebra there are infinitely many choices even on two labels. This proves the restriction on finite counts. In particular one can have arbitrarily many quotient solutions without having more than the original n in any one indecomposable factor.

Rotating the labels gives a computable map σ without fixed points on the quotient solutions

    σ(x) = s(x) a₂ … aₙ a₁.

The formula is computable on names. On every nonzero part carrying a single label the output has the next label. Alternatively the n-choices are distinct after rotation by their partitions of the nonzero unit. Thus σ respects quotient equality, preserves solutions and moves each of them. For H use first projection followed by this operation and the unique fixed lift, computable from the representative by the loop construction in §1.

**One effective isomorphism type.** For any two such proper c.e. theories and operators, even with different n, the equivalence relations on the respective c.e. sets of fixed names are computably isomorphic. To see this build a back-and-forth of finite matches xⱼ ↔ yⱼ preserving and reflecting equality. For a new x choose y by a binary decision tree of raced bits (4) in the second theory. Its possible outputs are the earlier yⱼ and σ(yⱼ), with a fixed anchor as default. All choices of bits, including nontrivial ones, give fixed values by the application law.

By simultaneous program self-reference let the bits wait for the same first evidence of either x=xⱼ on the source side or y=yⱼ on the target side, in a common deterministic search. The former selects yⱼ, the latter selects σ(yⱼ). A target-first result would contradict its own equality, so cannot occur. If a source equality occurs, the earlier correspondence makes every resulting equality correct. With neither event there are no matches to old classes on either side. Use padding by identity redexes to make the new literal name fresh, taking the padded name in the search. Alternate directions, taking each unused fixed name in an effective enumeration in turn. This gives mutually inverse computable maps on the promised domains. There is no inference of a closed implementation.

This equivalence relation contains a computable copy of every c.e. equivalence on the natural numbers. Run the same one-sided extension along the numbers using that equivalence as the source comparison. Despite universality it is not precomplete. A precomplete numbering admits no total computable fixed-point-free map, by totalizing the diagonal application followed by the map and using program self-reference.

## 4. Attaining the bounds

Conjoin the H cancellation rule to K **after** building H. All the resulting rules are β-valid. For any k ≥ 2 use one closed name z waiting for an inconsistency in any of the k theories generated using these rules and one equation z=πᵢ for the ith k-way projection. On the first hit return that projection. This is impossible since the equation used would hold in β. Thus all k theories are consistent. None of the equations holds in β, since this would contradict consistency at a different projection. In particular we have proper c.e. extensions with cancellation. They have infinitely many fixed classes by §2, without needing exhaustion.

Each starting theory has a consistent extension retaining cancellation in which all binary choices are projections. To see existence take a maximal consistent theory satisfying the rules above it, using finiteness of proofs along chains. At a nontrivial choice, projection onto either nontrivial factor gives a strict consistent enlargement preserving all rules by §2. This would contradict maximality.

For the effective bound, code the truth values of all ground equations by a bit stream. Congruence, consistency, the initial equation, all required rules and

    δ₂ e = I    ⇒    e = T₀ or e = T₁

give a computably enumerable set of forbidden finite patterns. Use the computable binary tree that checks the first m steps of this enumeration on prefixes of length m. It has an infinite path by the preceding paragraph. A binary diagonally noncomputable function computes such a path. At a node with arbitrarily long extensions, produce an index for a program searching for a child whose tree has an empty finite level and returning the number of the first such child. The diagonal bit avoids that child. Iterate. This argument does not require deciding consistency or maximality of the constructed path.

For k=1 use just one of the two initial equations. This extension is proper by that binary starting equation. For k ≥ 2 choose one such path above each of the k starts and intersect their theories. The quotient is the **full product** of the k quotients. It maps injectively to the product by definition and z applied to arbitrary representatives gives surjectivity. It retains cancellation. It is proper as well. For example z belongs to no projection class in β, but in the intersection δₖ z=I, impossible for such a β term. The intersection is decidable in U. The count under exhaustion is nᵏ. Necessity of the oracle for any finite count was proved in §2. All rule families below can be included before H is constructed.

**Consequence for the unrestricted problem.** Fix any oracle computing binary diagonal avoidance. The following condition is equivalent to the impossibility of finite β counts above one.

> For every closed β-injection G fixing two distinct classes and every m there exists a proper directly indecomposable theory, decidable in the oracle, retaining G cancellation and having at least m G-fixed classes.

Indeed given infinitely many β-fixed classes, protect any m by adding rules making each pairwise identification imply inconsistency, including their localizations. Use the same waiting start, maximality argument and binary tree with cancellation for G. Include the binary laws so the absence of nontrivial choices precludes a product, by the two different projections in a product. Conversely a finite example gives (3), precluding m=n+1 since every such factor has only n. With an oracle unable to compute binary diagonal avoidance the displayed condition fails already for the construction of §2 starting at the identity operator and two distinct normal terms. It has no such indecomposable extension even c.e. in that oracle.

## 5. A strict hierarchy inside every proper c.e. extension

Here we use a feature of one equation. A finite delay of any size can be spent actually iterating F before reaching the requested answer. With no answer this gives a complete history in pure β.

Start with the rules of §§2–3 for the finite list, called K₀. Index stages by the rationals in their usual order using any computable enumeration without repetition. For each literal premise p=q and rational r use the least theory Bᵣ(p,q) generated by

* K₀ and p=q,
* the new rules below at stages **strictly less than r for this same premise**.

For each program e prepare a closed start W=W(r,e,p,q). At computational depth j from zero run a common bounded search for p=βq, returning a₁ on success. Otherwise allow the program e to win if j is at least the natural code of (r,e) and the bounded computation has returned t with a checked Bᵣ(p,q) proof of F t=t. Return t on a win. At a miss output F applied to the next computation, with j increased by one. Add the ground rule

    p=q    ⇒    F W=W.                                                     (5)

The common search for the premise has exactly the same progress at j for **all** programs at this premise. Use finite proof certificates including enumeration traces. By the [recursion theorem](equivariant-numberings.md#1-setting) supply the names of the stage programs and the common enumerator of rules from their own compiler index. Only the finite codes and bounded checks are needed to emit a layer. A finite exit returning t at depth j gives W=β Fʲ t. This is a c.e. construction, with no transfinite proof search.

**Soundness on a dense order.** At a false β premise all these rules are β-valid. At a true one let b be the first successful depth of its common search. All instructions with code ≥ b return the anchor after b iterations if still waiting, and none can have accepted a program before b. Thus only finitely many instructions could fail. At a least rational stage among actual failures, every earlier rule for this premise is β-valid. Any certified t used at this stage is therefore genuinely fixed. Its finite iterate is fixed too, contradicting failure. No assumption of a least rational stage overall is used. Include the new rules and localizations in the family K sent to §1. The certificates in (5) still use only the specified Bᵣ, with no extra rules from the later compilation.

**Strictness.** Let T be any proper c.e. theory satisfying all these rules, and p=q a new equality of T. At each r there is a W fixed in T by (5) whose T-class has no representative fixed in Bᵣ(p,q). Indeed by self-reference choose e to search for a Bᵣ-fixed t with

    t = σ(W)   in T.

On finding it, output t and its earlier proof. The β search never succeeds. Any win gives W=β Fʲ t and hence W=t=σ(W) in T, impossible by §3. Thus there is no win and the computation forever gives genuine β steps Wⱼ=β F Wⱼ₊₁. If W agreed in T with any earlier solution, rotating that solution in Bᵣ by σ would have supplied the requested witness. T contains Bᵣ and the compatibility rule for s. This proves the claim.

So in one final T, each stage adds a solution missed by the combined earlier proofs. Distinct stages give distinct T-classes, since any earlier (5) is among the available rules at the later stage. No forward iterate of W is fixed in β. It would be an earlier solution equal to W in T. The β histories at different stages cannot meet, even with different forward shifts, by T fixedness. The same strict increase holds over H by §1, which identifies fixed classes compatibly under passage to a larger theory.

**Actual histories for the injection.** Include the instructions (5) also for every closed G, using G everywhere in the waiting computation and a standard fixed point Θ G as anchor. Include the code of G in the delay bound and use Bᵣ with all earlier instructions for this premise. The same finite-window argument proves β-validity simultaneously, with no cancellation requirement on G. Thus after building H choose G=H and repeat the diagonal argument with the lifted rotation of §3. This rotation also works in Bᵣ because the periodic bijection holds in all theories. Now the Wⱼ are actual β histories for H, hence all T-fixed by cancellation. Their first projections give β histories for F whose starts still escape every earlier fixed image, since a fixed representative there would lift uniquely and agree after passage to T.

Even deciding membership in the earlier image on the later fixed promise is c.e.-complete. Let e additionally accept a given c.e. event by returning a₁ and its proof. The earlier representative branch remains impossible. A positive event yields W=β a₁, and without it the preceding argument excludes the entire earlier image. Membership is c.e. by enumerating the two proofs. No negative oracle was used.

**Boundary.** Dropping the F layers at misses gives the entire rule argument without the history assertion for an arbitrary finite system. With the [two common fixed answers](closed-arguments.md) one obtains a concrete control for §§2–5. Use both equations as the promise, use their conjunction in the assignment rules, and impose cancellation only for an auxiliary instance of (3) that encodes these rules. The solution count of the original pair in β is two and every proper c.e. theory with the auxiliary cancellation has infinitely many common answers. Each consistent factor satisfying the rules in which all binary choices are projections has just two. This tests the rule mechanism without claiming a single operator with finite count above one.

The crucial unresolved implication is to put a new answer back in β. In the one-equation case take the actual H history above. Can one obtain a proof of fixedness of any such tail already in Bᵣ(p,q)? This would contradict strictness. Invoking the rule for W to certify its tail at the same stage would lose the induction proving β-validity.
