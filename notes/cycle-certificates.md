# What can vary at a marked cycle?

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7811996449) · [Copying](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7812259967) · [Open preimages](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7812477650) · [Review and checks](../reviews/cycle-certificates.md)

In the [fixed-proof program](moving-phase.md#1-two-schedules), can an open solution interpolate between a surviving position and the unique fixed point? There is a strong restriction even **without** an open periodicity proof. Suppose Y(z) lies in the image of every positive power of F with z free. The preimages can be unrelated. If at any unsolvable input Y hits a surviving position, **Y already equals that position openly**. An unsolvable here can expose arbitrarily many binders before it diverges.

The result has a quantitative version for a single preimage. It bounds the depth even if Y(u) is written using the entire program as a subterm or the chosen proof of membership in the image is very long. We also obtain a test on the arguments of **any** such family, using the least sensible λ-theory. At a surviving position, even with solvable arguments, an openly periodic family varying openly would rule out a finite count at its period.

Neither the survival of the proposed swap nor coverage of its square is proved. A first test of the identification proof itself fails by duplication (§5). [TLCA 25](../research/problem.md) remains open. These are ordinary arguments on all finite untyped λ-terms with pure β.

## 1. The estimate

We recall the operator. Use the [literal list and dispatcher](fixed-endpoint.md#3-charging-a-match-between-different-colours) with Church pairs, distinct normal tags and only the following links, for a prescribed finite permutation σ.

    F[z] = L(⟨0,z⟩),       Xᵢ = L(⟨1,i⟩),       p = L(⟨2,I⟩).

    ⟨1,σ(j)⟩ — ⟨0,Xⱼ⟩         actions
    ⟨2,I⟩    — ⟨0,p⟩          anchor
    ⟨2,I⟩    — ⟨0,q⟩          every actual closed proof q = F[q]
    ⟨4,I⟩    — ⟨4,I⟩          filler

The table includes the proofs on divergent terms. Each link gives equality of L outputs, so p is fixed and every certified q equals p. The exact list kernel gives injectivity of F since each component has at most one tag-0 vertex modulo β. Thus F[Xⱼ] = X_{σ(j)}. A cycle survives if it is disjoint from p. Use the sparse action addresses of [Moving phase §2](moving-phase.md#2-which-collisions-are-possible), which also ensure that different surviving names are distinct. A name for a position returning to itself under σ cannot survive.

Write d(s,t) for the least number of parallel rounds **from s** to a common reduct with t, with no limit on the other path. A round contracts any subset of the redexes present initially, inside first. A template needs z if it has no z-free reduct, equivalently no z-free representative. Let k(i) be the least address of an action into i, starting at zero. Write i₀=i, iᵣ₊₁=σ⁻¹(iᵣ).

**Theorem.** Suppose Y(z) needs z, u is closed and has no head normal form, and Y(u) = Xᵢ with Xᵢ surviving. If Y(z) = Fⁿ[T(z)] with z free, n ≥ 0, then

    d(Xᵢ,Y(u)) ≥ ∑_{r<n} (2k(iᵣ)+4).                                    (1)

If u has **no abstraction reduct**, add 2l+4 on the right, with l the least address of a fixed-proof release. The additional term excludes the explicit anchor. Here we complete anchor packets to literal p and treat p as a further label, as detailed below. The ordinary unsolvable case has no such general extra charge. Take Y(z)=z and u=Xᵢ.

All bounds use the literal list spellings above. No equality between programs implementing the same action on closed inputs is presumed.

## 2. A finite tree at a given price

Take h = d(Xᵢ,Y(u)). We can continue the common reduct to the following tree obtained from Xᵢ in h waves. The waves can each take many steps. What matters is that a wave extends the full development of the redexes already present. Then the [parallel triangle](finite-without-return.md#cofinal-finite-forests) gives a genuine forward path from **any** h-round reduct to this tree.

A label is a finished list under λa with its own fresh local name. Initially Xᵢ is one label with its old literal pair and no children. Within each label use the standard ordered forests, with stages H and terminals G, and normalized indices. Each stage has a wrapper a M. In the initial label and in the labels born later the old M has tag 1 or 2. In an added wrapper use one of the following.

* A pending guard as described below.
* A decoded pair. Tags 1, 2 and 4 have their normal data. At tag 0 an action contains another label starting from Xⱼ. The anchor contains another label starting from p. A proof release contains a reduct of its q, an arbitrary closed leaf.

Thus a child **label** is reached inside a packet. A child **stage** within one forest is a different descent. Each label starts with local age zero, including the initial label.

One wave performs the following advances at all old positions.

1. Advance each H and G by one complete front or back block, normalizing the new indices and moving older wrappers intact. Leave each new print at its raw spelling on the normal numeral. This takes the full development outside old payloads and completes it, since the generators are normal.
2. Inside each old decoded packet advance its child label by one wave, if present, or perform full development in the arbitrary release leaf. Normal data need no work. These advances commute with moving the wrapper, whose a is never supplied.
3. In each old pending print at address k take one successive contraction through the following prefix, where Nₖ = λh.h I … I has k+1 separate operands.

       Nₖ I Cδ Nₖ ⟨Nₖ,δ⟩   →   I I … I Cδ Nₖ ⟨Nₖ,δ⟩
                             →*  I Cδ Nₖ ⟨Nₖ,δ⟩
                             →   Cδ Nₖ ⟨Nₖ,δ⟩

   Here δ distinguishes the two sides and Cδ is closed normal. There is only one redex at a time in the first k+3 steps. In the wave of step k+3 finish the decoding by a fixed forward path to the literal packet. A newly decoded child label starts unchanged. These are the literal outputs of [the dispatcher](fixed-endpoint.md#literal-dispatch-and-sparse-addresses), so this convention never has to reverse a conversion.

No wave acts recursively on a label born in that wave. Each wave is finite and extends full development by the three checks. Within a label born at time b, a print at address k first appears no earlier than b+k+1. Only one extra level of stages is created per wave. The print decodes no earlier than

    b + (k+1) + (k+3) = b+2k+4.                                        (2)

At every pending stop **all subterms have a head normal form**. Indeed the normal ingredients have this property. The I prefixes reduce to I or Cδ, and Cδ Nₖ reaches a binder discarding the final tag and giving a pair, hence has a head normal form even before the tag is supplied. The whole call gives a pair. This claim would not follow just from eventual pair exposure for a general computation. We finish the rest of the dispatcher at once, without storing its intermediate states.

## 3. Reading an open predecessor inside the tree

Pull the path from Y(u) to this tree back to a reduction of Y(z). The resulting term R agrees with the tree except for disjoint places where R has head z with some number of operands, possibly zero. At each such place the concrete subterm is a reduct of that expression at u. For clarity, keep whole inserted copies marked. Skip internal steps in a mark. When an inserted abstraction is used, put the whole application under that mark, retaining its operand in the open expression. Outside marks copy, erase and substitute in both expressions. The specialized arguments of a swallowed application still reduce to the concrete operands. One may enlarge a mark to the maximal application with the same variable head. This is the [mask argument](open-payloads.md#5-combining-the-two-substitutions). Each marked concrete subterm is unsolvable since an unsolvable applied to any list of operands remains unsolvable, also under fresh local names.

Suppose R is equal openly to a positive F power, with its concrete tree rooted at a surviving position. We show it reads as a finished label with changes only inside packet data. The generators, normal indices, tags, pending guards and normal subterms admit no such mark. Nor can a wrapper headed by a, a Church pair or its bound head spine be a mark. At the exterior a maximal mark could therefore replace a whole label, a stage, a terminal or a tail application. A proper left prefix of one of these spines is excluded by maximality.

Such a change blocks every continuation to a finished label. A neutral z head cannot reach a binder or a finished stage or terminal. In an intact stage the successive complete front blocks carry the old tail as a suffix. At a finished stage endpoint factor the weak head steps first. As in the [finished forest argument](finite-without-return.md#reading-a-finished-forest), the five arguments force a block boundary. Each tail application with an intact stage operator stays split since that operator has no abstraction reduct, and a neutral operator also stays split. It cannot give a terminal with immediate operator admitting a binder. Thus at a damaged tail, even after preceding insertions, a smaller required comparison asks for the damaged stage or suffix to finish. This is impossible by induction down the target tail and its children. Yet R must reach a finished label by confluence and cofinality on the literal F side. This proves the assertion at the current label. No assertion about the exterior of a child label is needed until that child has a positive open depth requirement of its own.

**Reading the child.** Write R = F[V] by open β, where V has n−1 more open layers. It needs z, since a z-free reduct would give R a z-free representative. Finish a join of the two labels starting from R and F[V]. In the latter reading follow the old packet ⟨0,V⟩. It persists in the finished forest. It cannot be matched by a newly printed packet in the R reading, since those are closed and this packet needs z. Consequently it meets a reduct of an **existing** packet of R, by the same block and tail argument. The payloads can mention local names, which stay free in this argument. A pending guard is also closed. Among the decoded packets only tag 0 can meet the old packet, by rigidity of pairs.

The second field of the selected packet in R is equal to V openly and needs z. On restoring u it reduces to the corresponding child or leaf of the concrete tree. Its class has to be X_{i₁} by F[V(u)] = Xᵢ and injectivity on closed inputs. In particular the field cannot be an anchor or a release. It must be an actual action child descending from X_{i₁}. This argument also eliminates all earlier local names from the class, even if some are still present syntactically.

Now use the selected open field **before the last join**, and its actual concrete child in the original h-wave tree. They have the same mask property as before. Repeating gives n child labels in succession in that one tree. Each consumes the time in (2) at an address at least k(iᵣ), proving (1). We have used no bound on the cost of the open equations.

**Final mark at a zero.** When u has no abstraction reduct we can keep the original marks without swallowing any arguments. They are closed zeros. Even if we enlarge to maximal spines during the structural check, the selected field still contains an original mark because it needs z. At n=0 use the root itself. In the entire remaining concrete subtree, closed zeros can occur only inside proof release leaves. Indeed the exterior stages, terminal spines and tails contain the free local a, the whole labels are binders, and pending or normal syntax is solvable. Apply this inspection recursively also to children from the explicit anchor. A proof release of address at least l has therefore decoded in that remaining subtree. This costs at least another 2l+4 waves. For general unsolvables a whole label can itself be the last mark.

## 4. Consequences for interpolation and counting

Call a template deep here if for each n it has an open preimage under Fⁿ. The proof of (1) works with one depth at a time and a fixed finite h. Consequently a deep template hitting a surviving name on an unsolvable has a reduct omitting its argument. By confluence it equals the name openly. For a finite tuple of unsolvable arguments use the same proof with separate marks, requiring that no reduct omit the entire tuple. At least one free parameter then persists at every chosen predecessor and the same h bounds the depth. Thus the conclusion is simultaneous and open.

Here is a stronger statement about **which inputs** can give a hit. For any deep Y consider the predicate on closed t

    Y(t) = Xᵢ.

This predicate, if true, stays true on replacing an unsolvable anywhere in t by **any term**, keeping the whole expression closed. Indeed for the selected occurrence abstract its local variables from the unsolvable and put a fresh argument w applied to those variables at the hole. The abstraction is still unsolvable. Composing this context with Y preserves all open preimages. The conclusion just proved gives equality even with w free. Substitution restores the replacement with its local variables. The same proof applies to any β-representative.

In particular the predicate respects the least sensible λ-theory, generated over β by identifying all unsolvables, **in its argument**. Each change in a finite derivation is covered in both directions, using closure of the context as above and closing any extra free variables of the derivation. Substitution instances of unsolvables stay unsolvable by the head calculation. At a term with finite Böhm tree, expose its finitely many head forms and apply the result to each unsolvable leaf. The hit holds on the entire finite pattern of binders, variable heads and arities, with completely arbitrary terms in the omitted positions. In fact equality holds with independent free parameters applied to the local names there, by the simultaneous version. This last conclusion is for finite trees. There is no replacement of an infinite tree by a finite observation in the proof.

**The square.** Suppose the fixed set of F² is finite. For every Y(z) satisfying Y(z) = F²[Y(z)] openly, all closed instances agree. Indeed finite exhaustion gives a total computable classifier on closed inputs by searching for conversions to fixed distinct representatives. Such a β-invariant classifier is constant by [the waiting argument](protected-class.md#3-when-can-a-classifier-give-two-answers). In particular a single hit at a surviving name gives the same hit at Ω. Since Y is deep, it already equals that name openly. The same assertion holds at every positive power with finite fixed count. Thus an openly varying periodic family hitting a surviving name even on **one solvable input** would force infinitely many classes at that power. At finite count this is a restriction on every presentation of a marked position.

The default behaves differently. Put D = λd z.F[d d z] and Y(z) = D D z. This template is openly fixed, so every closed value is p. It needs z. One can use full development waves, finishing both setup steps to a new label on the unchanged call. In the body of D the only redexes away from the neutral d d z are in the list. Equivalently use [open transport §2](open-transport.md#2-keeping-the-whole-open-family-apart) since every positive power of F retains its old input. Thus survival is equivalent to exclusion of openly varying, openly fixed families hitting the position at a closed zero. Deciding this exclusion still requires separating the position from p.

**Realization with surviving cycles.** The estimate and argument test also apply to the [rate schedule](moving-phase.md#3-protecting-all-the-cycles-by-a-rate-test). In that different program every prescribed cycle survives, even a fixed name. Its releases at tag 0 still give p, by the certified periodicity. Decode each to a pair with its actual second field left as the arbitrary leaf. The decoder still has the same prefix and discarding binder. The kernel and injectivity proof are unchanged. Use l for the first such release. Thus, for any positive integer m, a single closed injection F can have all the following properties.

* There are m distinct fixed classes at which **every** deep open template hitting on an unsolvable is constant openly.
* A further fixed class is the sole value on closed inputs of a deep open template needing its variable. Choose the threshold B > 2. The same D D z has forward rate at most two because it exposes one literal layer in two steps, so every closed instance equals p.
* The fixed set also contains a closed injection of all closed β-classes by [the two-delay construction](moving-phase.md#4-two-delays-on-the-same-orbit). These additional classes preclude a finite example here.

Consequently the existence of arbitrarily many such isolated fixed classes even together with a variable-dependent family constant on closed inputs does not secure the upper bound.

## 5. Why adding the two costs needs another argument

Consider a putative join of the two positions of a swap. Choose one minimizing the sum of the parallel budgets. In the [matched comparison](moving-phase.md#2-which-collisions-are-possible) there must be an action from each of the two excess colours matched to a different colour, on respective sides. A direct match between the two action colours gives a strictly smaller comparison between the opposite predecessors by [the joint deduction](fixed-endpoint.md#forcing-both-charged-prefixes). Otherwise two different slots must compare the actions with anchor or release instructions. A comparison Xⱼ = q in one of them, together with q = F[q], also gives Xⱼ = F[Xⱼ]. But using the comparison in both directions can double its cost. The two slots have separate bounds by the same initial budget, with no halving guaranteed.

One proposed repair charged once for each original contraction and its surviving copies. The following control concerns the **change of source** in such an argument. Make two raw back prints at different positive action levels in an expansion of p, by descending through first children and using terminals. The two inserted boxes persist separately. Normalize the numerals and take the first numeral step in each. Both slots now have a common left subspine

    W = I I … I       with r ≥ 1 operands,   r ≤ min(k₁+1,k₂+1).

Write the resulting closed term as T[W,W]. Then q = (λw.T[w,w]) W is genuinely fixed, since q = p. Advance W through its r contractions before substitution, or substitute first and project those contractions across it. There is one original chain on the q path. The latter projection performs **two** chains, one in each slot, with each pair of projected steps still sharing its original contraction. Starting at the displayed expansion T[W,W], they have separate sources. The duplication persists for the full common prefix. No assumption about equality of the marked positions was used.

Thus charging a shared step once on one proof and adding the charges at the separate occurrences after relabelling the endpoint can increase the charge. This is a test of that projection procedure. It does not exclude an inequality at an optimal endpoint specific to conflicting colours. Freeze the descent by simple addition of the sibling prices.

**Next question.** Can the finite fixedness proof on a *closed* unlisted two-cycle be used to extract a nonconstant open solution hitting that cycle, or another distinct periodic class? The variation of open inputs above gives a test for the marked positions. It does not provide the open preimages for an arbitrary proposed interpolation and does not exhaust the unlisted terms.
