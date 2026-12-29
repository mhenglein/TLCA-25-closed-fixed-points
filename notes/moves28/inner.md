# A recursive printer can merge all its outputs and miss infinitely many solutions

28 December 2026 · [Plan](inner-plan.md) · [Lean fragment](Glove8.md) · [Controls](inner-limits.md) · [Review](../../reviews/moves28/inner.md) · [Replay](inner-replay.md)

## Result

There are closed terms F, A, B, V and U with these properties in pure λβ.

1. F is injective on the β-classes of all closed terms. A and B are distinct fixed points of F.
2. V t is fixed for **every** closed t. A list inside F enumerates instances of V with this very list in their bodies. All V t equal B.
3. U t is fixed for every closed t, never equals A or B, and U t = U u iff t = u. In particular F has exactly ℵ₀ fixed classes.

The important point in 2 is the self-reference. The written links give the equalities. Only afterwards can we conclude that the entries on both sides of each link were equal as terms in the installed system. Part 1 is compatible with part 2 because the argument t of V is not the argument of F.

## 1. Two actual lists

Use [the fresh link](fresh.md). Write L(z,a,x) for the literal C021 row with fields (I,I,λ_.z,a) and seed x. Put W(z,x) = λa.Ω a L(z,a,x). Every assignment of z has the closed kernel

    W(z,x) = W(z,y)   iff   x = y.

Also L(z,a,a) = L(z,a,z) under the binder. For the second list take closed step, start and read so that read(stepᵏ start) ranges over every closed β-class. The [data codes](../../formal/FrontierResearch/EnumData.lean) cover every data tree by decoding a word. The [interpreter](../../formal/FrontierResearch/Interpret.lean) covers every closed term up to β. Compose the decoder with the interpreter and iterate the word successor from the empty word. This is `hasCodes`. There is no assumption of a quotation procedure on arbitrary λ-terms.

For a proposed printer e let Jₑ x be the literal row with fields (e,step,λ_.start,start) and seed x. The following are finite expressions in e. Angle brackets denote the Church pair. Here first(t) = t (λu v.u).

    Sₑ = λs a.Ω a L(Jₑ(λb.s s b),a,a)
    Aₑ = λa.Sₑ Sₑ a
    zₑ = Jₑ Aₑ
    Fₑ = λx.W(zₑ,Jₑ x)

    Rₑ = λr a t.Ω a L(zₑ,a,Jₑ(λb.r r b t))
    Vₑ(t) = λa.Rₑ Rₑ a t

    Dₑ = λr a t.Ω (first(t) a) L(zₑ,a,Jₑ(λb.r r b t))
    Hₑ(t) = λa.Dₑ Dₑ a t
    Uₑ(t) = Hₑ(⟨I,t⟩).

The second supplier differs precisely in the displayed first argument of Ω before the last substitution. Two head steps inside the binder of Aₑ expose Ω a L(zₑ,a,a). The fresh link proves fixedness. Three steps in Vₑ(t) expose Ω a L(zₑ,a,Jₑ(Vₑ(t))). In Uₑ(t) the projection of the supplied pair returns I, giving the same fixedness equation with U in place of V. These claims are for **any** e. The λ in each recursive child is written explicitly. None is added by η.

## 2. Install e and prove collapse

Form E = λp n.V_{p p}(read n) and take e = E E. Use the actual expression for V with p p in every printer slot. We henceforth suppress e. The two head steps on e n lead to the literal V(read n). No arithmetic or decoding step is required on n for this fact.

The k-th inner link gives

    J(V(read(stepᵏ start))) = J(V(read start)).

Write B = V(read start). The decoder and congruence give J(V(t)) = J(B) at every closed t. Fixedness gives V(t) = B. Now every literal inner endpoint equals B. A common reduct of J x and J y puts x at y or a literal endpoint. Reverse the comparison. If the two old payloads did not meet, both equal B. Thus J is injective on closed classes. Apply the kernel of W to prove F injective.

This argument used the completed program only. It never replaced e by a constant inside the recursion. There is no implication from external equality on closed arguments to equality with a constant at a fresh name.

## 3. Pending arguments

For separation we use reductions to the exact common endpoint. Count applications. Opening its first λ at I leaves this number unchanged. After the opening, every reduct of A, V(t) or H(t) is either exposed with head Ω and two arguments or pending with the shape h v. In the latter case v is a reduct of the last argument and h Ω is β-equal to Ω m applied to a λ, as follows.

| Source | Last argument | m |
| --- | --- | --- |
| A | I | Ω |
| V(t) | t | I |
| H(t) | t | Ω (λu v.u) I |

Use weak-head factorization up to the final substitution for each of the displayed sources. If it has not fired, the remaining operator is still convertible to the corresponding partial application. Apply it to Ω in place of its last argument. The table follows before any reduction of a supplied t can matter. The three values of m are pairwise inequivalent by rigidity of Ω and the persistence of λ. A pending h cannot be literally Ω b because h Ω would then have final argument Ω instead of a λ. Thus two pending sources must be of the same kind and their last arguments must agree. A pending and exposed source cannot meet.

## 4. Two separate descents

At a common exposed endpoint compare the **outer** lists. A recursive seed J x is a λ whose body always retains an application. It cannot equal I. By the [single-link calculation](fresh.md), there is a strictly smaller common reduct of J x with the opposite seed or with J A. The latter comes from the literal I ((λ_.J A) j). When its target is a λ the head steps are forced, giving J A at the source of the very same comparison.

At the **inner** list, keep a literal λ on the left. A print on the right has the form e j. If its endpoint is a λ, weak-head factorization forces the two steps from §2. Hence we have a still smaller comparison against an actual V(read j). This works also when j is a partner expression and before it reduces. At no point do we replace a term by a β-equal one and assume a bound on the new common reduct.

* **Anchor.** Suppose some V(t) or H(t) meets A. Section 3 leaves only exposed endpoints. On the outer list keep the recursive term on the left. The other seed I is impossible. The smaller comparison is against J A. Reverse this comparison and keep **A** on the left inside J. Either A meets the old recursive term or A meets some V(s), on fewer applications. This proves `apartBase` by descent over both kinds and all arguments. It also rules out a meeting of J A with either kind of recursive label.
* **Delayed supplier.** Compare H(t) with H(u) or V(u). In the pending case the opponent must be H and t = u. Otherwise the J A outcome is excluded by the first descent. Keep **H(t)** on the left inside J. Either it meets the old opponent on fewer applications or it meets V(s) on fewer applications. Induction excludes the latter and gives the pending conclusion in the former. This proves `escape`. The argument does not require the projection condition on H(t). That condition is used for fixedness only.

Projecting the second components of the pairs in U proves injectivity. Applying U to the pairwise distinct `witness i` gives the explicit infinite sequence. The closed wrappers `normalProgram` and `altProgram` and the existential theorem `realised` verify the entire conjunction, including existence of the enumeration. Countability follows from finite syntax. The special program is settled, and [the general problem](../../research/questions/Q001.md) remains open.
