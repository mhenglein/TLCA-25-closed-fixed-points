# Three divergent cycles with infinitely many fixed classes

19 December 2026 · [Issue](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/162) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/162#issuecomment-7866818236) · [First tests](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/162#issuecomment-7866839413) · [Stronger test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/162#issuecomment-7866866434) · [Kernel check](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/162#issuecomment-7866918848) · [Review and complete replay](../reviews/unreadable-cycles.md)

All three of the following operators have **countably infinitely many closed fixed classes** under pure β.

    λx y.y (x (λz.x) (λz.y)) y
    λx y.y (x (λz.x)) (λz.y y)
    λx y.y (y (λz u.y) (x x))

The [previous test](divergent-selfcalls.md#4-the-17-operators-left) had no permanent argument to read on the three cycles. We can instead make every open iterate return to exactly the same text after any finite reduction. Sections 1–2 give the proof checked by Lean, including the three original operators. Section 3 gives a stronger ordinary result. **One closed program for each operator injects the whole closed β-quotient into its fixed set**, with no normalization assumption on the labels. Section 4 reports the bounded search and controls. [The unrestricted count](../research/problem.md) is open.

## 1. The criterion

Write →* for reduction, = for β-conversion and T* for full development of the redexes already in T. Call a term recurrent if every reduct reduces back to it. Equivalently T* →* T. The forward implication is immediate. Conversely any positive parallel allowance from T to an endpoint can be decreased by one for a join with T. Continue the first round to the full development and then back to T, projecting the remaining rounds by the parallel diamond. Repeat. More generally a sequence in which each step continues a full development is cofinal among reducts of its first term.

Let T have at most one free variable a. Suppose

1. T uses a,
2. T starts with a variable or application,
3. T* →* T.

Then G = λa.T has infinitely many fixed classes. It suffices that its open body can reduce to such a T. The **full** development is relevant. Merely exhibiting some loop would not establish recurrence.

Write Tⁿ[u] for n nested substitutions, including T⁰[u]=u. If u is a variable or an application,

    (T[u])* = T*[u*].

Indeed substitution creates no initial redex at an operator occurrence of a. Every open Tⁿ[z] is therefore recurrent by induction. It contains z and cannot be convertible to a closed term. By confluence that would give a closed reduct, which could not return to Tⁿ[z].

### Infinitely many actual solutions

Here are the details corresponding to the [kernel check](../reviews/unreadable-cycles.md). Take the repository solutions Sᵢ = [sol G i](../formal/FrontierResearch/Probes.lean#L261), with e the compilation of G. Each has a single redex, a seed with two normal halves. Seeds at different indices differ. The seed at index i has more than i nodes. Its contraction, followed by [decoding](../formal/FrontierResearch/Generator.lean#L142), gives

    Sᵢ* →* G Sᵢ → T[Sᵢ].

Thus the Tⁿ[Sᵢ] are cofinal. Each step extends a full development since every substituted expression is still an application. This proof works for T=a too.

For i at least the size of T and j different from i, no Tⁿ[Sⱼ] contains the i seed. Initially there is only the j redex. At a new layer, any alleged new seed has two normal halves. Neither half can include a copy of the previous layer because each such copy still contains a redex. So the entire new seed would come from T alone, exceeding the size of T.

If Sᵢ = Sⱼ, take a join and advance it to one of these seed-free stages. By [exact transfer](../formal/FrontierResearch/Recurrence.lean#L258) on the i side and [the open power calculation](../formal/FrontierResearch/OpenProbe/Cut.lean#L40), some Gᵏ z equals the closed Sⱼ. In detail, mark the initial i seed and its recursive successors. At the endpoint all are gone. The resulting equality holds for every assignment respecting the finitely many unfolding steps in the proof, hence also for a finite unfolding ending at a free input. That contradicts open recurrence above. Taking all indices at least the size of T gives the desired sequence.

## 2. The three rotations

Use K(t)=λz.t ignoring the new z. In each row the original operator is λx.B[C[x]] and the rotated one is λa.C[B[a]]. Brackets mean literal capture-free substitution. On fixed classes C in one direction and B in the other are inverse because their composites are the two operators.

| Row | B[a] | C[x] |
| --- | --- | --- |
| 1 | λy.y (a K(y)) y | x K(x) |
| 2 | λy.y a K(y y) | x K(x) |
| 3 | λy.y (y K(K(y)) a) | x x |

In each row abbreviate B[a] by b. The target T is b K(b) in the first two rows and b b in the last. Both children of this application are normal, so its only initial redex is the root. It uses a.

* In row 1, T* is K(b) (a K(K(b))) K(b). One contraction gives T.
* In row 2 it is K(b) a K(K(b) K(b)). Develop the operator K(b) a to b and the application K(b) K(b) under the other binder to b. This gives T.
* In row 3 put L=K(K(b)). Then T* is b (b L a). Inside the argument take b L a → L (L K(K(L)) a) a → K(b) a → b. This gives T.

These are the reductions in the Lean proof. Row 3 illustrates why one can use selective contractions after the first development. Iterating full developments alone gives a cycle starting at the **next** term in the computational test.

## 3. A stronger injection and a directional consequence

We give a separate ordinary proof with divergent labels. It uses the [marked call](closed-replacements.md#5-changes-at-x) and the [cofinal iterate construction](one-power.md#1-what-every-late-iterate-at-a-zero-would-have-to-contain). Neither the recurrence hypothesis nor an upper bound on the count is needed in the general statement below.

Let G,H be closed. Assume every H(Gⁿ z) needs a free z, meaning that no reduct loses it, for all n ≥ 0. Choose any closed normal Q with Q I →* G where I = λx.x. For instance abstract j after recursively replacing applications M N in G by j M′ N′. Q can be made arbitrarily large by guarding further occurrences with j I. Use

    J = λl q a r s b.q I,        Pₜ = λx.x J Q t (x x),       Y(t) = Pₜ Pₜ.

The binder x is fresh for the label. A mixed call with possibly different labels has the step

    Pₗ Pᵣ → (Pᵣ J Q l) (Pᵣ Pᵣ),             Pᵣ J Q l →* Q I →* G.          (1)

So Y(t) is fixed, and Pₗ Pᵣ = Y(r). The calculation uses no property of either label.

**Test.** Suppose at arbitrarily large n the open term H(Gⁿ z) cofinally avoids mixed calls. That is, every reduct can be advanced to a term containing no literal Pₗ Pᵣ, even under binders and allowing free names in both labels. Then

    H(Y(s)) = H(Y(t))   implies   s = t

for all closed s,t. In particular this gives a closed injection into the fixed set by dropping H from the program. Choosing H=I proves the assertion of this note for every T of §1. In fact the recurrent Tⁿ[z] omit such calls for any Q larger than T. No closed Q can span an inserted occurrence as that would include free z. Transport the resulting family by B in §2.

Here is a more precise version. Given s,t, call a site of direction t to s a mixed call with labels l(z),r(z) having at most z free and satisfying

    l(Y(t)) = r(Y(t)) = s.

Call this direction forced at depth n if some reduct of H(Gⁿ z) has a site of this direction in **every** further reduct. A collision at inequivalent s,t forces one of the two directions at every sufficiently late depth, with the direction fixed throughout. Thus even cofinal avoidance of the two specified directions at separate unbounded sets of depths suffices for the pair.

### Proof of the directional statement

Follow a marked mixed call in any reduction, passing the mark to Pᵣ Pᵣ in (1). A reduction inside a half can only act in the label. External reductions copy or erase entire calls. For any m at least the greatest number of marked firings along a line of descent, replace each survivor of generation i by Gᵐ⁻ⁱ z, starting at generation zero. The endpoint then represents the same term as making the corresponding replacement at the start. This follows by (1) and substitution. When labels have free names keep them distinct from surrounding binders and from the new cut variable.

Suppose H(Y(s)) = H(Y(t)) and t to s is not eventually forced. Start from a join. On the right let E₀(z)=H z and

    Eₖ₊₁(z) = Eₖ*(G z),

where the parentheses on the right denote substitution for the input of Eₖ*. Thus Eₖ is a reduct of H(Gᵏ z). On filling it with Y(tₖ), where tₖ is the kth full development of t, these stages are cofinal from H(Y(t)). Indeed Y is syntactically an application and its full development gives the first step in (1) with developed labels. Finish the coefficient by reduction. This advances all copies one generation. The argument works at every later stage too.

Take k large enough to overtake the join with cofinal avoidance of direction t to s at k. Advance Eₖ(z) **openly** to such an avoiding E(z). Fill it with Y(tₖ) and take no further boundary steps. Now inspect the surviving left marks at this endpoint.

1. A mark coinciding with a whole right leaf Y(tₖ) would join the two labels.
2. A mark strictly inside such a leaf lies inside a label, since the rigid parts of the halves are normal.
3. Any other mark gives a mixed call already in E(z). Indeed each right leaf strictly included in the mark lies inside one of its labels, again by normality. Unfilling those leaves preserves the mixed call. Its labels have only z possibly free since the filled labels were closed and replacing the leaves cannot expose an enclosing binder name. Putting Y(t) back gives labels equal to s. This is the avoided direction.

For inequivalent s,t only case 2 remains. Make the cut at any sufficiently large m on the left. This gives H(Gᵐ z). On the right the resulting term is E with each input occurrence filled by a mixed call with possibly changed labels. Each label has only z possibly free. Setting z to Y(s) restores the old labels up to β because every left mark represented Y(s). Thus every one of these right calls is now a site of direction s to t.

Mark all these right calls. Every reduct still has such a survivor. The property of their labels is preserved by internal reductions and (1). If none survived, cut the right calls at a sufficiently large p with another fresh name w. This would equate E(Gᵖ w), hence H(Gᵏ⁺ᵖ w), to a term without w. This contradicts need by confluence. The argument also excludes absence of marked calls at the start. Now take a common reduct with H(Gᵐ z). This forces direction s to t there and proves the assertion for every sufficiently large m.

This result concerns particular collisions, even when the fixed set is infinite. Compare the [uniform multiplicity result assuming finite count](spare-argument.md#6-what-the-original-open-iterates-must-contain). Our direction may depend on the pair and does not provide that multiplicity.

### If all the Y values agree

For a nonconstant observation on fixed points, all directions are then forced between inequivalent labels. In fact let the common Y class be V, and suppose G X = X with H X ≠ H V. If t to s is not eventually forced, perform the first cut above. Set z to X. The left side gives H X. Every modified call on the right has closed labels, hence represents V, so the right side gives H(Gᵏ V) = H V, impossible. This works for arbitrary closed s,t with s ≠ t. The hypothesis of agreement holds at finite count by the [finite range argument](finite-index.md#3-what-a-reduction-must-avoid).

## 4. Bounded census check

Run [returns.py](../experiments/unreadable-cycles/returns.py) from the checkout.

```sh
python3.12 -B experiments/unreadable-cycles/returns.py
```

We test every closed β-normal operator through size 13 in the [census enumeration](small-census.md#2-method). Try literal factorizations with body B[C[x]], where the body begins with a binder and C is an application headed by x. Inspect subterms on the path to the first input occurrence, require independence of the surrounding binders and replace matching subterms by a new variable to form B. Check that B has no residual input and that substitution gives the original text. Try up to six full developments of C[B[a]], with a size cutoff of 160 nodes on states and results of individual contractions. Accept a repeated term that uses the input and does not start with a binder. A cycle can have a finite prefix since the operator with the repeated body agrees openly with the rotated operator. A miss is unknown.

All successes were replayed by named substitution with fresh binders, separately from the search using de Bruijn indices. We also reran each branch of the previous census capable of producing a ONE certificate on the hits. No hit received ONE. Both of the [erasing controls](census-13.md#2-cross-check) have an erasing second power and both fail this test.

| Size | Operators | Pass | Pass outside GUARD | First successful cycle has length > 1 |
| --- | ---: | ---: | ---: | ---: |
| 1–4 | 7 | 0 | 0 | 0 |
| 5 | 10 | 1 | 0 | 0 |
| 6 | 25 | 2 | 0 | 0 |
| 7 | 72 | 7 | 2 | 0 |
| 8 | 223 | 20 | 4 | 0 |
| 9 | 728 | 56 | 19 | 0 |
| 10 | 2,549 | 191 | 66 | 1 |
| 11 | 9,254 | 587 | 242 | 1 |
| 12 | 35,168 | 1,936 | 868 | 6 |
| 13 | 138,606 | 6,621 | 3,158 | 26 |
| Total | 186,642 | 9,421 | 4,359 | 34 |

Of the 126 [listed cases](../experiments/small-census/unsettled-13.txt) seven pass. Four also pass [the self-call test](divergent-selfcalls.md#result). The other three are exactly §2. After the two controls, the earlier 33 and these three, this leaves **88** size-13 cases without a certificate by this collection of tests. The figure is relative to that collection. The direct Lean proofs of §2 are independent of the census counts and of its proposed certificates.

**Next question.** Can the forced directions in §3 be made simultaneous with an input position that must stay outside all mixed calls? At finite count changing the input only inside their labels cannot change a closed result. The test leaves open the case where every sufficiently late iterate already contains all the required calls.
