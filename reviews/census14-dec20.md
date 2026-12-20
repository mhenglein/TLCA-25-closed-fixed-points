# Independent review of the size-14 draft

20 December 2026 · [#171](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/171) · frozen [draft](../notes/census14-dec19.md) at `3465b8f3682196b6e7b9d029f1dc70072b15882a`.

**Coverage and uniqueness pass.** All 2,624,545 closed terms of size 14 up to α occur exactly once. Independently replayed erasure and β-transfer support all 941,846 ONE verdicts. The remaining 1,682,699 INF entries match the proposed classifications. Their mathematical status depends on the infinitude proofs. This review does not certify the entire INF column or change the unconditional lower bound. No Lean or kernel replay was run here.

## Bounded computation

[The checker](../experiments/review14-dec20/audit.py) imports no census code. I used Python 3.12.5 on the original author's replay shards. Use the [draft's generation instructions](../notes/census14-dec19.md) for the large local tables. Set `d` to that table directory and `tmp` to a fresh scratch directory. From the repository root run

```sh
r=results/census14-dec19
python3.12 -B experiments/review14-dec20/audit.py "$d"
python3.12 -B experiments/review14-dec20/rounds.py
python3.12 -B experiments/census14-dec19/last14.py "$r" "$tmp/last.tsv"
cmp "$tmp/last.tsv" "$r/normal-last.tsv"
python3.12 -B experiments/census14-dec19/redex_rest14.py "$d" "$tmp/redex.tsv"
cmp "$tmp/redex.tsv" "$r/redex.tsv"
```

* All 38 source and 227 shard hashes matched. A reverse parser checks binding depth, length and distinctness. The grammar counts variables by depth, adds one binder or splits an application, and excludes an abstraction as operator when counting normal forms. The two counts agree with the raw and normal tables.
* A closure evaluator with fresh neutral levels reconstructed all 2,055,929 claimed normalizations. It compares the full output, independent of the producer's step counts. All target multiplicities agree. The 563,907 normal and 4,709 direct rows agree with the power tables after resolving the final 54 and 19 rows from the two reports. Both reports reproduced byte for byte with the author's scripts. Both combined row digests match [final.json](../results/census14-dec19/final.json).
* A separate substitution implementation checked all 154,017 distinct ONE sources or targets. Each loses a fresh marker after at most five iterations, using ordinary leftmost reduction or complete developments. Thus some power is constant under substitution. Every fixed point is fixed by that power and they all agree. Existence follows from the fixed point combinator. β-equivalent operators have the same fixed classes. The argument proves uniqueness without assuming any INF test is complete.
* Failure to erase within a bound has no negative force. I did not reprove every imported certificate, the flow test, or the earlier size bounds.

## Direct cases and dependencies

For the last 19 terms with redexes the three arguments hold under the cited separation lemmas. In the 14 prefix cycles the entire recurring prefix stays an application, including intermediate stages, since a leading λ would persist. Developing further arguments cannot change that fact. In the three wrapped cases the new application of a λ is contracted **after** the development. This extra step is allowed by cofinality. The two projections give normal forms with the free name still present. The finite comparisons alone would not give these conclusions.

For the normal remainder, the arrow tests use inert spines and substitution of arbitrary arguments from the required predicate. In particular an inert term satisfies J because it cannot consume an argument on the spine. In rows 19 and 20 the induction on the iterates uses the action on K X for each positive iterate. The direct binder alternative for rows 18, 24 and 42 avoids the additional separation lemmas. Its three binder conditions survive inner steps and capture-avoiding substitution. An abstraction reduct persists by confluence, absence of the bound name persists, and the bound head with at most one argument cannot gain an argument by substitution.

### Self-calls (§2)

The argument needs a grammar of independently chosen reducts, not a single h reused after a step. In rules 1 and 2 each head y survives while the arguments reduce. The root outputs keep either h₂ h₂, h₂ applied to a Q, or a Q extended by arguments. In rule 3, after applying h to K R, the prefix (K R) U′ is itself an R. The next argument has the form K R′, even in the second shape, since (K R) W′ is an R. For the special h h case the prefix h₂ (K h₂) is a Q, so h₂ applied to its extension is allowed. In rule 4, contracting the inner call of Jᵢ R with R = Jⱼ S gives Jᵢ₊ⱼ S. With R of the first shape it adds i to the existing binder count. In both cases freshness prevents capture of w. At an outer boundary the only possible Q abstraction is a vacuous binder around another Q. These cases also cover reduction beneath a binder.

For the induction base of row 21 the head w suffices even though the argument contains the original self-call. In row 26 the inertness check uses the head y at n ≥ 2 and w at n = 1. Thus the occurrence of D in that argument position cannot be discarded. In row 25 D is the function, so the stronger hypothesis P(D) really is needed.

### Nested calls (§3)

A separate reader found no counterexample in rows 52 and 54. I checked the following clarification of the induction. Write Kᵐ B for m vacuous binders around B. For j ≥ 1 and m ≥ 2 the displayed equations in the draft give

    Eⱼ (Kᵐ B) →* K² (Kᵐ B U)   →* Kᵐ⁺¹ B,
    Tⱼ (Kᵐ B) →* K² (Kᵐ B V W) →* Kᵐ B       (row 54).

The arguments U, V and W disappear in one or two head contractions. These identities hold for arbitrary B. Equivalently the original m = 2 statement can be reused with Kᵐ⁻² B in place of B. At the last step Aₙ X reduces to K (z (Eₙ₋₁ X)) on 52, or K (z (K z) (Tₙ₋₁ X)) on 54. This accounts for exactly one final binder. With n = 1 the base M₁ already has head w. From i = 2 onwards the invariant is a reduct K² B **with N(B)**. A single reduct merely containing w would not suffice. Confluence transports N back since a reduct losing w cannot recover it.

For row 42 the explicit D₁ reduct is normal. For n ≥ 1 use the m = 1 instance to normalize the argument Dₙ (L z) inside λz.z (Dₙ (L z)), a reduct of Dₙ₊₁. This gives the required normal form before applying Dₙ₊₁ to a neutral argument. The same reasoning includes the separate base D₀ = w w.

## A clarification to Lemma N and a check for the universal proof

[Lemma N](../notes/tag-need.md) says every redex of F (b b q) lies in F. Take F = I. The root itself is a redex. The required fact is that replacing a free variable by the normal non-abstraction b b q creates no redex. Each step therefore comes from the corresponding open term F w or its current reduct. Here is a separate proof avoiding the unit bookkeeping.

Write d for complete development, F closed, w fresh, and use capture-avoiding substitution throughout. Put

    D = λb q.F (b b q)            Aₙ = dⁿ(F w)
    Eₙ = dⁿ D                    Xₙ(p) = Eₙ Eₙ p
    U₀ = w                       Uₙ₊₁ = d(Uₙ)[w := Aₙ₊₁]
    Mₙ(p) = Uₙ[w := Xₙ(p)].

By induction Fⁿ w reduces to Uₙ. For a variable or application t, d(B[w := t]) equals d(B)[w := d(t)] by structural induction. Only a substituted abstraction could create a redex at a variable head in the initial term. Thus Eₙ = λb q.Aₙ[w := b b q]. For a variable p or a tag p = Ω (λz.e) with e closed normal, d(p) = p. Hence

    d(Xₙ(p)) = (λq.Aₙ₊₁[w := Eₙ₊₁ Eₙ₊₁ q]) p
             → Aₙ₊₁[w := Xₙ₊₁(p)].

Since Xₙ(p) is an application, developing Mₙ(p) and then taking this last step at each substituted copy gives Mₙ₊₁(p). These stages are cofinal. For a path of m parallel rounds with m positive, finish the first round to the complete development by the triangle property. Project the remaining m−1 rounds across that continuation and the extra steps by the parallel diamond. The next stage then needs at most m−1 rounds to join the endpoint. Induct on m.

If F has need (no reduct of any positive Fⁿ w loses w), all Uₙ retain w. With p a free name, all stages retain p, so no reduct of D D p loses p. Conversely, if a power erases, unfold D D p that many times and apply the erasure. This proves the equivalence. [Finite checks](../experiments/review14-dec20/rounds.py) covered both parameter shapes for two rounds on all 707 closed operators through size 8.

**Consequence under finite nontriviality.** Two different fixed classes imply need by the uniqueness argument. Finiteness and [Flexible.finite](../formal/FrontierResearch/Flexible.lean) imply that D D has a single value modulo β on closed inputs, since every value is fixed. Write Pₑ for the tag above. Choose e and f distinct up to α. Join D D Pₑ and D D P_f. Every reduct from the first side still contains Pₑ by Lemma N, since the tag has only a self-loop and cannot expose a λ. Every sufficiently late Mₙ(P_f) is a reduct of the join by cofinality, hence contains Pₑ.

The occurrence cannot straddle a substituted Xₙ(P_f), since it would contain the different tag P_f. Neither tag contains the other. Inside Xₙ(P_f) it cannot be the outer application or Eₙ Eₙ, whose left factor has two leading binders. Within Eₙ it cannot involve b b q, since the tag is closed and those names are free in the body. Thus it is already in Uₙ or in Aₙ. For n positive, d(Uₙ₋₁) retains w, so Aₙ occurs in Uₙ. Taking a maximum over finitely many thresholds, **the same canonical Uₙ eventually contains every prescribed finite list of tags**.

This is a check on a proof route, without a novelty claim. Compare [one-power §1](../notes/one-power.md) and [unreadable cycles](../notes/unreadable-cycles.md). Need and collapse alone are compatible with the injective singleton control C010. The next question for [#149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) is which constraint from a second actual fixed class excludes that behavior.
