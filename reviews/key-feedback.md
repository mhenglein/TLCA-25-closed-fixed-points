# Review of the two-list construction

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7778315763) · [Note](../notes/key-feedback.md) · Base b2979eb

## What was challenged

* The first attempt made the upper bound conditional on A ≠ B and considered a race of two searches. An independent check showed that the negative trials on fixed spellings other than P exist even under collapse. Never discard a valid negative merely because another search also succeeds. The special S trial ensures that S itself is fixed without assuming separation.
* Another check replaced a proposed symmetric delay estimate by the default-side cofinal forest. The step count in (2) is one-sided. It charges the wave of birth before charging any developments of the new print. It gives no estimate on the other arm.
* A visible key **before** decoding the payload is useful. The key is threaded as data in J, not computed anew from the index. This increases the stage and tail arities by one. All dormant key terms at the supplied split need bounds too. Pair cancellation alone, or a conversion to a B-row solution without a bound, does not prove (3).
* Independent checking of the gate verified the extra application of U₀ to D, the two missed sites, the bare e I e and the new repair stop. The first check focused on all of E rather than only the compiled subtrees. For the key reset the second child must still be R under the free head a when restricting the labelled comparison. Its first visible binder forces passage via P. Projection through an arbitrary β equality without the chosen route would lose this conclusion.
* Two further checks covered transport and the use of a minimum. Slot agreement is required through actual labelled completions and must persist under changing initial labels. The selected route on x need only return another route within the same price bound. Iteration forces equality of their finite observations. Minimize among displays with the required continuation. At an early child y, using the remaining y →* x before three returns suffices. Requiring a literal return on every intermediate y would change the claim.
* The unrestricted test does not impose a bound by a short comparison at every future stage. The direct-return proof cannot be applied to an arbitrary join of a fixed term with its unfolding. The two lists depend on the trial checks. A count of at most two and a count of at least two here apply to **different operators**.

The construction uses [A123](../notes/finite-without-return.md#2-normal-generators) and the proof of the upper bound needs only availability of finitely many successful splits and termination and soundness of positive root hits. Separation also uses [the forward cut](../notes/labelled-cut.md#2-direction-of-the-cut-comparison), [the interval lemma](../notes/gate-intervals.md#1-noncrossing-without-a-normal-form) and the earlier [§§92–94](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#92-one-history-for-all-later-choices-of-proof) on ordered histories, singleton descent and gate repair as modified in the note. These dependencies have not had a complete independent audit here. The argument does not assume the conclusion of the draft §96. None of the full list, route or counting results is claimed as a kernel-checked theorem.

## Finite controls

Use Python 3.12.4 with no third-party packages or random choices.

```sh
python3.12 -B experiments/key-feedback/trace.py | diff - results/key-feedback/check.json
shasum -a 256 experiments/{fixed-descent/control,regular-separation/probe,labelled-cut/trace,key-feedback/trace}.py results/key-feedback/check.json
```

The [script](../experiments/key-feedback/trace.py) checks the [recorded results](../results/key-feedback/check.json) using the following inputs.

* All 16 pairs of trees from K, S, S K, K (S K) as small programs. Each E is normal. The prescribed repair and both recursive arguments give the same next Q binder word. Exactly two sites are missed, with 1,352 sites read in total. Removing the p before r U₀ I still returns P with that change, but loses the original identity reading on each pair. Fuel exhaustion is an error.
* A literal constant-print forest with key I Ω, suppressing the index, hence five and three steps with the extra key. Front and tail give the exact same raw endpoint and different origins for the old wrapper. Check the copied key in the new slot and advance it once. Across the two controls, [ordered labels](../experiments/labelled-cut/trace.py) replayed 3,402 contractions with erasure checked by both [de Bruijn](../experiments/regular-separation/probe.py) and [fresh-name](../experiments/fixed-descent/control.py) substitution. The latter check erasure only.
* A separate count keeps the level and birth of every slot through nine simultaneous waves. Each old stage produces a child and each old terminal produces one as well. Check the inclusion of the trial index and post-birth developments in the budget on all 29,514 print instances across these forests.

These do not execute the recursion theorem construction, a proof of nonconvertibility or a search over solutions.

```text
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  control.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  probe.py
f97970e1df65949da775ca1ba1a7a3f1b2446678761fa2c47acd88dce53fc765  labelled-cut/trace.py
04abf7307ce75a89efcd747d41bfd30113755db5b72d503d79903855ce9d1e24  key-feedback/trace.py
b12d6db3d95e5831be6441c65f90bd8b6e9ed0024d2b5a2a44257be352f4338e  check.json
```

## Focused Lean stdin

From formal/ run `LEAN_NUM_THREADS=1 lake env lean --stdin` with Lean 4.33.1. The cached [Budget](../formal/FrontierResearch/Directed/Budget.lean) import, WeakHead and FrontierResearch had matching source files at the base and newer compiled modules. This was not a full rebuild.

Can the price pass in the required direction through a pair, with exactly L on its first component? The fields theorem checks this on actual syntax with arbitrary terms under the binder and has no axiom dependencies. The conflict theorem assumes the key bound on all row reducts of R, with prices under the binder. The extracted theorem assumes a slot with the given origin and birth wave. Both report only propext and Quot.sound. The early probe of declaration names used the wrong namespace for Par. The final input is below.

```lean
import FrontierResearch.Directed.Budget
namespace FrontierResearch.KeyTest
open T Directed.Budget
variable {U : Type} {L C c k h : Nat}
def row (a t : T (Option U)) : T U :=
  lam (app (app (var none) a) t)

theorem fields {a t : T (Option U)} {z : T U}
    (r : Rounds L (row a t) z) :
    ∃ b u, z = row b u ∧ Rounds L a b := by
  generalize e : row a t = y at r
  induction r generalizing a t with
  | done => exact ⟨_,_,e.symm,.done⟩
  | more p _ ih =>
    subst_vars
    unfold row at p
    cases p with
    | lam q =>
      cases q with
      | app s _ =>
        cases s with
        | app v w =>
          cases v
          obtain ⟨b,u,d,f⟩ := ih rfl
          exact ⟨b,u,d,.more w f⟩

theorem conflict {B A b t : T (Option U)} {R y : T U}
    (least : ∀ j, Compare j B A → h ≤ j)
    (key : ∀ r s, Red R (row r s) → Compare c r A)
    (aux : Red y (row b t)) (cost : Compare C B b)
    (slack : L + k + 1 ≤ h) (trial : C + c ≤ k) :
    ¬ Compare L y R := by
  intro hit
  obtain ⟨z,d,p⟩ := hit.left aux
  obtain ⟨r,s,e,g⟩ := fields d
  subst z
  have v := least _ ((cost.right (show Compare L b r from
    ⟨r,g,.refl⟩)).right (key r s p))
  omega

theorem extracted {a x e t : T U} {r : Nat}
    (slot : Rounds (h-r) e t) (origin : Red a t)
    (decode : Red e x) (wave : k < r) (endAt : r ≤ h) :
    ∃ n, Compare n x a ∧ n+k+1 ≤ h := by
  exact ⟨h-r, (show Compare (h-r) e a from ⟨t,slot,origin⟩).left decode,
    by omega⟩
#print axioms fields
#print axioms conflict
#print axioms extracted
end FrontierResearch.KeyTest
```
