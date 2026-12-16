# Review of the return price

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7779142045) · [Argument](../notes/stored-keys.md) · Base 5b62bb3

## Dependencies and challenges

* The countdown is in G. Both lists use Scott indices. Independent checking found that normalizing the old Church successor can introduce a paid step. Scott successor on a numeral or a variable here is already normal. At a free wave mark the eligible old redexes in the whole source and perform precisely the selected development before the administrative steps. The argument concerns cofinal extension at the scheduled cost on the **given path**. There is no requirement that the entire cofinal completion have that cost.
* Another check covered the projected squares, the three opening argument and the use of a common U for the interval comparison. Each suffix in a projected display pulls back along the actual δ path. Syntactic equality of endpoints alone would miss the different possible wrapper origins. The fallback test at arbitrary comparisons in [Key feedback](../notes/key-feedback.md#6-the-negative-trials-and-the-two-conclusions) has been replaced here. Its general upper bound needs only the existence of the new certificates and the soundness of a positive hit.
* The earlier [review](key-feedback.md) lists the other gate, ordered history, interval and forward cut dependencies. This work reuses their ordinary proofs. There has been no full audit or kernel check of those proofs, of the two enumerators or of the counting claims. The claim that no universal step can be avoided in §§5–6 is independent of those dependencies.
* Independent scrutiny of the register checked the shifted arguments through substitution. The infinite deterministic head path under the two binders matters in excluding the last operand E. A mere infinite sequence of arbitrary reductions would not suffice.
* Independent construction and review checked the closed universal turn. Inline e(c) in R so that R really is normal. A first proof tracked the data turn by a grammar and commutations of controller steps, then minimized the offset over all spellings reachable from a given source. The cofinal completion by prescribed old sets in §5 bypasses that grammar and yields the distance bound directly. The descent below tests the original idea without assuming existence of a minimum.
* A challenge to charging arbitrary open instances led to the actual-substitution example. The consumer trick was also tested independently with a stream of numerals. Further review checked confluence on a free input to the stream, quantifiers in the residual condition and the possibility of simultaneous witnesses. It suffices that the chosen copies survive **some** finite observation for each request. The example makes no assertion about which redexes must survive into a matched print in a B key.

One restriction on negative trials gives separation, another program gives coverage. Neither combining their bounds nor treating the example for another operator as a source of extra solutions for F would be valid.

## Finite replays

Use Python 3.12.4, no randomness or third-party packages. Run at repository root.

```sh
python3.12 -B experiments/stored-keys/trace.py | diff - results/stored-keys/check.json
shasum -a 256 experiments/{fixed-descent/control,regular-separation/probe,labelled-cut/trace,stored-keys/trace}.py results/stored-keys/check.json
```

The [script](../experiments/stored-keys/trace.py) checks [the recorded output](../results/stored-keys/check.json) using the [labelled step](../experiments/labelled-cut/trace.py), with ordinary erasure cross-checked by [de Bruijn](../experiments/regular-separation/probe.py) and [fresh names](../experiments/fixed-descent/control.py). The two substitutions validate erasure only.

* Use the literal code returning its index and check all stops through release at indices 0 through 16 inclusive. This gives 153 required I I steps. A first replay incorrectly expected C t K immediately after the last I I. The remaining I C application is now included. Check both front and tail generators for normality, six successive front advances, old Ω labels, and the competing push applications. Use this same open print program in both halves.
* Check the six-step turn, all 16 ordered pairs from I, K, the second projection and S combinator, and the four simultaneous stream requests (I,K), (second projection,I), (K,I), (I,I) at data depths 0 through 3. Each stream uses a finite closed prefix with a final identity. Verify the old application label inside every requested occurrence and the literal result of the two component specializations. These are finite controls for the consumer, with no simulation of universal enumeration.
* In the §5 example enumerate individual contractions breadth first to depth seven from X, deduplicating exact (term, started turns) pairs. Complete each by reducing everything except O and the start of a turn, using a fuel limit of 64. Check the resulting canonical pair count and data depth against the number of starts. A missing canonical lookup or exhausted fuel is an error. There are 238 completions and 546 inspected edges. The combined controls replay 4,374 contractions. They do not check all possible paths, parallel projections or inequivalence.

```text
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  control.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  probe.py
f97970e1df65949da775ca1ba1a7a3f1b2446678761fa2c47acd88dce53fc765  labelled-cut/trace.py
a4b17adbdfff775fb977a0f46e7c6fc112e33337a3bbd0e8bc6a248f20de9d04  stored-keys/trace.py
ce957e20b7605bee61fdc23e0e8cea20301c4505bafefb16ff1b759c108e6518  check.json
```

## Lean stdin

Can the offset descent exclude arbitrary spellings without presuming the offset bounded below? From formal/ with cached [Budget](../formal/FrontierResearch/Directed/Budget.lean) use Lean 4.33.1 and `LEAN_NUM_THREADS=1 lake env lean --stdin`. Output for noFree lists propext and Quot.sound only.

The variable can specifies the canonical endpoints and w their offset (arbitrary on other inputs). The result assumes monotonicity, completion with offset increase bounded by the number of ordinary parallel rounds, pairing decreasing offset by one, compatibility of pairing with reduction, and the free projection consequence. That consequence follows informally by projecting the free path from v to u across any canonical completion of v and applying the zero-price completion argument. Initial canonical access follows from confluence against X and ordinary waves. These are hypotheses in this check. Lean uses the actual syntax rectangle to bound descent from one fixed canonical path, without assuming a minimum exists.

```lean
import FrontierResearch.Directed.Budget
namespace FrontierResearch.Stored
open T Directed.Budget
variable {A : Type}

theorem noFree {v u : T A} (row : T A → T A) (can : T A → Prop)
    (w : T A → Int)
    (mono : ∀ {s t}, can s → can t → Red s t → w s ≤ w t)
    (finish : ∀ {s z l}, can s → Rounds l s z →
      ∃ t, can t ∧ Red z t ∧ w t ≤ w s + l)
    (lower : ∀ {s}, can s → can (row s) ∧ w (row s) = w s - 1)
    (act : ∀ {x y}, Red x y → Red (row x) (row y))
    (free : ∀ {s}, can s → Red v s → ∃ t, can t ∧ Red u t ∧ w t ≤ w s)
    (a : Red v (row u)) (init : ∃ s, can s ∧ Red v s) : False := by
  obtain ⟨s, cs, vs⟩ := init
  obtain ⟨l, p⟩ := count vs
  have down : ∀ n : Nat, ∃ t, can t ∧ Red v t ∧ w t + n ≤ w s := by
    intro n
    induction n with
    | zero => exact ⟨s, cs, vs, by omega⟩
    | succ n ih =>
      obtain ⟨t, ct, vt, ht⟩ := ih
      obtain ⟨z, cz, uz, hz⟩ := free ct vt
      obtain ⟨c, e⟩ := lower cz
      exact ⟨row z, c, a.trans (act uz), by omega⟩
  obtain ⟨t, ct, vt, ht⟩ := down (l+1)
  obtain ⟨z, tz, sz⟩ := rectangle p vt
  obtain ⟨d, cd, zd, hd⟩ := finish ct tz
  have h := mono cs cd (sz.trans zd)
  omega
#print axioms noFree
end FrontierResearch.Stored
```
