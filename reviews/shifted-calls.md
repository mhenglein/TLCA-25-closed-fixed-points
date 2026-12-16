# Checks on the two substitutions and the growing rows

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7777516139) · [Note](../notes/shifted-calls.md) · Base 48bdc6f

## Adversarial review

* The order on an orbit must be P to Q in every block for translations to have slope one. The stack argument instead uses chronological order inside a single block. Independent review checked the two transports and extended the first lower pop argument to every smaller arity. Use the original walk of Inert coverage §3. The optional extra comparisons of §4 can introduce doubly retained singleton steps outside this description.
* The infinite chain depends on [the ordinal proof](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#39-a-single-infinite-chain-and-gaps-between-its-layers). The ordered histories require exact binder transport, not merely preservation of the last number. The claim concerns the binder, since an application word can change on duplication.
* The history decision procedure is a sufficient test. Every candidate pair of input parses in its finite graph has the same first image on returning to the empty state. Only completable states constrain the second output. The finite frontier can choose inclusion directions independently. Independent review checked the test, both Ω examples, the extraction of simple paths and the operator hypotheses. Only the occurrences selected from the recurring rows are certified to transmit indefinitely.
* A separate construction challenged the proposed obstruction that a recurring binder word cannot start indefinitely many independent chains. The scheduler in §5 defeats that obstruction. A further reviewer checked the distinction between arity four at the driver and arity three with two trailing arguments in the delayed list. The contradiction excludes this particular walk. It gives no bound on all walks of all terms.
* For the global application one needs a zero fixed point and an uncovered F x. A conditional infinitude criterion for that case leaves the root-active systems and general fixed count open. The counting step still relies on [the earlier family and range arguments](../notes/inert-coverage.md#5-applying-the-test-to-one-operator).

## Finite controls

Run with Python 3.12.4, no external packages or random choices.

```sh
python3.12 -B experiments/shifted-calls/trace.py | diff - results/shifted-calls/check.json
shasum -a 256 experiments/{fixed-descent/control,regular-separation/probe,labelled-cut/trace,shifted-calls/trace}.py results/shifted-calls/check.json
```

The [script](../experiments/shifted-calls/trace.py) and [expected output](../results/shifted-calls/check.json) cover the following.

* Compare all 1,296 ordered pairs of two-letter maps with images of lengths one and two against direct enumeration through input length five. Of these, 980 pass. Check two recodings of a three-letter example. This tests the parser on these maps. It supplies no general bound on ambiguity lengths.
* Compare the exact words at both copies for thirteen steps each and the same steps of the original Ω. Both deleted endpoints, 26 edges, peak depth 13, global failure and local success are checked. The passive extension is by the argument in §4.
* Generate strict blocks through length seven, arities one to three, with common arity on matches and no drop by more than one per step. Of 6,456 assignments, 4,097 violate survival of the first immediate lower pop. All 2,359 others meet the minimum test and all 532 required pop matches hold. These are abstract masks with chronological orientation fixed.
* Run passes zero through five of the closed scheduler. Compare selected words by age, all 160 pairs across adjacent passes, within-pass independence, and the chain of 36 maximal-arity driver calls. Insert distinct negative numbers in contracted words for the selected and driver events and filter these numbers for word comparison. This leaves dates unchanged. A fuel cutoff is an error.
* In the two λ controls the [ordered trace](../experiments/labelled-cut/trace.py) checks all 42 + 391 contractions against [de Bruijn](../experiments/regular-separation/probe.py) and [fresh-name](../experiments/fixed-descent/control.py) substitution on erasure. The two substitutions do not independently verify the histories.

```text
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  control.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  probe.py
f97970e1df65949da775ca1ba1a7a3f1b2446678761fa2c47acd88dce53fc765  labelled-cut/trace.py
678b2d71028a8671eb3340b1b812e34e1295b5194812cf38298cc17a5f4196c3  shifted-calls/trace.py
8c7dcc36fe6b9bbe5d4f90975b3f948ec06351dec04fb97a8b813e69cbb60b93  check.json
```

## Focused Lean stdin

From formal/ run `LEAN_NUM_THREADS=1 lake env lean --stdin` with Lean 4.33.1. Can one transmission force a whole translated row, and what numerical bound follows for a translated path? The first theorem assumes the two local shifts and a bound on the target index. The second assumes strict date growth and the terminal date bound after translating. The final report for both lists propext and Quot.sound. The walk construction, transmissions, histories, programs and count are ordinary arguments outside these checks.

```lean
import Std

namespace Shifted

variable {n m : Nat} {r : Nat → Nat → Prop}

theorem whole
    (back : ∀ i j, r i j → 0 < i → 0 < j ∧ r (i-1) (j-1))
    (adv : ∀ i j, r i j → i < n → j < m ∧ r (i+1) (j+1))
    {i j : Nat} (u : r i j) (hj : j ≤ m) :
    ∃ d, j = i+d ∧ n+d ≤ m ∧ ∀ k, k ≤ n → r k (k+d) := by
  have origin : ∀ a b, r a b → a ≤ b ∧ r 0 (b-a) := by
    intro a
    induction a with
    | zero => intro b v; exact ⟨by omega, v⟩
    | succ a ih =>
      intro b v
      obtain ⟨p,q⟩ := back _ _ v (by omega)
      obtain ⟨c,e⟩ := ih (b-1) q
      exact ⟨by omega, by rwa [show b-(a+1) = b-1-a by omega]⟩
  obtain ⟨le,h⟩ := origin i j u
  have all : ∀ k, k ≤ n → k+(j-i) ≤ m ∧ r k (k+(j-i)) := by
    intro k
    induction k with
    | zero => intro; simp only [Nat.zero_add]; exact ⟨by omega,h⟩
    | succ k ih =>
      intro ht
      obtain ⟨l,v⟩ := adv _ _ (ih (by omega)).2 ht
      exact ⟨by omega, by rwa [show k+1+(j-i) = k+(j-i)+1 by omega]⟩
  exact ⟨j-i, by omega, (all n (Nat.le_refl n)).1, fun k a => (all k a).2⟩

theorem stretch (x : Nat → Nat) (b : Nat)
    (growth : ∀ i, x i < x (i+1)) (k d : Nat)
    (upper : x k ≤ (d+1)*b) : x 0 + k ≤ (d+1)*b := by
  suffices h : ∀ i, x 0 + i ≤ x i from Nat.le_trans (h k) upper
  intro i
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => have := growth i; omega
#print axioms whole
#print axioms stretch
end Shifted
```
