# Review of the history cycles

16 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7774750918) · [Argument](../notes/history-cycles.md) · Base b91bb6b

## Checks and changes of approach

* A first control shared P across an explicit long sequence of fronts. Its active histories could already repeat. Compressing the starting spelling while retaining the long sequence on the returning comparison leaves the right-depth test untouched. The register of §2 instead shifts the index read by an unchanged reader. Compare the use of [changing registers in §50](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#50-selector-success-gives-no-bound-on-the-cost-even-after-changing-spelling).
* An independent attempt to retain copying information suggested broadcasting a prefix to all descendants, retaining only first occurrences of letters. Such a prefix also changes a copied binder's reading. One cannot apply the old residual equality of binder words to this new rule. The control concerns the actual root prefixes of (219).
* Independent checks of the reader covered the projections, the discarded stream and the last argument before the sentinel. After changing to normal generators the stage and tail require six and four head steps. Guards on the normal halves matter for the assertion about a single root redex.
* An independent review of the injection required including **all** opposite front reads, including those with a shifted register. Counting the binders alone does not separate b(v) from D. Their head arities do. The proof descends at the old continuation even if its facing slot is a new print.
* The machine test was checked separately. The comparison never evaluates its numeral. Totality on all furnished fixedness examples is essential. If the promise includes proofs of the end equalities, the nonhalting examples are missing and the bounded simulation argument cannot be used. Other proofs passed to the printer can be much larger than the local return.

These are ordinary arguments. The results concern the one-field example alone. They do not refute an alignment result using the other hypotheses of the coupled construction.

## Literal controls

Run `python3.12 -B experiments/history-cycles/trace.py` and compare with [the recorded output](../results/history-cycles/check.json). Python 3.12.4, no packages or random inputs. Each row lists u, k, the two right depths at p and U, contractions on both sides of the one-level join in total, and the costs for j = 0 through k+1. The two u = 2 examples have depths 20 and 21 and 35 contractions. The u = 3 example has 21 and 24 and 55 contractions.

The [trace](../experiments/history-cycles/trace.py) uses [de Bruijn substitution](../experiments/regular-separation/probe.py) and a separate [fresh-name substitution](../experiments/fixed-descent/control.py) at each of 1,804 contractions. It uses Ω as tag input. It checks the normal gates, both print operations, fixedness and the readings on two initial registers. For 98 of the steps the script carries sparse ordered histories with numbers on the original gate. It compares 3,237 interior words in the direct opening and the left and right register paths. This checks the register part of §4. It does not compute all projections through a full display. The 27 reader runs test prescribed head traces. They do not establish minimality over other reductions. No machine or universal printer is simulated.

SHA-256 for trace, probe, named check and result respectively

    3cc72e88dfae28b8bb726440aa2520020ddf90c380d0c9e15776489420ee9edf
    d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b
    1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f
    fec66ac3d07803cbe5479410431d99dfdfb0f2b548dfed591e6c437db4f5209b

## Can reductions of a short left spine defeat the bound?

Lean 4.33.1 checked the following through `lake env lean --stdin` in `formal/`. It uses the [repository syntax and substitution](../formal/FrontierResearch.lean). One counts individual contractions in all contexts. The first statement of One accidentally retained an extra type parameter. Binding A in each constructor gives the checked version. The report for path is `propext`, `Quot.sound`. This test proves the right-depth growth estimate, leaving its application to the constructed terms informal.

```lean
import FrontierResearch
namespace FrontierResearch.TransferDepth
open T
variable {A B : Type}
def r {A : Type} : T A → Nat
  | var _ => 0
  | app m n => max (r m) (r n + 1)
  | lam m => r m
theorem rename (m : T A) (s : A → B) :
    r (ren s m) = r m := by
  induction m generalizing B with
  | var => rfl
  | app _ _ ih jh => simp only [ren, r, ih, jh]
  | lam _ ih => simp only [ren, r, ih]
theorem subst (m : T A) (s : A → T B) (d : Nat) (h : ∀ x, r (s x) ≤ d) :
    r (sub s m) ≤ r m + d := by
  induction m generalizing B with
  | var x => simpa [sub, r] using h x
  | app _ _ ih jh =>
    have a := ih s h
    have b := jh s h
    simp only [sub, r]
    omega
  | lam _ ih =>
    apply ih (up s)
    intro x
    cases x with
    | none => exact Nat.zero_le _
    | some x => simpa only [up, rename] using h x

inductive One : {A : Type} → T A → T A → Prop where
  | root {A : Type} (m : T (Option A)) (n : T A) :
    One (app (lam m) n) (sub (plug n) m)
  | left {A : Type} {m n : T A} (p : T A) : One m n → One (app m p) (app n p)
  | right {A : Type} {m n : T A} (p : T A) : One m n → One (app p m) (app p n)
  | under {A : Type} {m n : T (Option A)} : One m n → One (lam m) (lam n)
theorem step {m n : T A} (s : One m n) : r n ≤ 2 * r m := by
  induction s with
  | root a b =>
    have h := subst a (plug b) (r b) (by
      intro x
      cases x <;> simp [plug, r])
    simp only [r]
    omega
  | left | right => simp only [r]; omega
  | under _ ih => exact ih

inductive Path : Nat → T A → T A → Prop where
  | nil (m) : Path 0 m m
  | more {i m n p} : Path i m n → One n p → Path (i+1) m p
theorem path {m n : T A} {L} (s : Path L m n) :
    r n ≤ 2^L * r m := by
  induction s with
  | nil => simp
  | more _ t ih =>
    rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
    exact Nat.le_trans (step t) (Nat.mul_le_mul_left 2 ih)
#print axioms path
end FrontierResearch.TransferDepth
```
