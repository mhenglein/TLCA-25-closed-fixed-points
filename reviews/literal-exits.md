# Checks for literal exits

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7789733122) · [Argument](../notes/literal-exits.md) · Base 67dbe1d77ffff3a10f553de2f1abc209e7e3a928 on codex/tlca-25-20261214.

## Proof review and attempted failures

* The literal tree in [Inert extensions §5](../notes/inert-extensions.md#5-the-smaller-tree-for-actual-fixedness-proofs) allows arbitrary proofs after prior choices and cancellation. The new rules construct a whole enumerable theory before making choices on that tree. No completeness of the initial proof system is assumed.
* A head walk need not expose the actual letters. The two-step stutter of §2 persists forever on head steps. An independent check of the lexical argument emphasized using the **inlined operator at empty stack**, even in the final segment, and retaining the lookup before stopping. Testing a syntactic variable for an abstraction reduct without its environment would fail. The proof follows [Exit diamond](../notes/exit-diamond.md) and uses [retention of permanent saves](../notes/long-arguments.md#1-a-configuration-preserved-by-conversion).
* A second independent argument restored annotations on the two arms separately. Adding all copied lengths could exceed the number of contractions. Only one annotation contributes at the terminal. The two bounds in §3 and equality in (2) were checked on the written proof. No backward step is used for noncrossing. Conversions are joined in the final theory.
* An initial wording in §1 would have preserved a finite exit at index zero separately. A reviewer pointed out the counterexample b₀ versus Θ h. The replacement proof now preserves positive exits by index, finite depth exactly and the combined low colour. The length estimate applies only at positive indices. Soundness of the least rules needs only low as a whole, and settlement uses the actual β displays of a periodic input. The two types of low behaviour can merge.
* An independent check of cancellation required an explicit rule for passing from an approved h x to x or a separate proof. The rule in §4 is sound by reflection of the low colour. Forward closure suffices for overlaps inside a closed default. At no stage is an unverified approval allowed to certify its own period.
* In §5 [C013](../research/claims/C013.md) is applied **before** [list cancellation](../notes/local-erasure.md#cancelling-a-list). The latter requires the specified generators and uses the tagged diamond for the proposed H, with the periodic classes on its right. Independent review checked this restriction and supplied the two-link test of a proposed extension. Merely composing an injective map with a list does not preserve the argument. The test there deals with two fixed inputs. It makes no assertion that unique fixedness excludes other periods.

## Direct experiments

Run `python3.12 experiments/literal-exits/trace.py | diff - results/literal-exits/check.json` from the root. [Source](../experiments/literal-exits/trace.py) · [Output](../results/literal-exits/check.json) · Python 3.12.4, deterministic.

* For 1 ≤ d ≤ 5, 0 ≤ r ≤ 9 and 0 ≤ a ≤ 3 check the two paths in the sharp examples, their raw join, right depth and exit length. For 1 ≤ d ≤ 4 and 1 ≤ a ≤ 3 the copying examples use the step λx.hᵈ (K x x), K = λx y.x, and collapse at different times. This gives 200 sharp joins and 12 joins with two copies at the endpoint.
* Use literal h = Ω I and b = Ω K. Check assembly from a shared parameter, both Ω and the head stutter, duplication of an emitter and an erasing argument. In 24 graphs take up to three arbitrary nonidentity β-steps and test the resulting vertices. Independently reach the designated literal exit by full developments, skipping the identity redex Ω. The closure machine tests a permanent application only by positive reductions of its inlined operator to h or Ω, or a binder in the transient case. On failure of fuel the test would abort. Across all graphs there were 2,689 vertices counted with repetitions between graphs, of which 2,268 reached their terminal at a syntax site different from literal b. All 108 within-graph pairs of distinct intervals were noncrossing.
* The script checked 99,587 contractions against both de Bruijn and fresh-name substitution at shared positions and took 1,278 positive steps. Counts include the auxiliary operator and exit calculations. No negative result from bounded search is used. The script does not construct all approved defaults, decide arbitrary head divergence, or check the infinite proof tree.

SHA-256 of the source, imports and result

```text
b8330a20e49face0ef300a1d80dbf8316e7bb2ebadab50702421cf46380ec647  experiments/literal-exits/trace.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  experiments/regular-separation/probe.py
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  experiments/fixed-descent/control.py
3da948d96534a82d848806382ad000cf7bfd065384428ec0bab0eec3cc2a8c93  results/literal-exits/check.json
```

## Focused Lean check

Can a finite sequence of link and contextual periodic changes escape the block of §5? Pipe this block to `lake env lean --stdin` in `formal/`. Lean 4.33.1, one thread. The result passed with the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The path allows either orientation of a periodic change by choosing the two arguments in that order. E can include both directions of each link. The proof uses [Tail.periodicObservation](../formal/FrontierResearch/Tail.lean#L230). This checks the block argument given the tests. The diamond, list cancellation, interval proof and new theory are used as ordinary mathematics. No full formal build.

```lean
import FrontierResearch.Tail
namespace FrontierResearch.Tail
open T Factor BohmView BohmSeed Bohm Recurrence Generator AllPoints
open Injective (Periodic)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
inductive Mix (F : Closed) (E : Closed → Closed → Prop) (x : Closed) :
    Closed → Prop where
  | start : Mix F E x x
  | link {u v} : Mix F E x u → E u v → Mix F E x v
  | change {u C p q} : Mix F E x u → Beta u (C ·ₗ p) →
      Periodic F p → Periodic F q → Mix F E x (C ·ₗ q)

theorem noEscape {F x y : Closed} {E : Closed → Closed → Prop}
    {D : Closed → Prop} (fin : ¬ Infinite F)
    (init : D x) (stay : ∀ u v, D u → E u v → D v)
    (beta : ∀ u v, D u → Beta u v → D v)
    (test : ∀ u, D u → ∃ w, Beta u w ∧ (Recurrent w ∨ ¬ Universal w))
    (path : Mix F E x y) : D y := by
  induction path with
  | start => exact init
  | link _ h ih => exact stay _ _ ih h
  | change _ h p q ih =>
    obtain ⟨w,b,a⟩ := test _ ih
    rcases periodicObservation p (h.symm.trans b) a with s | inf
    · exact beta _ _ ih (b.trans (observeDeep s (once (periodDeep q))).symm)
    · exact (fin inf).elim
#print axioms noEscape
end FrontierResearch.Tail
```
