# Review of periodic rates under projection

15 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7731962955) · [Proof](../notes/positive-rate.md) · base 8be26e0bbb039550b4630184aa70ddc38d212172

## Scope and falsification

The [first attempt](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7732178064) on delayed printed fixed points stalled. The [comparison with a listed term](../notes/inner-delay.md#2-the-open-argument) permits another occurrence of the very class under test. Returning to a chosen representative can lose the whole attempted saving. No finite-count implication is deduced. In the transfer problem an arbitrary commuting map cannot determine the rate of its target. Even a constant map between fixed classes commutes, and [different rates](../notes/binary-spellings.md#5-distinct-phases-and-labels) occur at one operator.

Independent readings and resulting revisions to the proof follow.

1. The [first projection summary](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7732247564) was too quick. An independent review flagged successive pair eliminations in the general open law. The [correction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7732410391) repeats the same block comparison in a rectangle and carries actual pair reducts. The final reading checked both the orientation and the stronger maximum in (2). A general pointwise law on closed pairs would leave a substitution gap.
2. A separate check of the budget descent identified the need to retain arbitrary open reducts of the phase, since the parameter Q need not be normal. At phase zero, Z creates a fresh Z only on the last of p compulsory rounds. Q and the tag can progress throughout. At a zero on the right, the required pair display lets one use exact factorization without paying a decoding cost. This uses the **position** statement with a payload having no abstraction reduct and the full open spine ending in the observation variable. We do not claim a predecessor comparison between identical phases with equivalent tags.
3. Expanding all blocks first and then comparing all first coordinates gives the sum of rates. Independent review flagged that gap in the proposed maximum. The proof now starts a coordinate's comparison just after exposure, while the next recursive call is still being expanded. A final independent check covered simultaneous substitution and p = 1. The finite test below compares with a literal endpoint built separately from the schedule.
4. In applying the calculation, [C010](../research/claims/C010.md) and the [contractive injection](../notes/complete-orbits.md#3-a-lift-that-admits-closed-predecessors) give uniqueness on the entire periodic part. [A116](../notes/period-amplification.md#2-the-one-block) only needs that uniqueness over fixed base classes. The nonfixed projection is essential to exclude the list ends in the new lower bound. Applying the same proof over a fixed class would contradict the explicit collapse there.

No previous theorem on fixed counts is changed. Status is ordinary proof for the rate statements. The question about all fixed rates being positive under finite count is open.

## Lean control

Does a fixed open block bound suffice even if there is no uniform cost to normalize all iterates? Below r counts rounds, u is unrestricted reduction, H and T are already **one block** each. The hypotheses state exactly the padding, chaining, preservation, diamond, context, simultaneous comparison and source advancement needed. In particular sub uses the same s at input and output. The induction gives both the new cost and the next tile. Run through stdin from formal/ with `lake env lean --stdin`, Lean v4.33.1, one thread. An initial script used an unavailable name for the repeat equation. The explicit recursion below passed and `#print axioms` reported no axioms. The instantiation in λβ, classifier, asymptotic limits and count are outside this Lean check.

```lean
import Std
namespace Projection
variable {α : Type} (r : Nat → α → α → Prop) (u : α → α → Prop)
def J (b : Nat) (x y : α) := ∃ z, r b x z ∧ u y z

def run (T : α → α) (P : α) : Nat → α
  | 0 => P
  | n+1 => T (run T P n)

theorem repeatBlock (P : α) (T H : α → α) (b s : Nat)
    (pair : α → Prop) (hP : pair P)
    (idle : ∀ n x, r n x x) (reflU : ∀ x, u x x)
    (chain : ∀ i j x y z, r i x y → r j y z → r (i+j) x z)
    (pairs : ∀ n x y, pair x → r n x y → pair y)
    (tile : ∀ n x y z, u x y → r n x z → J r u n y z)
    (mapH : ∀ x y, r b x y → r b (H x) (H y))
    (sub : ∀ x y, pair x → J r u s x y → J r u s (H x) (T y))
    (advance : ∀ x y z, u x y → J r u s x z → J r u s y z)
    (start : J r u b P (H P)) (n : Nat) :
    ∃ x, pair x ∧ r (n*b) P x ∧ J r u s x (run T P n) ∧ J r u b x (H x) := by
  induction n with
  | zero =>
    exact ⟨P, hP, idle _ _, ⟨P, idle _ _, reflU P⟩, start⟩
  | succ n ih =>
    obtain ⟨x, hx, path, cost, y, next, hy⟩ := ih
    rw [Nat.succ_mul, run]
    exact ⟨y, pairs b x y hx next, chain _ _ _ _ _ path next,
      advance _ _ _ hy (sub _ _ hx cost), tile _ _ _ _ hy (mapH x y next)⟩
#print axioms repeatBlock
end Projection
```

## Finite checks

Run `python3.12 -B experiments/positive-rate/trace.py` with Python 3.12.4. The SHA-256 values of [source](../experiments/positive-rate/trace.py) and [expected output](../results/positive-rate/trace.json) are

    2aeba2bb4874a5f82623c3cdd08046a9448942a488519881720e98bf087120b3
    c59f89fbe6d784359c8698510122cf9350b134171efc6f8b04591b5aac19c661

The deterministic 96 schedules cover m in {2,3}, p in {1,2,3,5}, k in {1,3}, field prices in {1,4} and labels I, Ω, Ω K. At each price b use a delayed self-application expanding to m F layers in b chosen steps, with F = λx.x I. A rigid Ω application stands in for the initial stage and K for the printed H. Neither is evaluated. The test concerns the syntax of the schedule only. It checks uniqueness of each first redex on Z, availability of every proposed simultaneous contraction in the **original** round, and agreement between de Bruijn and fresh-name substitution for every contraction. The final term must equal the literal target after k·max(b,p)+2 rounds including padding. No bound on minimal cost, exhaustion or full list-program behavior follows from these instances.
