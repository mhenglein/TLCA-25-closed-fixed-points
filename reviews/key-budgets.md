# Checks for comparing both paths

16 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7788159864) · [Argument](../notes/key-budgets.md) · Base 4ed00ea64bc8b14888fa0b5df4318151eb52247c on codex/tlca-25-20261214.

## Attempts to break the proof

* Two independent readbacks checked the descent in §2, its use in §3, the sign of the price in (5) and the control. Restrict to the old copy in the common term **before** moving to cofinal waves. Agreement after the same continuation permits this restriction. Counting exterior completions again would lose the saving. At a pending application use a fresh operand only after identifying the stop by weak head factorization. The proof needs identical operands at that stop.
* For (3) an arbitrary confluence square may change the transported selection. The two developments of U must be the same specified path with corresponding labelled triangles, even with different inherited weights. This uses the resetting argument of [Key feedback §4](../notes/key-feedback.md#4-routes-under-a-directed-bound). Either reading can pay in (4) because **both** come from the gate. For (5) the first pullback already adds r. Omitting it could improperly exclude immediate disagreement.
* Taking a least maximum over arbitrary joins and completing to a common development can add n on the P side. Minimizing from x controls just n. The allowance e can grow very fast, but each new placement gives a new printer. The witness and uncontrolled cost can change as well. An independent objection prompted narrowing the control in §4. Both spellings really are fixed and d(Pₙ,u) detects the delay exactly. This leaves open estimates using the particular gate or both costs of the original list comparison.
* One further objection to a symmetric saving concerns the list itself. In an ordinary G print I against Ω only at index k > 0, with Ω pairs elsewhere. Put Aₘ = G τₘ with the delay from §4 and B = G Ω. Then hₘ = d(B,Aₘ) ≤ d(B,G I) uniformly. Each hₘ-minimizing endpoint belongs to a single finite set, by finite branching. The marked input in G τₘ is under the rigid head a. It can be copied but cannot act as operator. Suppress internal work in surviving copies and replace the input by a variable z. This gives a reduction from G z to an endpoint with holes, each filled in the original by a remaining delay τᵢ, allowing τ₀ = I. There are only finitely many such contexts up to renaming and all i are bounded by some R. Choose a path to each reachable context, of length at most W. For m > W+R replay that path for its context while reducing all copies of τₘ one step per parallel round. After m−R rounds the copies are the R-argument delay. Take R more rounds to reach the indicated fillings, idling separately. Thus even for a least hₘ the Aₘ path may cost at most m, while τₘ to the literal trial output I costs m. No saving of k+1 on **both** arms follows just from birth of the print. The input on the Aₘ arm was already there. This test changes the gate and trials.
* The upper bound, termination of the negative instructions and implication from route agreement to rejection use the earlier [gate](../notes/key-feedback.md) and [finite instructions](../notes/stored-keys.md#3-the-negative-trials), with their cited hypotheses. The review of this inference does not independently certify that chain. Freeze the total cost approach. The effect on the default key of the first differing slot is the remaining question.

## Finite controls

Run `python3.12 experiments/key-budgets/trace.py | diff - results/key-budgets/check.json` from the repository root. Python 3.12.4, no seed. [Source](../experiments/key-budgets/trace.py) and [result](../results/key-budgets/check.json).

Use nine pairs of small guarded codes at P and R for three successive sources with at most nine redexes when enumerating a round. Contract each subset inside first. In 2,632 round tests and 80 further tests with copying, erasure or creation, developing the endpoint gives a possible round out of the development of the source. Node histories keep ordered prefixes, giving the additive weights on summing. The two-reading test uses a smaller constant-print forest. In twelve examples the old and new wrappers exchange roles on two paths to equal syntax. Finishing the delayed key in each new wrapper is needed on these paths. A separate check covers delays 1 through 12. Each of the 40,866 contractions is checked after erasure by de Bruijn and fresh-name substitution. The annotated enumeration and the development function share the same prefix code. These are finite consistency checks only. The code does not run the self-referential trial system or enumerate all histories.

SHA-256 of the source, imported scripts and expected output

```text
75efe00ea717a92327b68ea3614c7627cf6ec86e149888b4f65b1e41f00293a7  experiments/key-budgets/trace.py
04abf7307ce75a89efcd747d41bfd30113755db5b72d503d79903855ce9d1e24  experiments/key-feedback/trace.py
f97970e1df65949da775ca1ba1a7a3f1b2446678761fa2c47acd88dce53fc765  experiments/labelled-cut/trace.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  experiments/regular-separation/probe.py
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  experiments/fixed-descent/control.py
00535af7889aecda3643d2d8d6bdde13e191064ca91fd4d37cefdfabacaf1a1f  results/key-budgets/check.json
```

## Focused Lean check

Does canonical replacement of an arbitrary join preserve each transported round and add at most n to the cost from P? From `formal/` pipe this block to `lake env lean --stdin`, Lean 4.33.1 with one thread. Passed with `propext` and `Quot.sound` for both printed results. [Triangle](../formal/FrontierResearch/FastestPoint/Development.lean#L41) is used twice for transport. The inductive budget theorem supplies the path out of the arbitrary endpoint. The arithmetic consequence assumes both main inequalities. No labels or gates in this check. No new formal files or full build.

```lean
import FrontierResearch.FastestPoint.Development
namespace FrontierResearch.KeyBudgets
open T Directed.Budget FastestPoint.Development
set_option autoImplicit false
variable {A : Type} {b : Nat} {x y : T A}
def advance (n : Nat) (u : T A) : T A := Nat.rec u (fun _ v => dev v) n
theorem transport (r : Rounds b x y) (n : Nat) :
    Rounds b (advance n x) (advance n y) := by
  induction n with
  | zero => exact r
  | succ _ ih => exact Directed.Budget.map dev (fun d => finish (finish d)) ih
theorem budget (r : Rounds b x y) : Rounds b y (advance b x) := by
  induction r with
  | done => exact .done
  | @more n x u y p _ ih =>
    have comm : ∀ k : Nat, advance k (dev x) = dev (advance k x) := by
      intro k
      induction k with
      | zero => rfl
      | succ _ h => exact congrArg dev h
    have h := transport (b := 1) (.more (finish p) .done) n
    rw [comm] at h
    exact Directed.Budget.append ih h

theorem two {p x z : T A} {m n : Nat}
    (h : Rounds m p z) (r : Rounds n x z) :
    Rounds (m+n) p (advance n x) :=
  Directed.Budget.append h (budget r)

theorem gap {h k n j m w c e : Nat}
    (trial : n+k+1 ≤ h) (choice : h+j ≤ m+w+c) (index : e+w+c ≤ k) :
    n+1+e+j ≤ m := by omega
#print axioms two
#print axioms gap
end FrontierResearch.KeyBudgets
```
