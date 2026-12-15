# Review of cancellation tests

15 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7740589649) · [Argument](../notes/cancellation-tests.md) · [Controls](../experiments/cancellation-tests/trace.py) · [Results](../results/cancellation-tests/trace.json)

## Argument and scope

The question was whether one can remove the circular use of the new fixed equation in a binary choice proof by bounding or deciding cancellation. The [extension proof](../notes/boolean-extensions.md) is the dependency for the selector test and the compiler. Here the construction needs the ordinary literal-code part of [A149 §3](../notes/congruence-feedback.md#3-self-reference-and-exactness). All syntax, kernel and counting arguments are ordinary.

* First try a race against a proof of equality to a **leaf** in the pure extension. On nonhalting it also rules out every pure expression, since (1) preserves finite observations and a diagonal then holds in β. Checking all cancellations for truth therefore gives a conjunctive lower bound.
* Independent review improved the race to search even with unrestricted cancellation. This requires β-injectivity. Only a winning hit is contradictory. On divergence the failure is now visible at a diagonal, giving the last cut test. A last cancellation may have a premise already involving a lost observation. Thus the promise procedure must read the proof in forward order and stop on rejection.
* The statement with contexts needs equality of finite views at a hypothetical finite set. An arbitrary pool can use the full syntax number, beyond substituting the input into a context satisfying a test at an old answer.
* Independent review of the one-layer construction checked the use of ordinary forward links before proving injectivity. It uses no rule for periodic uniqueness in larger theories. One bundled equality avoids extra cancellations. Giving endpoints priority leaves one unused root per component missing both endpoints. Joining endpoint components is safe only under the β-valid implication.
* The wait tag matters. Even if the two endpoint terms agree before any edges arrive, a negative query must force a visible difference. Fresh numerals separate the records. The additional pairs used for the reverse degree bound need no links. The Ω around the kernel output preserves β equality and inequality and makes every tested pair of images agree observationally.
* An attempted priority argument to separate different bounds by reserving one fresh negative bit per row could be invalidated by earlier fills of that row. We dropped it. The result transfers a given bound in each direction. It needs no hierarchy theorem.
* A separate final check confirmed the example with one fixed class, the example with infinitely many, and the quantifiers on the reductions. We made explicit that the online test uses effective certificate search. No algorithm for comparing images follows here from a classification on fixed inputs. Q001 is open.

## Finite controls

From local base e53a18f345e6e0790fde2ffaaacb05378610a9f2 with the scoped changes run `python3.12 -B experiments/cancellation-tests/trace.py` under CPython 3.12.4. No random inputs or dependencies outside the standard library.

* For every ordering on paths of lengths 1 to 5 and both endpoint conditions there were 306 runs. At each consistent prefix compare the waiting instructions with independent undirected reachability and check the query tag. Unused roots are distinct symbols here. The proof allows unintended β equalities at those roots. All 153 attempts to join distinct endpoints across a full path were rejected. These are the intentionally invalid implications.
* On proof lists through length four vary the truth flags and let each query require any contiguous suffix of the earlier observations. There were 6565 schedules with 6122 stopping on a no. All tests reached had the promise. A backward pass can immediately query outside the promise with flags 3,0 and both starts at zero. The first line loses agreement, the second depends on it.
* These tests exercise the abstract scheduling and path mechanisms. They neither simulate λ reduction nor instantiate the hypothetical finite example.

## Lean stdin

Can the schedule be run using only a partial test, and do the two answers have the right implications? Here ok is the promise, obs is agreement of observations on the conclusions, eqv is β equality there. The recursive ready condition says agreement so far suffices for the next promise. Run records a terminating trace. The proofs concern existence and implications of these traces under the abstract hypotheses. From formal/ using `lake env lean --stdin`, pinned v4.33.1, single thread, both proofs passed without axiom dependencies.

```lean
import Std
namespace Schedule
variable {α : Type}
inductive Run (ans : α → Bool → Prop) : List α → Bool → Prop where
  | done : Run ans [] true
  | stop {x xs} : ans x false → Run ans (x :: xs) false
  | more {x xs b} : ans x true → Run ans xs b → Run ans (x :: xs) b

def ready (ok obs : α → Prop) : List α → Prop
  | [] => True
  | x :: xs => ok x ∧ (obs x → ready ok obs xs)
def allQ (p : α → Prop) : List α → Prop
  | [] => True
  | x :: xs => p x ∧ allQ p xs

variable {ok obs eqv : α → Prop} {ans : α → Bool → Prop}

theorem total (promise : ∀ x, ok x → ∃ b, ans x b)
    (yes : ∀ x, ok x → ans x true → obs x)
    (xs : List α) (h : ready ok obs xs) : ∃ b, Run ans xs b := by
  induction xs with
  | nil => exact ⟨_, .done⟩
  | cons x xs ih =>
    obtain ⟨b,hb⟩ := promise x h.1
    cases b with
    | false => exact ⟨_, .stop hb⟩
    | true =>
      obtain ⟨d,r⟩ := ih (h.2 (yes x h.1 hb))
      exact ⟨d, .more hb r⟩

theorem sound (yes : ∀ x, ok x → ans x true → obs x)
    (no : ∀ x, ok x → ans x false → ¬ eqv x)
    {xs : List α} {b : Bool} (run : Run ans xs b) (h : ready ok obs xs) :
    (b = true → allQ obs xs) ∧ (allQ eqv xs → b = true) := by
  induction run with
  | done => exact ⟨fun _ => True.intro, fun _ => rfl⟩
  | stop r =>
    exact ⟨fun a => by contradiction, fun a => False.elim (no _ h.1 r a.1)⟩
  | more r _ ih =>
    have v := yes _ h.1 r
    obtain ⟨f,g⟩ := ih (h.2 v)
    exact ⟨fun a => ⟨v, f a⟩, fun a => g a.2⟩
#print axioms total
#print axioms sound
end Schedule
```
