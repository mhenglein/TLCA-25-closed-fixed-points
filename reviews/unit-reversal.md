# Checks for reversal at scale one

16 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7787078574) · [Argument](../notes/unit-reversal.md) · Base ca53b6d425fc39f5a190979452fdb82c9823d0fc on codex/tlca-25-20261214.

## Attempts to break the argument

1. The [amplification proof](../notes/reversed-orbits.md#1-the-comparison-that-grows) loses growth. Counting contractions individually also fails because developing one copy before duplication can alter arbitrarily many calls. The early pair control gets the required alternating differences in just one parallel round on each side for arbitrary depth. The states under the pairs have not matched.
2. A directed return for some representative of every Ω-fixed class would have been enough. The term R² P in §2 refutes this. Its absence of a directed return follows even for a different spelling since the price proof starts at that spelling. The new lower bounds are on the parallel arms separately, with no claim of a bound on all paths from the common endpoint.
3. An independent check refuted the claim that a particular push used infinitely often projects to one used infinitely often. The W example of §1 needs just one step. Branching in the tree of visits gives infinitely many uses in the common target. In any earlier term use only **availability**. Mark one dynamic binding after popping, including references through the environments of other closures. At the matching cut after a skipped call, intervening local bindings are absent because the selected operand was outside the contracted binder. With untrimmed environment records the argument must inspect free occurrences, not all links. The two original checks and a separate readback agreed on the repair. No other conclusion uses infinite use on earlier terms.
4. Equality of unbounded open rays does not suffice to equate the two programs. Nor does equality of bounded rays prevent a shift between **different** implementations. The two Turing programs of §3 broke an attempted strengthening. Two reviewers checked the exclusions with a single program and with one word supplied to separate programs. The outermost union in §3 depends on syntactic marks at the endpoint. Recognizing new applications created during the open run could change that test. In the single-word argument a pending call can coincide with an R call before exposing the word. Matching operators and the fresh argument calculation are both needed. At i = j only the comparison of operands decreases the join in that case.
5. R-fixedness allows growing open gaps, and late creation of D D rules out all the specified open representations of X in §4. The open gap measured in §3 is different from the count of created rows in §2. A direct readback checked the two formulas for complete developments including creation under the binder. The open case can include contractions of a supplied r abstraction even when the open syntax has no redex. This is the reason for the applied-letter case of the decoration.

These are ordinary proofs with adversarial checks. The machine for arbitrary representatives uses a β-equivalence test. The general problem of existence of common periods, and the original question for a single arbitrary F, remain open. The simultaneous storage condition is the next test for the former. A resolution at this particular A would still require a new reason why an arbitrary finite S(F) with at least two classes forces such behaviour.

## Literal checks

Run from the repository root with Python 3.12.4.

```sh
python3.12 experiments/unit-reversal/trace.py | diff - results/unit-reversal/check.json
```

The [script](../experiments/unit-reversal/trace.py) checks 3,914 individual steps directly and 17 via the target-directed helper. Every contraction is checked both on indices and with fresh names. The latter helper has a 240-step bound per requested path. The open run has an 800-iteration limit to its twelfth r. Complete developments traverse all the old redex positions, children first. The gap reader consumes pending binders, leaving literal D D untouched. The [fixture](../results/unit-reversal/check.json) covers rounds 1–9 for late pairs, 1–7 for early pairs, the growth example and reductions for the storage counterexample. No random choices. No search for a negative answer and no oracle for jump equivalence.

SHA-256 in execution order for the script, imports and result

```text
e371ce2a337b4485a32135d233993b5360e69b0b471632119916358ae4b7f9d1  experiments/unit-reversal/trace.py
43ed763e969671dce34fe840568636d1d70308f5a0a2deb9b4ae0853fe2587cc  experiments/argument-shift/trace.py
e62d7d4b390747940e8e8c83ff791a240dc4af310f1f03cf097c853c98a7231d  experiments/printed-answers/trace.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  experiments/regular-separation/probe.py
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  experiments/fixed-descent/control.py
b8a66906b5f086af981db3a35ca83e5cbb6b3e8e3107d318b67f94833c0033ce  results/unit-reversal/check.json
```

## Lean check of the two arm budgets

From formal run `lake env lean --stdin` with Lean 4.33.1 and LEAN_NUM_THREADS=1. Both reports gave propext and Quot.sound. The first test lacked an explicit result type on advance and failed to elaborate. The corrected block below passed. The [imported triangle](../formal/FrontierResearch/FastestPoint/Development.lean#L41) is applied twice per step to obtain exactly the old bound after advancing both endpoints. The prefix calculation uses the literal Ω. This checks the transport in §2 only. No new Lean files or full build.

```lean
import FrontierResearch.FastestPoint.Development
namespace FrontierResearch.UnitReversal
open T Directed.Budget FastestPoint.Development
set_option autoImplicit false
variable {A : Type} {b : Nat} {x y : T A}
def advance (n : Nat) (u : T A) : T A := Nat.rec u (fun _ v => dev v) n
theorem transport (r : Rounds b x y) (n : Nat) :
    Rounds b (advance n x) (advance n y) := by
  induction n with
  | zero => exact r
  | succ _ ih => exact Directed.Budget.map dev (fun d => finish (finish d)) ih
def omega : Closed :=
  let u : Closed := lam (app (var none) (var none))
  app u u
def layers (p : Nat) (v : Closed) : Closed :=
  Nat.rec v (fun _ w => app omega w) p
theorem commute (p : Nat) (v : Closed) : dev (layers p v) = layers p (dev v) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    change app omega (dev (layers p v)) = app omega (layers p (dev v))
    rw [ih]
theorem shift {v w : Closed} {p : Nat} (r : Rounds b v (layers p w)) (n : Nat) :
    Rounds b (advance n v) (layers p (advance n w)) := by
  induction n with
  | zero => exact r
  | succ _ ih =>
    have h := Directed.Budget.map dev (fun d => finish (finish d)) ih
    rw [commute] at h
    exact h
#print axioms transport
#print axioms shift
end FrontierResearch.UnitReversal
```
