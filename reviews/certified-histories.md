# Review of certified returns

17 December 2026 · [Argument](../notes/certified-histories.md) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7790829336) · [First result](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7790900860)

**Status.** Ordinary arguments and focused checks on the research branch from 74b5004b08fb8bbf75616e123f4a1df283a4132b. No new attainable count. The counterexample concerns a uniform bound over a family of one-field operators. It does not vary the input of just one fixed two-list operator. Section 5 concerns that second problem under its earlier construction and route hypotheses.

## Review findings

* The [previous machine example](../notes/history-cycles.md#5-a-limit-even-without-a-numerical-formula) could wait forever on a particular front and lacked the corresponding positive proofs. Here the machine is run for a bounded time at each address. The later derivation that a front equals S uses realization of its own link and a fixedness equation, which the address program is never asked to search for. Checking a supplied finite proof at the even addresses does not require evaluating the list.
* An independent reader first checked the minimum with the threaded stream, then read the actual definitions and proof in §§1–3. The selected stream index after s transfers is still uk. The reader skips u(k−s) prepended cells, so the old stream contributes its entry us. The tail argument is advanced at the change of register. The current note makes the address of the earliest successful odd branch explicit. Keeping the initial identity guards outside the data was important for checking the pending stops.
* Independent checks of §§4–5 confirmed the delayed-tag head exclusion and the first-field price. The bound c at the right binder is uniform only **after** selection. The early choice in §5 must leave its payload untouched. A loop with the same syntax need not carry the same histories. The minimum was taken directly against R because treating a reduct reached before P as a reduct of P need not preserve cost. The free partial opening leaves the remaining identity on a variable pending.
* Simulating an unknown halt inside the initial head of a fixed reader had no unconditional fixedness proof. Shifting only a second-field register fails the first-field test when the next first-field call is untouched. Whether both fields can advance enough in the actual trial remains open. The two cases of the count in §§2 and 4 use every closed input or an injection on all closed classes respectively. Testing only the register calls would not give these conclusions.

## Python

From the repository root with Python 3.12.4

```sh
python3.12 experiments/certified-histories/trace.py | diff - results/certified-histories/check.json
```

The [script](../experiments/certified-histories/trace.py) uses the previous literal evaluator with a named substitution check. It builds six normal controller tests, executes 4,893 contractions including 54 shifted and seven data reads, and records 79 head runs. The test programs choose a specified branch at positive indices, use the identity as sample data and skip u times the test index. One small case uses the whole test controller L, and the longer tests use a small closed parameter K, stopping before applying the returned F iterates. A separate breadth-first search checks the depth formula on 80 finite graphs for u from two to six and k from one to sixteen, using addresses by test number and continuation depth through k+3. The lower bound beyond those limits and exclusion of other reductions are mathematical arguments. The tests do not compile the syntax recursion, search over all returns, or measure β-inequivalence. See [output](../results/certified-histories/check.json).

SHA-256

```
62850347ed4049daafa713cadc5a93989e99e551e7589f4224bf3d3175fb5392  notes/certified-histories.md
4062d25874e7b8d8333b0a6f2f7629adbe569ea36c158bdfd07f42110a18aec1  experiments/certified-histories/trace.py
755b031d25ab837c7fbbc74087be69d054b1cb471c6e2b5896cc4674875e78cb  results/certified-histories/check.json
```

## Lean

Does the actual stream, including substitution under its pair binder, have the two forward paths claimed for every finite prefix length? Tested from `formal/` using `lake env lean --stdin`, Lean 4.33.1 with one thread. Early attempts missed the change of stream argument on descent and the needed substitution identity under the binder. The input below passed. The printed dependencies for `Cells.both` were `propext` and `Quot.sound`. The hypothesis is the forward unfolding, not just fixedness modulo β. This test does not formalize the printed endpoints, displays, class counts or the transfer to the other operator. No full formal build.

```lean
import FrontierResearch.Generator
open FrontierResearch T Generator
namespace Cells
local infixl:70 " ·ₗ " => T.app
def pair {α : Type} (x y : T α) :=
  lam (var none ·ₗ ren some x ·ₗ ren some y)

def half : Closed :=
  let z := var (some (some none))
  let b := var (some none)
  let x := var none
  lam (lam (lam (pair x (z ·ₗ z ·ₗ b ·ₗ (b ·ₗ x)))))

def stream (F x : Closed) := half ·ₗ half ·ₗ F ·ₗ x

theorem pop (F x : Closed) :
    Red (stream F x) (pair x (stream F (F ·ₗ x))) := by
  apply Red.trans (.app (.app fire .refl) .refl)
  apply Red.trans (.app fire .refl)
  apply Red.trans fire
  have drop (m n : Closed) :
      sub (up (plug n)) (ren some (ren some m)) = ren some m := by
    rw [subRen]
    exact (renSub (ren some m) (plug n) some).symm.trans (congrArg (ren some) (cancel m n))
  change Red (lam (var none ·ₗ ren some x ·ₗ
    (ren some half ·ₗ ren some half ·ₗ sub (up (plug x)) (ren some (ren some F)) ·ₗ
      (sub (up (plug x)) (ren some (ren some F)) ·ₗ ren some x)))) _
  rw [drop]
  exact .refl

def out (F : Closed) : Nat → Closed → Closed
  | 0, x => stream F x
  | n+1, x => pair x (out F n (F ·ₗ x))

def push (P : Closed) : Nat → Closed → Closed
  | 0, x => x
  | n+1, x => pair P (push P n x)

theorem both {F P : Closed} (h : Red P (F ·ₗ P)) (n : Nat) :
    Red (stream F P) (out F n P) ∧
    Red (push P n (stream F P)) (out F n P) := by
  have advance (k : Nat) (x y : Closed) (p : Red x y) :
      Red (out F k x) (out F k y) := by
    induction k generalizing x y with
    | zero => exact .app .refl p
    | succ k ih =>
      exact .lam (.app (.app .refl (renameRed p some))
        (renameRed (ih _ _ (.app .refl p)) some))
  have expose (k : Nat) (x : Closed) : Red (stream F x) (out F k x) := by
    induction k generalizing x with
    | zero => exact .refl
    | succ k ih => exact (pop F x).trans (.lam (.app .refl (renameRed (ih _) some)))
  induction n with
  | zero => exact ⟨.refl,.refl⟩
  | succ n ih =>
    have go := advance n _ _ h
    exact ⟨expose _ _,
      .lam (.app .refl (renameRed (ih.2.trans go) some))⟩
#print axioms Cells.both
end Cells
```
