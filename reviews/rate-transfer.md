# Review of the rate transfer

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7744373723) · [Note](../notes/rate-transfer.md) · [Profiles](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7744663428) · [Action](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7744831879) · [Script](../experiments/rate-transfer/trace.py) · [Output](../results/rate-transfer/trace.json)

Local base ebcd584c31574258135aac65d281ffab755334c8. The rate, realization, action and collapse theorems are ordinary arguments, with a limited Lean check. The unrestricted count remains open.

## Independent checks and discarded steps

1. Attempting to bound the rate at one actual fixed class from another using two open axes or opposite edits fails. Independent review supplied Binary spellings at two different large rates. The one-step restart alone bounds every bare rate there, even with divergent labels. The same example also defeats the use of agreement for all choices in place of a finite list covering every solution.
2. A second analysis suggested transporting the rate in the opposite direction through a hidden state with a rigid field. The final proof uses z I at a fresh z in place of Ω z, so the update on a variable is normal. This keeps both halves in §5 normal and preserves exact comparison of indices. Carrying C itself in the packet makes the action uniform. A possible unbounded charge for unpacking i transitions was avoided by factorization to the first binder. Only a comparison already ending at a binder justifies that step on the right.
3. An independent review of §2 tested closed zeros with reductions under the surrounding halves. In the comparison one must distinguish pending and exposed terms by the ability of their operators to reach a binder. Equal arities alone would not do this. The proof includes the distinction between the cost to expose layers and the directed comparison cost to the original remainder.
4. The separate check on the change of the key in Binary spellings §6 confirmed that only the final tag of P′ changes. The bound for the decoder is computed before the large integer p. The key need not normalize. We dropped a proposed use of Ω t as automatically missing the new key. No such assertion occurs in the rate construction. The rational scaling comes from literal rotations in §3.
5. For §5 a first argument compared the ancestors of two marked occurrences in the common reduct. Review supplied the shorter rank-reset bound in the note. The same direct calculation shows why the full open identity must be excluded. All uses of projection concern head steps in an actual deterministic trace, with both records reduced at the indicated budgets. The nonidentity hypothesis and the fact that the state is ignored up to the first binder are both needed.
6. Further review of the completed argument checked the kernel at arbitrary closed inputs, preservation of period and the constant value in §7. We added the extension of the kernel to the normal code of §5 after that check. Its proof uses n = 0 and compares different states, which changes neither terminal rank nor the number of remaining head steps. We also specified saturation and the uppermost cut when a classifier is promised only on fixed inputs. No gap was found in the stated results. The proposed transfer of a decision on the twice-encoded image to all B-fixed points remains unjustified.

## Finite controls

Run `python3.12 -B experiments/rate-transfer/trace.py` with CPython 3.12.4. No random input. Every contraction is compared using [de Bruijn indices](../experiments/regular-separation/probe.py) and [independent fresh names](../experiments/fixed-descent/control.py). In a parallel round the specified sites must all be initial redexes. They are then processed deepest first.

* The 96 packet exposures cover lengths one to four, powers zero to three and offsets through two rotations plus one. The direct expected position and number of wraps are computed before comparing the syntax. The fields have divergent operators.
* For the 25 explicit joins take n and h from one to five, C = B and X = N Iʰ⁻¹ N with N = λb₁…bₕ₋₁ v s.s (v Iʰ⁻¹ v). Here h steps yield B(X) literally. A free outer operator emits each layer in two steps. The left paths cost nh + 2 parallel rounds including both the nested self-applications and the separate X expansion. The right paths advance the internal state of the terminal. Each final term agrees literally. The script checks this construction, without computing minimum costs.
* For the reader H(w) = w I and F = B, all 18 tests reach the claimed terminal after 14 steps per observed layer, for a free variable, I and Ω. The total for all syntax tests is 4299 contractions.
* An independent finite model compares synchronous meeting by tracing pairs to equality or repetition with the test at depth equal to the domain size. It checks the induced action, bijectivity there and agreement of fixed sets. All 82481 ordered pairs for the 3413 maps on domains of size one through five pass. This does not bound unrestricted λ-terms.

## Lean stdin

Does stripping two state arguments preserve the charged budget through an arbitrary head prefix, and what follows when the suffix lengths match? The following test passed with `lake env lean --stdin` under formal/ at pinned Lean 4.33.1 with one thread. Both sync and field reported `propext` and `Quot.sound`. These are conditional uses of [budgeted factorization](../formal/FrontierResearch/Directed/Budget.lean#L88) and the [uncharged version](../formal/FrontierResearch/WeakHead.lean#L284). In sync take duration to read the number of trailing I operands in the exposed final field, less the shared k, with zero for unrelated inputs. The syntax establishing those counts and the specified head forms is proved informally. Neither transfer of rank labels nor the asymptotic argument was submitted to Lean.

```lean
import FrontierResearch.Directed.Budget
open FrontierResearch FrontierResearch.WeakHead FrontierResearch.Directed.Budget
open FrontierResearch.T
namespace ReadCost
variable {A : Type}

def Stop (q : T A) (p : Nat → T A) :=
  ∀ {s}, Path q s → ∃ i h, s = app h (p i)

theorem read {a b : T A} {s t : Nat → T A} {n : Nat}
    (x : Stop a s) (y : Stop b t) (h : Compare n a b) :
    ∃ i j, Compare n (s i) (t j) := by
  obtain ⟨_,g,k⟩ := h
  obtain ⟨_,e,w⟩ := FrontierResearch.Directed.Budget.factor g
  obtain ⟨_,e',w'⟩ := FrontierResearch.WeakHead.factor k
  obtain ⟨i,_,rfl⟩ := x e
  obtain ⟨j,_,rfl⟩ := y e'
  obtain ⟨_,_,rfl,_,h⟩ := innerApp w
  cases w' with
  | app _ f => exact ⟨i,j,_,h,f⟩

theorem field {a b : T A} {c d : T (Option A)} {n : Nat}
    (y : ∀ {s}, Path b s → (∃ u v, s = app u v) ∨ s = lam d)
    (p : Red a (lam c)) (h : Compare n a b) : Compare n c d := by
  obtain ⟨_,g,k⟩ := h.left p
  obtain ⟨_,rfl,g'⟩ := binder g
  obtain ⟨_,e,w⟩ := FrontierResearch.WeakHead.factor k
  rcases y e with ⟨u,v,rfl⟩|rfl
  · cases w
  · cases w with
    | lam f => exact ⟨_,g',f⟩

theorem sync {a b : T A} {s t : Nat → T A} {n k : Nat}
    (x : Stop a s) (y : Stop b t) (h : Compare n a b)
    (duration : T A → Nat)
    (forced : ∀ i j, Compare n (s i) (t j) →
       duration (s i) = duration (t j))
    (count : ∀ i, duration (s i) = k+i)
    (count' : ∀ j, duration (t j) = j) :
    ∃ i, Compare n (s i) (t (k+i)) := by
  obtain ⟨i,j,g⟩ := read x y h
  have e := forced i j g
  rw [count,count'] at e
  exact ⟨i,e.symm ▸ g⟩
#print axioms sync
#print axioms field
end ReadCost
```
