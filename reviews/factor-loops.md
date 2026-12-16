# Review of the permutations from two factorizations

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7780693240) · [Argument](../notes/factor-loops.md) · Base 9ce06e1

## Questions checked

* Which identification is used? At an operator equality the loop goes out by Qₐ and back by Pᵦ. Equality only on closed arguments does give the same fixed set, but a choice program could still distinguish the two operators. The proof uses equality at the chosen answers. The family code is the same at all parameters.
* Can an open diagonal product already realize this exchange? Independent replay after splitting a free name rules that out. At each **closed** parameter the example even allows the data input to be free. At the two endpoints the reversal agrees with both its arguments free, by the symmetry of M.
* Can an unordered pair be read as an ordered pair? The first attempt needed a closed reader on the opaque M term. The surviving construction instead puts the query binder outside M. One independent check verified the strictly smaller comparison under the pending last binder of M. Another verified the consistency of both label blocks. All statements about the kernels for nonnormal payloads rely on the [ordinary list proof](../notes/finite-without-return.md#reading-a-finished-forest).
* Can different answers become equal after returning? The inverse equations exclude this at one parameter. Across parameters c,d force agreement of relative positions even if a whole swap occurred on only one side. An alternative for asymmetric solutions used tags with two leading binders to separate early stops from final pair operands. That alone need not supply a uniform choice at the reversed operator. Independent review also checked the actual Curry choice.
* Can a copy of the variable operator occur in just one of the bottom halves at the first probe? Yes. The independent check of the two-test argument required considering both halves separately. Unfolding twice at the second probe rules out both literal first guards. The two lists are intentionally nonexhaustive.
* The initial tuple argument applied the result to each coordinate. Review pointed out that λk.k (k x t) y has projections x,y but need not equal the pair. The revised proof requires tuple equality at the tests and restores the entire tuple at the first reduction before making the second substitution. The only parts outside the fields are the binder and neutral prefixes containing its bound name.

## Literal checks

Run `python3.12 -B experiments/factor-loops/trace.py` at the repository root and compare with [the saved counts](../results/factor-loops/check.json). Python 3.12.4, deterministic with no external packages. The [script](../experiments/factor-loops/trace.py) uses [de Bruijn substitution](../experiments/regular-separation/probe.py), with a separate [named calculation](../experiments/fixed-descent/control.py) at each of 3,858 steps.

The 36 open and closed pairs include an extra turn under the pending last binder. The driver tests use a placeholder Ω as a common binary program and literal rigid labels. They check conversion of the Curry half, the exchange under the two binders and the 12 openings. They do **not** implement either list classifier. For three tags and zero through six exposed guards the script enumerates the 741 choices with a marked suffix and 1,524 choices without. It checks the displayed projections by reduction, and counts obstructions by the old guard or tag using the cancellation rule of the proof. No general result on nonconvertibility is inferred from this finite check.

SHA-256 for the script, the two dependencies above in order and the saved output

    ba4d3278cb3b627e0f7276eeb04ba8e61fde551d3d4cd80636cb8956a9ed8fbe
    d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b
    1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f
    39435ce037e5d461208ff3e3543293f8ec382ba3af19e892e4d5a6afb3b574d6

## Transport under an actual cover

Does the finite-list hypothesis suffice to fix **every** selected answer under a loop, even when one only knows that z gives the same value at the two endpoints? Lean 4.33.1 checked the following with `lake env lean --stdin` in `formal/`. The [imported family theorem](../formal/FrontierResearch/DemandedSeeds/Collision.lean) requires a closed code and fixation at every closed parameter. The list may contain repeats or extra elements. The axiom report for `mixed` gives `propext`, `Classical.choice` and `Quot.sound`. The result checks this implication for actual β. The construction, comparison arguments and two tests are ordinary proofs.

```lean
import FrontierResearch.DemandedSeeds.Collision
namespace FrontierResearch.Factors
open T DemandedSeeds.Collision
local infixl:70 " ∙ " => T.app
def familyCode (p z : Closed) : Closed :=
  lam (ren some p ∙ var none ∙ (ren some z ∙ var none))
def out (p z t : Closed) := p ∙ t ∙ (z ∙ t)
theorem mixed {d p q z : Closed} {l : List Closed} (cov : Covers d l)
    (pq : ∀ t x : Closed, Beta (p ∙ t ∙ (q ∙ t ∙ x)) (d ∙ x))
    (rev : ∀ t : Closed, Beta (q ∙ t ∙ out p z t) (z ∙ t))
    (a b c : Closed) (e : Beta (z ∙ a) (z ∙ b)) :
    Beta (p ∙ b ∙ (q ∙ a ∙ out p z c)) (out p z c) := by
  have fam (t : Closed) : Beta (familyCode p z ∙ t) (out p z t) := by
    apply Beta.root.trans
    simp only [sub, cancel, plug, out]
    exact .refl
  have h (t : Closed) : Fixed d (out p z t) :=
    (pq t _).symm.trans (.app .refl (rev t))
  have k := family cov fam h
  exact (Beta.app .refl ((Beta.app .refl (k c a)).trans
    ((rev a).trans e))).trans (k b c)
#print axioms mixed
end FrontierResearch.Factors
```
