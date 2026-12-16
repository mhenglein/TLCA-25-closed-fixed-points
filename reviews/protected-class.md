# Review of a protected fixed class

16 December 2026 · [Proof note](../notes/protected-class.md) · [Open problem](../research/questions/Q001.md)

**Result.** The forward-reduct implementation gives a genuine failure of the proposed separation by proof search. Its first n defining links are special. The construction does not analyze every list that is extensionally correct on the named inputs.

## Proof checks

* One independent reader suggested supplying a tag to a recursive call in the printer. Printing that call at each link gives a weaker example in which the operand is only β-equal to the intended anchor. I first checked that a modified one-level tail permits the anchor itself, then used the actual two [stage expansions](../formal/FrontierResearch/Links.lean#L199) to get the specified forward reduct without changing the C021 term.
* Two readers checked the one-level comparison, including the distinction between a pending printer and an exposed tag. A different spelling of a β-equivalent endpoint can invalidate a proposed descent. One reader pointed out that an extra link between two state payloads can make itself β-trivial by identifying their already fixed values. Extra pairs must be handled as **literal vertices**, even if they ultimately give equal terms. Sections 4 and 5 impose the corresponding restrictions, and §6 uses exclusion from every extra endpoint.
* An independent reader checked the n-level argument. The first reductions go to the same specified tree, avoiding a change of representatives in a bounded join. For the reduction from an anchor the input letter at its own level is already Aᵢ. Only the tail is expanded there. The path between U terms can use every original link at any level. The argument by colors accounts for the two ends simultaneously. The reader verified the protected comparison under default links. I also checked the stronger (5) at a common value outside S, where even occurrences of extra A₀ endpoints are harmless. The test for an arbitrary list in §6 needs just its first different vertex. The state on the left does not change during the descent.
* For the final injection the search in W ranges over **all** closed arguments. Searching only on the argument actually passed would not preserve that argument on every unsuccessful run. The existence of one miss allows a fixed alternative return value. All resulting states differ from the normal anchor tags. Proofs of the negative cases use confluence and weak head factorization, with no assumption that the arbitrary argument is normalizing.

I also considered reading a label by displacement of the distinguished payload at a particular join. Even a protected input has aligned comparisons, by lifting a comparison under another F. There is no argument that the chosen comparison ever shows a displacement. For an unexpanded right operand, copying the deformation into the generator changes later uses as well. The present proof changes one occurrence in an exposed child instead. Attempts to place the variation in the starting address, in the repeated generator or in its head selector did not give the required open equality with the unchanged remaining tail. No impossibility follows for these printers. Unlike [A149 feedback](../notes/congruence-feedback.md#2-extra-links-that-pay-for-themselves) the base list here separates all the anchors. The [infinite extras for A025](../research/approaches/A025.md) alone do not give a family through the named classes.

## Finite printer control

Run `python3.12 experiments/protected-class/trace.py` at the repository root. The [test](../experiments/protected-class/trace.py) uses [named and index substitutions](../experiments/regular-separation/probe.py) for every contraction. Python 3.12.4, no random choices, no external packages. It checks the 2n+1 projection selectors and actual address texts through the first repeated filler at n = 1,2,3, including both branches. It also checks U(t) with arbitrary sample arguments including Ω, a boxed Ω and a boxed free variable, and obtains the identical state using the full V V spelling.

The [result](../results/protected-class/trace.json) is PASS for 18 address dispatches and 21 state unfoldings, with 56, 122 and 232 contractions by n. The head limit is 100 per dispatch. A more expensive first version duplicating the full printer at every occurrence was interrupted with no result. The recorded test shares the half in the dispatch and uses a let expression for E in the printed state. The two stage operators are open symbols applied to E and a. This checks binding and parameter propagation at the printer, **not** the whole forest or all orderings of β steps.

## Lean test of the actual stages

Does the **same tree** result by forward reductions for each possible anchor index, with the original join bound? Lean 4.33.1 checked the following on stdin from `formal/` via `lake env lean --stdin`, one thread. No new formal file. `throughAnchor` and `readBack` used propext, Classical.choice and Quot.sound. `self` used propext and Quot.sound. The earlier single-level test gave the same conclusion for that level. The generalized version is given here.

```lean
import FrontierResearch.Links
namespace FrontierResearch.Protected
open T Stages Recurrence
local infixl:70 " ·ₗ " => T.app

def tree (c : Data) (A : Nat → Closed) (M : Closed) (k : Nat) : Nat → Body
  | 0 => item c k M
  | n+1 => stage c k (A k) (tree c A M (k+1) n ·ₗ gAt c k)

variable {c : Data} {A : Nat → Closed} {M N U : Closed} {i k n : Nat}
def X (c : Data) (A : Nat → Closed) (n : Nat) (M : Closed) : Closed :=
  lam (tree c A M 0 n)

theorem changePayload (h : Red M N) (k : Nat) : Red (op c k M) (op c k N) :=
  .app .refl (.app .refl (h.map (fun v => v.rename some)))

theorem grow (h : ∀ j, k ≤ j → j < k+n → Red (entry c j) (A j)) :
    Red (item c k M) (tree c A M k n) := by
  induction n generalizing k with
  | zero => exact .refl
  | succ n ih =>
    rw [tree]
    exact (Links.advance c k M).trans
      (.app (changePayload (h k (by omega) (by omega)) k)
        (.app (ih (k := k+1) (by intro; intros; apply h <;> omega)) .refl))

theorem insert (h : ∀ j, k ≤ j → j < k+n → Red (entry c j) (A j))
    (l : k ≤ i) (r : i < k+n) (e : Red (twice c i) M) :
    Red (item c k (A i)) (tree c A M k n) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [tree]
    have b : ∀ j, k+1 ≤ j → j < k+1+n → Red (entry c j) (A j) := by
      intro; intros; apply h <;> omega
    by_cases wki : k = i
    · subst i
      have g := ((left (reachG c) (w (index c k))).trans (.step (finalG c k) .refl)).red
      exact .app .refl (g.trans (.app ((Red.app (changePayload e (k+1)) .refl).trans
        (grow b)) .refl))
    · exact (Links.advance c k _).trans
        (.app (changePayload (h k (by omega) (by omega)) k)
          (.app (ih b (by omega) (by omega)) .refl))

theorem forward (h : ∀ j < n, Red (entry c j) (A j)) :
    Red (Shorten.out (body c) M) (X c A n M) := by
  rw [outBody]
  exact .lam (grow (by intro; intros; apply h; omega))

theorem throughAnchor (h : ∀ j < n, Red (entry c j) (A j))
    (r : i < n) (e : Red (twice c i) M) :
    Red (Shorten.out (body c) (A i)) (X c A n M) := by
  rw [outBody]
  exact .lam (insert (by intro; intros; apply h; omega) (Nat.zero_le _) (by omega) e)

theorem readBack (h : ∀ j < n, Red (entry c j) (A j))
    (l : Red (X c A n M) U) (r : Red (X c A n N) U) :
    Links.Chain c M N (nodes U) M N :=
  Links.extract ((forward h).trans l) ((forward h).trans r)

theorem self (h : ∀ j < n, Red (entry c j) (A j)) (B : Closed)
    (e : Beta M (B ·ₗ X c A n M)) :
    Beta (X c A n M) (classifier c ·ₗ (B ·ₗ X c A n M)) := by
  exact .trans (.symm (forward h).sound) (.trans (.symm .root) (.app .refl e))

#print axioms throughAnchor
#print axioms readBack
#print axioms self
end FrontierResearch.Protected
```

Here M is the unreduced program U(t), and X takes that program as its argument. Lean assumes the indicated reductions of the printed ends and the equality of M to B applied to its tree in the last theorem. Construction of the printer, open substitution, tag reflection, the waiting argument and all cardinality conclusions are ordinary proofs.
