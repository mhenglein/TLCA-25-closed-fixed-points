# Review of the bound for long iterates

15 December 2026 · [Proof and limitations](../notes/replication-rate.md) · [Control](../experiments/replication-rate/trace.py) · [Expected output](../results/replication-rate/trace.json) · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7735312193)

## Route and independent checks

The starting test asked about observers that distinguish fixed classes while making no use of the input at the head. First check a uniform orientation at a free variable using two erasures and confluence. Use finite cuts to test liveness at a common reduct. Split a group with the two paths from the normal halves. Check the cost of doing this in many nested layers. Only then transfer to an arbitrary representative, charging its own comparison. Test what actual changes on fixed inputs survive and whether replication suffices.

* An independent reading checked the cut equivalence, preservation across color choices and cofinality. The literal calls must have normal halves. Replacing an entire call by a formal constant with a single unfolding rule would not justify the **price** in parallel rounds. Each split uses the actual path to the join.
* A second reading challenged the substitution of a different fixed point into just one block. The group test need not recover the substituted value there. With opposite orders at two fixed points the outputs are on one forward orbit. This gives the exception bound in §3. For the stronger liveness test, the separate proof using perpendicularity rules out even that exception. The latter uses predecessors of every finite depth, with no need for one coherent backward orbit.
* The group after a join can include different generations. Its liveness proof cuts from the **start** of the join. This avoids inferring a common new cutoff by moving generations backwards. Complete developments may also erase individual copies. The uniform count is of groups and gives a lower bound on the number of individually live sites only by the separate confluence argument.
* A final independent reading checked the quantifiers at arbitrary representatives, the two kinds of replacements and the right-spine control. The result in §4 is uniform for S of bounded size too, as the development-size estimate shows.
* No evidence here excludes an operator with diverging costs and a zero asymptotic rate. The positive comparison statement and the exponential growth control place no upper bound on actual fixed counts.

## Finite checks

Run `python3.12 -B experiments/replication-rate/trace.py` at the repository root. It uses only the standard library, loading existing tools from the same checkout. It compares recursive complete development to the inside-first replay of all initial redexes. Each ordinary step in the replay is checked by indexed and fresh-name substitutions. It checks the triangle property on 42 pairs from five short terms, including duplication, erasure, free variables and reduction under a binder. A chain of 16 identities takes one full development.

For the last example of the note, n = 0 through 4 and m = 0 through 3 give the exact counts (n+1)·2ᵐ. From the first development on, every counted path is checked to use only the two fields of Ω branches. The sample also checks both fixed equations, four stream inputs and the literal right-spine joins of lengths zero through six. The lower bounds, disjointness of classes and injection use the ordinary proofs. The opposite control replays the two 59-step paths of [changing-arguments](changing-arguments.md#a-genuine-collision-with-inactive-leaves). Those two sets of marks can disappear. No negative β decision is inferred from a search limit.

## Lean check of the comparison

Lean stdin, in formal/ using the existing pinned environment with one thread. Both printed dependencies were propext and Quot.sound. This checks the exact price equivalence and the numerical transfer on actual terms for **any** predicate pack with initialization, doubling and persistence as displayed. For the application take pack x r to mean existence of r disjoint live groups in x. Its three properties are ordinary arguments in §§1–3. No axiom representing them was added.

```lean
import FrontierResearch.FastestPoint.Development
namespace FrontierResearch.ReplicationTest
open T Directed.Budget FastestPoint.Development
variable {A : Type} {s t u v : T A} {i j : Nat}

def full (k : Nat) (x : T A) : T A :=
  match k with
  | 0 => x
  | n+1 => full n (dev x)

theorem rounds (k : Nat) (x : T A) : Rounds k x (full k x) := by
  induction k generalizing x with
  | zero => exact .done
  | succ _ ih => exact .more (FastestPoint.Development.all _) (ih _)

theorem monoDev (h : Red t u) : Red (dev t) (dev u) := by
  induction h with
  | refl => exact .refl
  | step r _ ih => exact .step (finish (finish r)) ih

theorem monoFull (i : Nat) (h : Red t u) : Red (full i t) (full i u) := by
  induction i generalizing t u with
  | zero => exact h
  | succ _ ih => exact ih (monoDev h)

theorem later (h : Rounds i t u) : Red u (full i t) := by
  induction h with
  | done => exact .refl
  | more r _ ih => exact ih.trans (monoFull _ (.step (finish r) .refl))

theorem exactCost : Compare i s t ↔ Red t (full i s) := by
  constructor
  · rintro ⟨_,r,d⟩
    exact d.trans (later r)
  · intro r
    exact ⟨_,rounds _ _,r⟩

theorem transfer (h : Compare i s t) (r : Rounds j t u) (e : Red (full (i+j) s) v) :
    Red u v :=
  (exactCost.mp (h.right (j := j) (p := u) ⟨_, r, .refl⟩)).trans e

theorem countBound {a c q m : Nat} (size : T A → Nat)
    (pack : T A → Nat → Prop)
    (initial : ∃ x, Rounds a t x ∧ pack x q)
    (split : ∀ x r, pack x r → ∃ y, Rounds c x y ∧ pack y (r*2))
    (keep : ∀ x y r, pack x r → Red x y → r ≤ size y)
    (h : Compare i s t) (e : Red (full (i+(a+m*c)) s) v) :
    q * 2^m ≤ size v := by
  have stage : ∀ k : Nat, ∃ y, Rounds (a+k*c) t y ∧ pack y (q * 2^k) := by
    intro k
    induction k with
    | zero => simpa using initial
    | succ k ih =>
      obtain ⟨x,d,b⟩ := ih
      obtain ⟨y,f,w⟩ := split x _ b
      rw [Nat.succ_mul,← Nat.add_assoc,Nat.pow_succ,← Nat.mul_assoc]
      exact ⟨y,append d f,w⟩
  obtain ⟨_,r,f⟩ := stage m
  exact keep _ _ _ f (transfer h r e)
#print axioms exactCost
#print axioms countBound
end FrontierResearch.ReplicationTest
```
