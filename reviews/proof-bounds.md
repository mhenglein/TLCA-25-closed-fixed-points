# Checking the cost of a promised input

15 December 2026 · [Proof](../notes/proof-bounds.md) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7736704682) · [Machine controls](../experiments/proof-bounds/trace.py) · [Expected output](../results/proof-bounds/trace.json)

## Questions and counterexamples

1. Can a classifier wait for the term to establish its own fixedness? First test a program that suspends with one redex. Compare **both** sides of a join and check whether a prefix mistaken for the whole program could supply the proof. Independent review confirmed the final operand argument. It also proposed the two-context version and the test using Church pairs. In that test an open context itself contains the phase, so the unconditional generalization to two changing contexts fails.
2. It is vital to test every redex of the phase. An initial counterexample with an extra λp.s p in the recursive body had five redexes at the join. The simplification in §1 has just two. The paths in the output descend through operator 0 and operand 1. In that example the closed operator is neither constant nor identity by its open normal form.
3. Replace the concrete certificate by an arithmetic proof. A first argument just ran a classifier for the time taken by an already terminating program. Running both programs together also handles false halting proofs. Independent review checked the external equivalence in the syntax-only case and suggested the domination proof in §4. In the version receiving p, the true certificate when the classifier wins is the **actual** reduction to one of the two answers. This justifies correctness even if the original arithmetic proof was unsound. No internal reflection principle is invoked.
4. Any reasonable hope of deducing the count from these results alone fails the simultaneous test of §5. At fixed F, the arithmetic lower bound concerns proofs of existence of a β certificate. Actual concrete certificates can include the entire calculation that precedes a choice. A finite cover still gives the promised classifier on syntax.

A final independent reading checked the stack compiler, each of the four instruction costs, use of the proof of (3) as data, and the strict runtime inequality with the priority on ties. It found no further gap.

## Finite controls

Run `python3.12 -B experiments/proof-bounds/trace.py` from the repository root. The script uses only the standard library and this checkout. All steps are checked by [two substitutions](../experiments/regular-separation/probe.py), by indices and by fresh names. The independent transition function uses ordinary strings. Its first fixture limit omitted the empty test on the first stack. Moving a string of length m and reading the last symbol requires 2m+2 instructions before release.

The input keys show the two stacks with top on the left. Each halting row gives the instruction count before release, total β steps through release, decoding steps and result bit. The ten runs take 1,243 contractions through release. Twelve instructions of a loop add 210. At every pre-release step the script tests all redex positions, the final operand and all preceding spine operands. It also checks the actual configuration against the string machine at every instruction boundary. It does not implement the proof generator or infer divergence from the finite run.

Each answer decodes in 31 further steps. With U = λu t.Ω (u u t), the two outputs U U I and U U K unfold in two more steps to Ω applied to themselves. For separation, write R(t) = U U t. Every reduct has the following grammar at t = I,K, with a fresh variable allowed recursively for t.

    L(t) ::= R(t) | Ω (L(t)) | (λv.Ω (L(v))) t

Indeed the only internal contraction of U repeats Ω, and substituting t for v in L(v) gives L(t). Inductively every L(t) contains t at the displayed terminal position, with all other subterms independent of the choice or formed by the two wrappers. More explicitly L(I) contains a literal I and L(K) contains none, since U and Ω contain none and a wrapper binder has an application body. Confluence separates the answers. No infinite sequence of new fixed classes is inferred from distinct execution times on these inputs.

## Lean

Does the number of links in each direction alone suffice when passing from a zigzag to a join? The following stdin test in formal/ uses the pinned environment, one thread and the existing definitions of parallel rounds and diamond. The first draft accidentally made the outside variables parameters of Walk. Explicit constructor binders repaired it. Both printed dependencies are `propext` and `Quot.sound`. No formal library files changed. This checks only the direction budgets. The marks, machine, classification and arithmetic claims are ordinary arguments.

```lean
import FrontierResearch.Directed.Budget
namespace FrontierResearch.ProofLength
open T Directed.Budget
variable {A : Type} {m n p : T A} {a b : Nat}

theorem across (h : Rounds a m n) (k : Par m p) :
    ∃ q, Par n q ∧ Rounds a p q := by
  induction h generalizing p with
  | done => exact ⟨_,k,.done⟩
  | more f _ ih =>
    obtain ⟨_,r,s⟩ := f.diamond k
    obtain ⟨_,u,v⟩ := ih r
    exact ⟨_,u,.more s v⟩

inductive Walk : Nat → Nat → T A → T A → Prop where
  | zero {m : T A} : Walk 0 0 m m
  | fwd {m n p : T A} {a b : Nat} : Par m n → Walk a b n p → Walk (a+1) b m p
  | rev {m n p : T A} {a b : Nat} : Par n m → Walk a b n p → Walk a (b+1) m p

theorem both (h : Walk a b m n) :
    ∃ q, Rounds a m q ∧ Rounds b n q := by
  induction h with
  | zero => exact ⟨_,.done,.done⟩
  | fwd f _ ih =>
    obtain ⟨_,r,s⟩ := ih
    exact ⟨_,.more f r,s⟩
  | rev f _ ih =>
    obtain ⟨_,r,s⟩ := ih
    obtain ⟨_,u,v⟩ := across r f
    exact ⟨_,v,append s (.more u .done)⟩

#print axioms across
#print axioms both
end FrontierResearch.ProofLength
```
