# Review of the cell test

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7772776622) · [Argument](../notes/splitting-heads.md) · Base 5fa09c1

## What was checked

Independent attempts produced the two different failures of splitting in §1. The second is essential. A nonliftable solution at equal letters alone would have been consistent with the original plan.

* **Detecting the tail.** Check N only after checking the second half through the final u J. Otherwise that half may ignore N. Rejecting a naked redex continues the walk. A leading I applied to a valid terminal tests this. Weak head factorization uses actual open bodies. Being productive only after applying the second projection would be a weaker premise. Here comparison with arbitrarily many literal pairs supplies the open premise. The independent check of the general k test passed.
* **Bounding the search.** A separate reader checked both the one-cell argument and the general width. In (3) using just one copy of the word could force only one opening at k = m. The second comparison forces the other binder as well. On the shorter path the last m width units return onto the actual operand edge. Following a position inside a substituted term alone would be unsafe.
* **Period computation.** In an n-step H return a possible exceptional digit at i is equal to that at i+k modulo nL. When L does not divide k the latter is K. Conversely the orbit condition is necessary on every member. One member satisfying P is insufficient for a longer cycle. Arbitrary c.e. saturated P works for selecting fixed classes.
* **Choice of K.** One objection was that a closed program cannot normalize to a Boolean K on only some streams with identical Böhm trees. This assumes a normal K. Here [A105 §2](../notes/joint-images.md#2-one-exceptional-equivalence-class) and [A150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e409cc5a6861d102b3833dd1ca0cbbb24dc1e8ab/notes/exceptional-row.md) use the value of a one-block classifier. Its defining equality test is a β equation on nonnormal terms. The closed program never branches on the result. Representability of arbitrary computable operations on names is not assumed.
* **The obstruction.** The independent check of §6 covered capture in the letter, use of Ω and I, and the boundary L = m = 1. The lower bound works for any q. The selected classes can be distinguished as claimed but there are still infinitely many extra classes.

## Literal controls

Run `python3.12 -B experiments/splitting-heads/trace.py` and compare with [the saved counts](../results/splitting-heads/check.json). No extra packages. The [script](../experiments/splitting-heads/trace.py) uses de Bruijn contraction rechecked by independent named substitution for each of 1,236 steps. The 24 returns test L from 1 to 3, one and two iterations, and I and Ω separately for the digit program and the label. There are 204 width and depth checks, seven delayed calls, fourteen wrong operands and seven bounded register tests. Both operand tests run, with failures on each. A separate loop checks 2,289 uses of the modular shift. The script tests the root algorithm through supplied depths. It does not compute a global bound from a conversion proof, implement the universal c.e. classifier or check the entire separation proof.

## Does cutting at width one preserve all the other returns?

The following focused test passed in `formal/` via `lake env lean --stdin`, Lean 4.33.1. It uses the algebra of classes with the two-cell step. A denotes width one. Test the special policy of selecting at width one alone, by adding all larger widths to the prescribed set in the construction of §5. The Lean key hypothesis uses the original P at width one, and only concerns word returns with suffix d,K. The gate and prefix hypotheses are the results of §2 for width one. The test is conditional on these hypotheses. It does not formalize the syntactic decision, construction of q or the general L policy.

An early draft used the wrong type of existential and an invalid rewrite for rotation. The code below fixes both. The dependency report is `propext`, `Classical.choice`, `Quot.sound`.

```lean
import Std
variable {α : Type}
def run (f : α → α) : Nat → α → α
| 0, x => x
| n+1, x => f (run f n x)
theorem rotate (f : α → α) (n : Nat) (x : α) : run f n (f x) = f (run f n x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, ih, run]

variable (pair : α → α → α) (K : α) (q : α → α) (P A : α → Prop)
def row := fun x => pair (q x) (pair K x)
def refRow := row pair K (fun _ => K)
def Ret (x : α) := ∃ d, ∃ (w : List α), w.foldr pair (pair d (pair K x)) = x

theorem reaches (x : α) (n : Nat) :
    ∃ w : List α, run (row pair K q) n x = w.foldr pair x := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨w,h⟩ := ih
    refine ⟨q (run (row pair K q) n x) :: K :: w, ?_⟩
    rw [run, List.foldr_cons, List.foldr_cons, ← h]
    rfl

theorem restrictReturns
    (key : ∀ x, Ret pair K x → (q x = K ↔ P x ∨ ¬ A x))
    (keep : ∀ x, A (refRow pair K x) ↔ A x)
    (gate : ∀ x d (w : List α), w.foldr pair (pair d (pair K x)) = x →
        A x → d = K ∧ refRow pair K x = x)
    (n : Nat) (x : α) :
    run (row pair K q) (n+1) x = x ↔
    run (refRow pair K) (n+1) x = x ∧ (A x → P x) := by
  have split (u : α → α) (y : α) (h : run (row pair K u) (n+1) y = y) :
      Ret pair K y ∧ (A y → u y = K ∧ refRow pair K y = y) := by
    obtain ⟨w,hw⟩ := reaches pair K u (row pair K u y) n
    have e : w.foldr pair (pair (u y) (pair K y)) = y :=
      hw.symm.trans ((rotate _ _ _).trans h)
    exact ⟨⟨_,_,e⟩,gate _ _ _ e⟩
  constructor
  · intro h
    have good (y : α) (e : run (row pair K q) (n+1) y = y) : q y = K := by
      obtain ⟨r,b⟩ := split q y e
      by_cases a : A y
      · exact (b a).1
      · exact (key y r).2 (.inr a)
    have loop (i : Nat) : run (refRow pair K) i x = run (row pair K q) i x ∧
        run (row pair K q) (n+1) (run (row pair K q) i x) = run (row pair K q) i x := by
      induction i with
      | zero => exact ⟨rfl,h⟩
      | succ i ih =>
        constructor
        · rw [run, ih.1, run]
          exact congrArg (fun d => pair d (pair K _)) (good _ ih.2).symm
        · change run (row pair K q) (n+1) ((row pair K q) (run (row pair K q) i x)) = _
          rw [rotate, ih.2]
          rfl
    refine ⟨(loop (n+1)).1.trans h,fun a => ?_⟩
    exact ((key x (split q x h).1).1 (good x h)).elim id (fun e => (e a).elim)
  · rintro ⟨h,p⟩
    have loop (i : Nat) : run (row pair K q) i x = run (refRow pair K) i x ∧
        run (refRow pair K) (n+1) (run (refRow pair K) i x) = run (refRow pair K) i x ∧
        (A (run (refRow pair K) i x) → P (run (refRow pair K) i x)) := by
      induction i with
      | zero => exact ⟨rfl,h,p⟩
      | succ i ih =>
        let y := run (refRow pair K) i x
        have r := split (fun _ => K) y ih.2.1
        have e : q y = K := by
          apply (key y r.1).2
          by_cases a : A y
          · exact .inl (ih.2.2 a)
          · exact .inr a
        refine ⟨?_,?_,?_⟩
        · rw [run, ih.1, run]
          exact congrArg (fun d => pair d (pair K y)) e
        · change run (refRow pair K) (n+1) ((refRow pair K) (run (refRow pair K) i x)) = _
          rw [rotate, ih.2.1]
          rfl
        · intro a
          have b := (keep y).1 a
          change P (refRow pair K y)
          rw [(r.2 b).2]
          exact ih.2.2 b
    exact (loop (n+1)).1.trans h
#print axioms restrictReturns
```
