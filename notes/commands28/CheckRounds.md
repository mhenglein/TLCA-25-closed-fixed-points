# Iterations on a general carrier · Lean input

28 December 2026 · [Reproduction](row-replay.md)

An independent check of the recursion used in [Rounds](Rounds.md).

SHA-256 `6d162da9c251e761deeea2f3c0d55c97b37f9bdf92710222bc934e8ae7ea9911`

```lean
import Std

/-
Question: the wrapper N_p in the hostile comment does have the advertised
diagonal and row behaviour.  This file checks that algebra separately from
the observer-membership question.
-/

def Diag (V : α → α → α) : α → α := fun x => V x x

def RowIter (V : α → α → α) (a : α) : Nat → α → α
  | 0, x => x
  | n + 1, x => V a (RowIter V a n x)

def N (V : α → α → α) : Nat → α → α → α
  | 0, _x, y => y
  | n + 1, x, y => V (N V n x x) (N V n x y)

def Iter (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (Iter f n x)

theorem n_diag (V : α → α → α) : ∀ n x, N V n x x = Iter (Diag V) n x
  | 0, x => rfl
  | n + 1, x => by
      simp [N, Iter, Diag, n_diag V n x]

theorem n_anchor (V : α → α → α) (a : α) (ha : Diag V a = a) :
    ∀ n, N V n a a = a
  | 0 => rfl
  | n + 1 => by
      rw [N, n_anchor V a ha n]
      exact ha

theorem n_row (V : α → α → α) (a b : α) (ha : Diag V a = a) :
    ∀ n, N V n a b = RowIter V a n b
  | 0 => rfl
  | n + 1 => by
      rw [N, n_anchor V a ha n, n_row V a b ha n]
      rfl

theorem n_returns_periodic_row (V : α → α → α) (a b : α) (p : Nat)
    (ha : Diag V a = a)
    (hp : RowIter V a p b = b) : N V p a b = b := by
  rw [n_row V a b ha p, hp]
```
