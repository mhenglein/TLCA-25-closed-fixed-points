# Review of the finite observation proof

16 December 2026 · [Argument](../notes/period-roots.md) · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7765626510)

Base 35fc2a5dc881652f784ea81eae800623fb695de9. Read as an ordinary proof of a restriction on symbolic encoders. The general counting question stays open.

## Adversarial checks

* An independent reader checked the higher-order substitutions, terminal sites and the period argument twice, including the written proof. The first draft compared arbitrary aligned Böhm trees too broadly. The example a I versus (f a) I has different heads and arities. The corrected §2 restricts agreement to successful word computations. An applied block fails immediately at a rigid head for either spelling.
* A head f without a child can obtain an operand externally. Removing such an f as part of a terminal chain would be an error. The prefix in §3 tracks children in the input before any local substitutions. With repeated visits, a local binder may be used with entirely different arguments, but a terminal block is always rigid and can be used only at the end.
* An uninspected child can depend on any enclosing binder. Omitting its arguments in the template would invalidate the refill. The open reader law supplies success on G W **before** the refill. Nothing needs to normalize under an omitted child.
* The history example refutes the shortcut from observing rotations to recoloring a finite reduct to get a periodic point. The cyclic equation on all omitted children avoids that shortcut. It gives a genuine β join in the example. Comparing projections alone is used only for inequivalence.
* Each power Fᵘ cancels on periodic inputs, even with unknown and different periods. No claim that it cancels on arbitrary inputs is needed. The last edge of each cycle accounts for one f. Multiple orbits with the same size in the product are separated by their entire tuples.

## Closed controls

Run from this checkout with Python 3.12.4, no packages, seeds or search cutoff.

```sh
python3.12 experiments/period-roots/trace.py | diff - results/period-roots/check.json
shasum -a 256 experiments/{fixed-descent/control,regular-separation/probe,period-roots/trace}.py results/period-roots/check.json
```

The [script](../experiments/period-roots/trace.py) tests the open reader equation with distinct free f and z for lengths 1 through 5. Then take F = I and entries K and Ω. They are distinct since K is normal and the only contraction of Ω returns Ω. The [output](../results/period-roots/check.json) records 958 contractions replayed both on indices and via fresh names. All four pairs of independent colors on the two history halves are checked. Six whole states return after 1, 2, 3, 4, 2 and 5 updates respectively, including an alternating 4-tuple with period 2. Each computed state after a complete cycle must literally match the initial state after one contraction in the history. At every positive earlier phase a projection reduces to the opposite value from the initial one. These are finite tests.

```text
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  control.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  probe.py
8dc51caf67b8b99549adbb4b664d1039aa3b5109a6dd05e3d414e17e35de29aa  trace.py
4b1e5ff160bd64441d407f7573307d0b3b2aa667069d8f740e0444d425e613bf  check.json
```

## Focused Lean check

Does closing just the d-step hidden update suffice, without any per-step fixed-state assumption? Take X to consist of the periodic tuples, H of hidden values and Z of output classes. The following stdin test in `formal/` with `LEAN_NUM_THREADS=1 lake env lean --stdin` on Lean 4.33.1 succeeded. The output was `'orbit' does not depend on any axioms`. It checks the iteration and absence of premature returns under the step, separation, return and hidden-closure hypotheses. It assumes those hypotheses. The λ-calculus argument producing them, in particular the finite observation in §§2–3, has no formal verification here.

```lean
import Std
def it {A : Type} (g : A → A) (x : A) : Nat → A
  | 0 => x
  | n+1 => g (it g x n)

variable {X H Z : Type}
def hidden (T : X → X) (U : X → H → H) (x : X) (h : H) : Nat → H
  | 0 => h
  | n+1 => U (it T x n) (hidden T U x h n)

theorem orbit (T : X → X) (U : X → H → H) (W : X → H → Z) (G : Z → Z)
    (step : ∀ x h, G (W x h) = W (T x) (U x h))
    (read : ∀ x h y k, W x h = W y k → x = y)
    (x : X) (d : Nat) (ret : it T x d = x)
    (close : ∃ h, hidden T U x h d = h) :
    ∃ h, it G (W x h) d = W x h ∧
      ∀ n, it G (W x h) n = W x h → it T x n = x := by
  obtain ⟨h, hh⟩ := close
  have eq (n) : it G (W x h) n = W (it T x n) (hidden T U x h n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [it, ih, step]; rfl
  refine ⟨h, ?_, ?_⟩
  · rw [eq, ret, hh]
  · intro n hn
    rw [eq] at hn
    exact read _ _ _ _ hn
#print axioms orbit
```
