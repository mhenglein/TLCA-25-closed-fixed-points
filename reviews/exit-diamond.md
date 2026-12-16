# Review of the exit interval decision

16 December 2026 · [Argument](../notes/exit-diamond.md) · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7768311365) · base a931951400ac5e0a1fd8f9f7e23abad9ee36c286

## Falsification and independent checks

The initial strategy tried to remove one common contraction from the two supplied paths. It is important to follow the **selected dynamic use** of a binder. Two paths can both consume the same long interval yet one of them can need a separate intact copy of the redex. The interval proof keeps the original paths and projects *other* reducts to the canonical normal-order sequence.

Two independent reviews checked the induction on the first weak head redex and the deletion rule with the saved allocating push. The key checks were an entry into an operand with nonempty stack, a binding used repeatedly under later binders, reduction inside an argument before its binder fires and the possible absence of a hole. A surviving right edge retains its old allocating push, including the counter on entry through that particular use. The spine redex cannot be copied before it is contracted. The several-letter version uses the same selected hole, even when its contents have distinct lengths on the two arms.

An independent challenge supplied the following family. Put K = λa b.a and I = λa.a. Use literal insertion, with h ≥ 2.

    E₀ = (λv.fʰ v) x           E = E₀[f x/x]
    H(y) = K y (K I E₀)         C(y) = (λw.K (f w) (K I w)) y
    p = C(C(H(E)))              U = C(H(fʰ⁺¹ x)).

The first arm opens the outer C to f(C(H(E))) and contracts E. The second opens the inner C to K (f(H(E))) (K I (H(E))) while preserving the outer C. In the first argument reduce H(E) to fʰ⁺¹ x. In the other reduce it to literal E. This gives U[f x/x]. The selected initial edge for E has length h. Its copy left in the dummy of the second arm shows the issue with demanding a common first step at E. The result has h+3 outputs. The interval bound uses U instead.

## Replay

From the checkout run

    python3.12 -B experiments/exit-diamond/trace.py | diff - results/exit-diamond/check.json

The [source](../experiments/exit-diamond/trace.py) uses the earlier de Bruijn engine checking each contraction against a named implementation. The closure machine records position and interval ancestry on the operand closure. An independent normal-order run with different names at the original x sites checks its final choice. The bounded graphs test one-step refinement including zero widths and inclusion of **every** observed interval in the family from the canonical path. Normalization of each fixture is required within the given fuel. They include erased Ω, repeated invocations, pending arguments, nested substitutions, and already exposed f heads.

* [Output](../results/exit-diamond/check.json) covers 78 graphs with 4,529 nodes counted across cases, 11,229 graph edges including 4,101 below a binder, 5,406 interval pairs and 33,000 contractions including the independent runs.
* The two-path family above passed for h from 2 to 19. The sharp controls cover shifts 1 through 4 and lengths 1 through 6. The initial expected length in the two-path control missed an outer f, and a separate selection fixture returned I due to reversed arguments to K. Both expectations were checked against the actual reductions and repaired.
* A third review checked the finished proof, the §36 dependency and the test source. It suggested making the two endpoint orientations explicit in §4. The trace does not implement theory alignment or the printer.
* The abstract queue from [delayed openings](../notes/delayed-openings.md) lacks the allocating-push relation. Its arbitrary terminal computations are not β witnesses in this test. The old guard test still holds. An edge out of a literal f is always of width one, whereas the present test constrains every edge on the selected path in the common skeleton.

## Lean question

Does the induction on a canonical path need a choice of a single common endpoint for the compared arms? No. In the following abstract check R is the reduct relation and I interval membership. The step assumption asks about each interval separately. Refinement and the step assumption are ordinary β arguments in the note. The check does not formalize the machine simulation or any printer.

Lean 4.33.1 via stdin in formal with one thread. The induction used no axioms. The shift arithmetic used propext, Classical.choice and Quot.sound, and the sum bound used propext and Quot.sound.

```lean
import Init
structure Span where
  lo : Nat
  hi : Nat

def Cross (u v : Span) : Prop :=
  u.lo < v.lo ∧ v.lo < u.hi ∧ u.hi < v.hi

variable {T : Type} (R : T → T → Prop) (I : T → Span → Prop)
inductive Run : T → Prop where
  | stop (p : T) (only : ∀ q i, R p q → I q i → I p i) : Run p
  | step (p p' : T) (lift : ∀ q i, R p q → I q i →
      I p i ∨ ∃ q', R p' q' ∧ I q' i) (tail : Run p') : Run p

theorem noCross
    (refine : ∀ p q i j, R p q → I p i → I q j →
      ¬Cross i j ∧ ¬Cross j i)
    {p : T} (steps : Run R I p) :
    ∀ u v i j, R p u → R p v → I u i → I v j → ¬Cross i j := by
  induction steps with
  | stop p only =>
    intro u v i j hu hv hi hj
    exact (refine _ _ _ _ hv (only _ _ hu hi) hj).1
  | step p p' lift _ ih =>
    intro u v i j hu hv hi hj
    rcases lift u i hu hi with hp | ⟨u', hu', hi'⟩
    · exact (refine _ _ _ _ hv hp hj).1
    rcases lift v j hv hj with hp | ⟨v', hv', hj'⟩
    · exact (refine _ _ _ _ hu hp hi).2
    exact ih _ _ _ _ hu' hv' hi' hj'

theorem shiftBound (a b d : Nat) (hd : 0 < d)
    (h : ¬Cross ⟨a,b⟩ ⟨a+d,b+d⟩) : b ≤ a+d := by
  simp [Cross] at h
  omega

theorem sumBound (w : List Nat) (d : Nat)
    (h : ∀ v ∈ w, v ≤ d) : w.sum ≤ w.length*d := by
  induction w with
  | nil => simp
  | cons u w ih =>
    have a := h u (by simp)
    have b := ih (fun v hv => h v (by simp [hv]))
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

#print axioms noCross
#print axioms shiftBound
#print axioms sumBound
```
