# Review of moving the cut

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7738925403) · [Proof](../notes/moving-cut.md) · [Checks](../experiments/moving-cut/trace.py) · [Output](../results/moving-cut/trace.json)

## Tests and order of argument

The question was whether a transfer from a rotated operator necessarily selects the same class, or supplies enough values to obstruct finite count. The full fixed sets correspond by elementary composition. A constant has only one fixed class. With the identity there is already an obstruction to a general sliding identity. For example take A = λs.s I and B = λx u.x, so A ∘ B is the identity openly. For the choice with body Y(f) = (λx.f(x x))(λx.f(x x)), Y(I) equals Ω. A(Y(B ∘ A)) equals D D I for D = λx u.x x I. Its only reducts are D D I and (λu.D D I) I, by inspection since D is normal. Neither is Ω. The separation below instead uses the literal list, where all choices in the original direction agree.

* On an open cut a simultaneous substitution suffices for preservation of rates. The same proof fails for equality only on closed arguments. We tested the weaker hypothesis on the literal classifier, first asking for equality of rates. Only the lower bound is proved there. That bound already excludes every finite list even with unrelated cuts.
* The case of all choices with fixed cut changes the answer. The [stage family](../notes/exceptional-feedback.md#5-separation-with-nonnormal-recursive-programs) has an open choice presentation at the rotated operator. The exact cost p follows by allowing the two halves to reduce independently and keeping the tag application pending during the upper bound. The earlier [delay pitfall](../notes/regular-separation.md#why-a-delay-in-the-spelling-need-not-pay-for-the-next-comparison) would be to return reduced halves to a preferred syntax without paying.
* Independently testing a general exclusion on the other family gave the argument of §4 for the specified outside factor. The distinction between the two controllers is needed. Only the controller with normal code excludes divergent subterms everywhere outside the tag before the charge. The first prefix in §4 ends at a variable and its argument prefix ends at a bare variable. A proof that simply replaced yᵢ(g) throughout by its unfolded value would not preserve the right-side endpoint. The delayed substitution in the proof inserts each demanded prefix separately.
* Independent review checked the controller invariant, the uses of Ω and exact head factorization, the edit argument and the delayed substitution. In §5 take the presentation with the actual a x **before** starting the quantitative comparison. The template of Exceptional feedback §3 would first have a redex (λv.v x) a if substituted literally. One cannot silently charge this contraction on the right. The extension of the position comparison from closed zeros to inert terms open in a uses that a is fixed throughout, including at the off-path head test.
* A separate final read of the proofs checked that §4 still works with divergent tags, that the observation name stays free in §5 and that the additive constant in §6 may depend on the cut. No material gap was found. Only the first change in a chain is allowed merely pointwise.
* The unrestricted intertwining proposal fails even with an injection by §6. The free equation at one step gives no uniform bound on the iterated cost. We found no argument for all productive programs when both factors can be arbitrary. These conclusions concern infinite rows, with a necessary collapse test at a finite row. Q001 is open.

## Computation

Run `python3.12 -B experiments/moving-cut/trace.py`. The standard-library script uses [the stage syntax](../experiments/exceptional-feedback/trace.py), [path checks](../experiments/regular-separation/probe.py) and [two substitution methods](../experiments/fixed-descent/control.py). Each parallel round checks every indicated redex on the source before contracting inside first.

The first attempted comparison of A(B z) to C z selected the whole payload as a redex. At this stop the operator B z must itself contract before the payload can fire. The corrected head paths passed. With p = 1,2,4,8 and tags K and I Ω, the open choice, change of operator, transfer and nested schedules matched. The cost columns after p use k = 1,2,4 for the kp+2 schedule. The six edit controls followed the original payload through two full blocks, checking the neighboring payloads separately. There were 588 checked contractions in 524 rounds. These tests use concrete syntax with a small list. They do not test the self-referential list semantics, lower bounds or arbitrary rates. Small p is used for syntax only.

## Lean stdin

Does the one-step estimate suffice with a different tail at every depth, and with a fixed additive cost for the transfer? The following test uses an arbitrary class L of left representatives and an arbitrary comparison relation. The first version tried a tactic unavailable in this import. The final version used cases. The pinned single-thread stdin check in formal/ reported only `propext` and `Quot.sound` for each theorem. This checks the induction and arithmetic conditional on the comparison hypotheses. It does not formalize the β proofs.

```lean
import Std
namespace Cut
variable {α : Type}
def iter (u : α → α) (x : α) : Nat → α
  | 0 => x
  | n+1 => u (iter u x n)

variable {p : Nat} {L : α → Prop} {u : α → α}
variable {cmp : α → α → Nat → Prop}
theorem strip (one : ∀ x y i, L x → cmp x (u y) i →
      ∃ z j, L z ∧ cmp z y j ∧ p + j ≤ i)
    (x y : α) (i n : Nat) (h : L x) (c : cmp x (iter u y n) i) :
    n * p ≤ i := by
  induction n generalizing x i with
  | zero => simp
  | succ n ih =>
    obtain ⟨z,j,hz,cj,b⟩ := one x (iter u y n) i h c
    have prev := ih z j hz cj
    rw [Nat.succ_mul]
    omega

theorem portfolio {x : α} {k r b : Nat} (h : L x)
    (one : ∀ x y i, L x → cmp x (u y) i →
      ∃ z j, L z ∧ cmp z y j ∧ p + j ≤ i)
    (hit : ∀ n : Nat, ∃ y, cmp x (iter u y (n*k)) (b+n*r)) :
    k*p ≤ r := by
  obtain ⟨y,c⟩ := hit (b+1)
  have upper := strip one x y _ _ h c
  rw [Nat.mul_assoc] at upper
  by_cases hle : k*p ≤ r
  · exact hle
  have low := Nat.mul_le_mul_left (b+1) (show r+1 ≤ k*p by omega)
  rw [Nat.mul_add, Nat.mul_one] at low
  omega

#print axioms strip
#print axioms portfolio
end Cut
```
