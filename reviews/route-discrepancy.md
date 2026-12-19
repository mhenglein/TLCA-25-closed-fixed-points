# Review of the comparison on shifted displays

19 December 2026 · [Proof note](../notes/route-discrepancy.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7867748688) · Base `43210ce4ac5da6cfc595e8ccf8bf566084b2438e`.

## Lean test

Can comparing two eventual readings of one maximum expression force a discrepancy at an actual position, with the asserted sign and with exact equality on a zero reading? The following stdin test checks this for arbitrary nonempty expressions over site labels, binary maxima and successor. It also rejects the suggested bound by the second vector alone. The counterexample is to that abstract inference. It need not come from a closed fixedness proof. The actual reduction rule, the use of a common continuation, early descent and the class count are outside this check.

Use Lean 4.33.1, `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, one thread. From `formal/` run

```sh
awk '/^```lean$/ {yes=1; next} /^```$/ {yes=0} yes' ../reviews/route-discrepancy.md | lake env lean --stdin
```

The three printed declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. In `compareSite` use the P labels as a and the x labels as b. In `forward` for a shift use the a-arm labels first, because they are read **after** inserting the old choice. This order matters.

```lean
import Std
namespace RouteDiscrepancy
inductive Expr (α : Type) where
  | input (i : α)
  | join (e f : Expr α)
  | tick (e : Expr α)
variable {α : Type}
def eval (w : α → Nat) : Expr α → Nat
  | .input i => w i
  | .join e f => max (eval w e) (eval w f)
  | .tick e => eval w e + 1

theorem trace (a b : α → Nat) (e : Expr α) :
    ∃ i c, eval a e = a i + c ∧ b i + c ≤ eval b e := by
  induction e with
  | input i => exact ⟨i, 0, rfl, Nat.le_refl _⟩
  | tick e ih =>
    obtain ⟨i,c,h,k⟩ := ih
    exact ⟨i, c+1, by simp only [eval]; omega, by simp only [eval]; omega⟩
  | join e f he hf =>
    simp only [eval]
    by_cases h : eval a e ≥ eval a f
    · obtain ⟨i,c,hc,kc⟩ := he
      exact ⟨i,c,by omega,by omega⟩
    · obtain ⟨i,c,hc,kc⟩ := hf
      exact ⟨i,c,by omega,by omega⟩

theorem zeroSite (a b : α → Nat) (e : Expr α) (h : eval b e = 0) :
    ∃ i, b i = 0 ∧ a i = eval a e := by
  obtain ⟨i,c,m,n⟩ := trace a b e
  exact ⟨i, by omega, by omega⟩

theorem compareSite (a b : α → Nat) (e : Expr α)
    (t c H j τ : Nat) (m : t + (H + 3) ≤ τ)
    (p : τ + j + 1 ≤ eval a e) (x : eval b e ≤ t + c) :
    ∃ i, b i + H + 4 + j ≤ a i + c := by
  obtain ⟨i,s,r,v⟩ := trace a b e
  exact ⟨i, by omega⟩

theorem forward (a b : α → Nat) (C : Nat) (h : ∀ i, a i ≤ b i + C)
    (e : Expr α) : eval a e ≤ eval b e + C := by
  obtain ⟨i,c,m,n⟩ := trace a b e
  specialize h i
  omega

example : ¬ ∀ (a b : Unit → Nat) (e : Expr Unit),
    eval a e ≤ eval b e + b () := by
  intro h
  have hh := h (fun _ => 1) (fun _ => 0) (.input ())
  simp [eval] at hh

#print axioms zeroSite
#print axioms compareSite
#print axioms forward
end RouteDiscrepancy
```

## Ordinary proofs and review

I checked the hypotheses in [Meeting prefix](../notes/meeting-prefix.md), [Release balance](../notes/release-balance.md), [Terminal forks](../notes/terminal-forks.md), [Return across prints](../notes/return-across-prints.md), [Carried activations](../notes/carried-activations.md) and [Repeated residuals](../notes/repeated-residuals.md). The two uses of minimization are independent. The minimum of N+d controls the estimates through (7). The minimum eventual reading on raw prints controls (8)–(14). No common minimizing instruction is asserted.

Two independent readers examined different parts in two passes.

* The depth review checked placing the old entry by the prescribed number of fronts, then joining unselected entries on the merger hypothesis. It pointed out the improved bound with constant 3 when the P arm is built this way. A common extension exposing all the forward shifts can itself be large. I used inverse shifts in (4)–(6) to force the required choices from the exposed prefix. The subsequent review checked those strict thresholds and the raw origin condition on the actual squares in (7). An unrelated path exposing the same choices would not suffice for that origin.
* The height review caught my initial reversal of a and b on the forward shift, and checked the additional three units at the decoder. The correction led to the two different coefficients in (11). On the second pass it checked the inequalities through (14) including k=0, and the two labels of the stream entries. The root of an entire pair can change as it is substituted while its stored P stays untouched. The count in §5 tests the number of available sites, not the existence of an infinite sequence contributing to the selected reading.

For an independent check of the constants in (7), put i=k−m on the left and i=k+m on the right. The two excesses of display depth over i are bounded by d−k+mA and d−k+mB₀ respectively. A missing alternative gives a raw depth up to two more. A present one spends another choice and then the endpoint can add its size plus four. The latter sum gives the 3 in (7). The arbitrary P comparison incurs a further three since it only forces depth h−3 at that payload.

The open point is separation. A proof of the one-or-two upper bound alone cannot certify an example of two. The stream control includes a nondefault instruction without a negative check. Nothing in its calculation proves a merger in the original exhaustive schedule.
