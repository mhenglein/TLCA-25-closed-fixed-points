# Checks on prices at other wrappers

19 December 2026 · [Argument](../notes/sibling-prices.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7864129998) · Base `b11b4129172e2784bb8ea889451e95011d738c6f`.

## Review

Two independent readers checked the use of the earlier proof.

* The first checked the saving at the **actual** W from the first projection. The suffix arriving at that W is a residual of the path of price at most gₘ−Hᵢ. The second waves carry it inside the surviving wrapper. A wrapper first present in the second waves has no earlier work to add. Taking the minimum at a fixed stationary index allows the all-old case at each i to be bounded by [the common route inequality](../notes/repeated-residuals.md#two-paths).
* The second checked the normal controller, in particular the identity on the D of the new payload and the copies of the parameter supplied to both calls. A finished comparison need not have fired this particular identity, which is why the injection proof uses the class of that payload. For the free path of (4) actually fire it. The division of cases now fixes a single parameter before testing the second family.
* Both readers independently noted that the witnesses at m+1 are also eligible at m, since d →* p(d). This strengthens a finite set to a single approval per tag. The extension to **every** sufficiently late k uses nested projections with the same elementary groups, retaining empty groups and carrying the earlier payloads intact through additional exterior waves. It does not fix a wrapper across all m. For example, in the numerical implication below let W be natural numbers, allow only w=k at repetition k and let it fit just the indices j ≤ w. All the hypotheses can hold with one approval but no one w covers an infinite tail.
* The argument for all closed tags under a finite count uses the finite range theorem. The explicit injection under the price hypothesis needs no such theorem. The direct unrestricted approvals supply a check on why this sufficient price hypothesis fails. There is no separation argument for P here.

## Lean checks

Two questions are tested. Does the literal second controller have the two simultaneous outputs required in (4) with no hidden change to the datum, tags or generator positions? And do cofinally many indices witnessed among finitely many approvals, with the two monotonicity hypotheses, suffice to obtain the stated order of quantifiers?

Both passed under Lean 4.33.1, `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, one thread. From `formal/` with the pinned toolchain use

```sh
awk '/^```lean$/ {yes=1; next} /^```$/ {yes=0} yes' ../reviews/sibling-prices.md | lake env lean --stdin
```

`openCall` has only `propext` and `Quot.sound`. It uses arbitrary closed parameters for D, the tag, the generators, the numerals, datum and both final operands. The first two arguments of `frame` give the operators at the four exterior sites, either guarded or bare. This is a β-reduction check, without the price and normality claims. `persist` additionally uses `Classical.choice`. Index the finite approval set by numbers below b and use `fits i w m` for the saving inequality at the constant price. The proof that the semantic hypotheses actually hold, the route comparisons and the injection are ordinary mathematics.

```lean
import FrontierResearch.Directed.Delay
namespace FrontierResearch.SiblingCheck
open T Factor
local infixl:70 " ·ₗ " => T.app
variable {A B : Type}
def ltC (t : Closed) : T A := ren Empty.elim t
theorem cSub (t : Closed) (f : A → T B) : sub f (ltC t) = ltC t := by
  rw [ltC,subRen]
  have eq : (fun i : Empty => f (Empty.elim i)) =
      (fun i => var (Empty.elim i) : Empty → T B) := by funext i; cases i
  rw [eq,ltC,← subRen t Empty.elim var,subId]
theorem cSelf (t : Closed) : (ltC t : Closed) = t := by
  have eq : (Empty.elim : Empty → Option Empty) = some := by funext i; cases i
  rw [← cSub t (plug I)]
  unfold ltC
  rw [eq,cancel]

structure Params where
  tag : Closed
  f : Closed
  g : Closed
  t₀ : Closed
  t₁ : Closed
  D : Closed
variable (z : Params)

def shift (r : T A) := lam (var none ·ₗ I ·ₗ ren some r)
def frame (f' g' w x : T A) : T A :=
  let f : T (Option A) := ltC z.f
  let g : T (Option A) := ltC z.g
  let a : T (Option A) := var none
  let H := fun t => ren some f' ·ₗ f ·ₗ g ·ₗ a ·ₗ ltC t
  let G := fun t => ren some g' ·ₗ f ·ₗ g ·ₗ a ·ₗ ltC t
  lam (a ·ₗ ltC z.tag ·ₗ (H z.t₀ ·ₗ (a ·ₗ ren some w) ·ₗ
    (H z.t₁ ·ₗ (a ·ₗ ren some x) ·ₗ G z.t₁ ·ₗ G z.t₀)))

def work (y r v b h : T A) : T A :=
  frame z (v ·ₗ ltC z.f) (v ·ₗ ltC z.g)
    (v ·ₗ ltC z.D ·ₗ ltC z.D ·ₗ r ·ₗ v ·ₗ b)
    (y ·ₗ y ·ₗ shift r ·ₗ v ·ₗ b ·ₗ h)
def Z : Closed := lam (lam (lam (lam (lam
  (work z (var (some (some (some (some none))))) (var (some (some (some none))))
    (var (some (some none))) (var (some none)) (var none))))))
def run (r b h : Closed) := Z z ·ₗ Z z ·ₗ r ·ₗ I ·ₗ b ·ₗ h

theorem shiftSub (f : A → T B) (r : T A) :
    sub f (shift r) = shift (sub f r) := by
  simp only [shift,sub,up,subRen,renSub]
  rfl
theorem frameSub (q : A → T B) (f g w x : T A) :
    sub q (frame z f g w x) = frame z (sub q f) (sub q g) (sub q w) (sub q x) := by
  simp only [frame,sub,up,cSub,subRen,renSub]
theorem workSub (q : A → T B) (y r v b h : T A) :
    sub q (work z y r v b h) = work z (sub q y) (sub q r) (sub q v) (sub q b) (sub q h) := by
  simp only [work,frameSub,sub,shiftSub,cSub]

theorem liftSub (q : A → T B) (t : T A) :
    sub (up q) (ren some t) = ren some (sub q t) := by
  rw [subRen,renSub]
  rfl
theorem renVar (x : A) : ren some (var x) = var (some x) := rfl

theorem first (r b h : Closed) : Red (run z r b h) (work z (Z z) r I b h) := by
  apply Red.trans (.app (.app (.app (.app Generator.fire .refl) .refl) .refl) .refl)
  simp only [sub,up,plug,workSub,renVar]
  apply Red.trans (.app (.app (.app Generator.fire .refl) .refl) .refl)
  simp only [sub,up,plug,workSub,cancel,liftSub,renVar]
  apply Red.trans (.app (.app Generator.fire .refl) .refl)
  simp only [sub,up,plug,workSub,cancel,liftSub,renVar]
  apply Red.trans (.app Generator.fire .refl)
  simp only [sub,up,plug,workSub,cancel,liftSub]
  apply Red.trans Generator.fire
  simp only [sub,plug,workSub,cancel]
  exact .refl

theorem frameRed {f g w x f' g' w' x' : Closed}
    (p : Red f f') (q : Red g g') (a : Red w w') (b : Red x x') :
    Red (frame z f g w x) (frame z f' g' w' x') := by
  have liftR {u v : Closed} (c : Red u v) : Red (ren some u) (ren some v) :=
    Red.map (fun s => s.rename some) c
  have arg {u v : T (Option Empty)} (c : Red u v) (t : Closed) :
      Red (u ·ₗ ltC z.f ·ₗ ltC z.g ·ₗ var none ·ₗ ltC t)
          (v ·ₗ ltC z.f ·ₗ ltC z.g ·ₗ var none ·ₗ ltC t) :=
    .app (.app (.app (.app c .refl) .refl) .refl) .refl
  exact .lam (.app .refl (.app (.app (arg (liftR p) z.t₀) (.app .refl (liftR a)))
    (.app (.app (.app (arg (liftR p) z.t₁) (.app .refl (liftR b)))
      (arg (liftR q) z.t₁)) (arg (liftR q) z.t₀))))

theorem openCall (r b h : Closed) : Red (run z r b h)
    (frame z z.f z.g (z.D ·ₗ z.D ·ₗ r ·ₗ I ·ₗ b) (run z (shift r) b h)) := by
  apply Red.trans (first z r b h)
  simp only [work,cSelf]
  have iv (t : Closed) : Red (I ·ₗ t) t := Generator.fire
  exact frameRed z (iv z.f) (iv z.g)
    (.app (.app (.app (.app (iv z.D) .refl) .refl) .refl) .refl) .refl

#print axioms openCall
end FrontierResearch.SiblingCheck

namespace FrontierResearch.SiblingIndex
def Cofinal (P : Nat → Prop) := ∀ n, ∃ m, n ≤ m ∧ P m

theorem one (P : Nat → Nat → Prop) (b : Nat)
    (a : Cofinal (fun m => ∃ i, i < b ∧ P i m)) :
    ∃ i, i < b ∧ Cofinal (P i) := by
  induction b with
  | zero =>
    obtain ⟨_,_,_,d,_⟩ := a 0
    omega
  | succ b ih =>
    by_cases c : Cofinal (P b)
    · exact ⟨b,by omega,c⟩
    unfold Cofinal at c
    obtain ⟨v,h⟩ := Classical.not_forall.mp c
    have smaller : Cofinal (fun m => ∃ i, i < b ∧ P i m) := by
      intro n
      obtain ⟨m,le,i,lt,p⟩ := a (max v n)
      have neq : i ≠ b := by
        intro eq
        subst i
        exact h ⟨m,by omega,p⟩
      exact ⟨m,by omega,i,by omega,p⟩
    obtain ⟨i,d,k⟩ := ih smaller
    exact ⟨i,by omega,k⟩

theorem persist {W : Type} (appears : Nat → Nat → W → Prop)
    (fits : Nat → W → Nat → Prop) (b start : Nat)
    (lower : ∀ i w m j, start ≤ j → j ≤ m → fits i w m → fits i w j)
    (keep : ∀ i k w m, appears i k w → fits i w m → ∀ l, k ≤ l →
      ∃ v, appears i l v ∧ fits i v m)
    (many : Cofinal (fun m => ∃ i, i < b ∧ ∃ k w, appears i k w ∧ fits i w m)) :
    ∃ i, i < b ∧ ∀ n, ∃ k, ∀ l, k ≤ l →
      ∃ v, appears i l v ∧ ∀ j, start ≤ j → j ≤ n → fits i v j := by
  obtain ⟨i,h,c⟩ := one (fun i m => ∃ k w, appears i k w ∧ fits i w m) b many
  refine ⟨i,h,fun n => ?_⟩
  obtain ⟨m,le,k,w,p,q⟩ := c n
  refine ⟨k,fun l d => ?_⟩
  obtain ⟨v,r,s⟩ := keep i k w m p q l d
  exact ⟨v,r,fun j a t => lower i v m j a (Nat.le_trans t le) s⟩

#print axioms persist
end FrontierResearch.SiblingIndex
```
