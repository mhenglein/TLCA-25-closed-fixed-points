# Prices.lean

Historical Lean input for related/geometry/scalar. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.JoinCost.Zero
import FrontierResearch.FastestPoint.Development

/- Test the forced costs under **arbitrary** changes of blue source.
   Given one optimal comparison, every B reducing to the same exposed
   delay at that cost satisfies both lower and upper estimates.
   No lift from a weak head projection is assumed for the price law.
   For comparison with A129 the Tick induction and substitution
   commutation lemmas are copied below, with source locations. -/
namespace FrontierResearch.GeometryPrices
open T Directed.Budget Directed.Delay FastestPoint.Development
open JoinCost.Zero
open OpenLabels.Wait (Zero)
open Factor (I absHead)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {F X Y V Z W m n t : Closed} {h k i j l : Nat}

/- JoinCost/Delay.lean lines 48-59 (Tick step). -/
theorem step (a : Tick m n) (w : m ≠ t) (d : Rounds i m t) :
    ∃ j, i = j+1 ∧ Rounds j n t := by
  induction i with
  | zero => cases d; exact (w rfl).elim
  | succ i ih =>
    cases d with
    | more r s =>
      rcases a.2 _ r with rfl|rfl
      · obtain ⟨j,e,u⟩ := ih s
        exact ⟨i,rfl,pad u (by omega)⟩
      · exact ⟨i,rfl,s⟩

/- JoinCost/Expose.lean lines 15-52. -/
theorem lift {s : A → T B} (a : ∀ x, absHead (s x) = false) :
    ∀ x, absHead (up s x) = false := by
  rintro (_|x)
  · rfl
  · rw [up]
    have p := a x
    cases e : s x <;> first | rfl | rw [e] at p; cases p

theorem upDev (s : A → T B) :
    (fun x => dev (up s x)) = up (fun x => dev (s x)) := by
    funext x
    cases x with
    | none => rfl
    | some x => rw [up,up,devRen]

theorem commute {s : A → T B} (a : ∀ x, absHead (s x) = false) (m : T A) :
    dev (sub s m) = sub (fun x => dev (s x)) (dev m) := by
  induction m generalizing B with
  | var => rfl
  | lam b ih =>
    rw [sub,dev,dev,sub,ih (lift a),upDev]
  | app u v l r =>
    cases u with
    | var x =>
      simp only [sub,dev]
      have p := a x
      cases e : s x with
      | var => simp only [dev,r a]
      | app => simp only [dev,r a]
      | lam => rw [e] at p; cases p
    | app =>
      have e := l a
      simp only [sub,dev] at e ⊢
      rw [e,r a]
    | lam =>
      have e := l a
      simp only [sub,dev] at e ⊢
      rw [contractSub,r a,T.lam.inj e]

def power : Nat → T A → T A
  | 0, u => u
  | r+1, u => power r (dev u)

theorem steps (k : Nat) (u : T A) : Rounds k u (power k u) := by
  induction k generalizing u with
  | zero => exact .done
  | succ k ih => exact .more (all _) (ih _)

theorem complete {u v : T A} : Compare i u v ↔ Red v (power i u) := by
  constructor
  · intro r
    induction i generalizing u with
    | zero =>
      obtain ⟨_,d,q⟩ := r
      cases d
      exact q
    | succ i ih =>
      obtain ⟨_,d,q⟩ := r
      cases d with
      | more a b => exact ih (Compare.left ⟨_,b,q⟩ (.step (finish a) .refl))
  · intro r
    exact ⟨_,steps _ _,r⟩

theorem powered {u : T A} (x : Zero X) (k : Nat) :
    power k (sub (fun _ => X) u) = sub (fun _ => power k X) (power k u) := by
  induction k generalizing X u with
  | zero => rfl
  | succ k ih =>
    have a : ∀ _ : A, absHead X = false := by
      intro _
      cases X with
      | var | app => rfl
      | lam => exact (x _ .refl).elim
    rw [power,commute a,ih (X := dev X) (fun _ d => x _ (.step (all _) d))]
    rfl

def P (h : Nat) (F : Closed) := half h ·ₗ seed h ·ₗ Directed.Delay.code F
def pending (h k : Nat) (F : Closed) :=
  chain h (suspend h (half k)) ·ₗ seed k ·ₗ Directed.Delay.code F

theorem toP (h k : Nat) (F : Closed) : Red (pending h k F) (P k F) :=
  .app (.app (strip h (half k)) .refl) .refl

theorem blocked (f : Genuine F) (x : Zero X) (h : Nat) : ¬ Red (F ·ₗ X) (P h F) := by
  apply exclude f x _ (clean (codeNormal F))
  apply combine (clean (halfNormal h)) (clean (seedNormal h))
  intro e
  exact e _ Generator.fire

/- Refine JoinCost.Delay.spent and shorter to a single forbidden reduct. -/
theorem spent (a : ¬ Red Y (P k F)) (d : Rounds i (pending h k F) t) (r : Red Y t) :
    ∃ j, i = j+h ∧ Rounds j (P k F) t := by
  induction h generalizing i with
  | zero => exact ⟨i,rfl,d⟩
  | succ h ih =>
    have w : pending (h+1) k F ≠ t := fun e => a ((e.symm ▸ r : Red Y _).trans (toP _ _ _))
    have v : Tick (pending (h+1) k F) (pending h k F) :=
      (((tick (suspendNormal h (halfNormal k))).spine h).arg (seedNormal k)).arg (codeNormal F)
    obtain ⟨j,e,s⟩ := step v w d
    obtain ⟨u,b,c⟩ := ih s
    exact ⟨u,by omega,c⟩

theorem shorter (a : ¬ Red Y (P h F)) (d : Compare i (Directed.Delay.point h F) Y) :
    ∃ j, i = j+h ∧ Compare j (F ·ₗ Directed.Delay.point h F) Y := by
  obtain ⟨_,l,r⟩ := d
  obtain ⟨j,w,t⟩ := spent (h := h) (k := h) a l r
  exact ⟨j,w,Compare.left ⟨_,t,r⟩ (restart h F)⟩

def Best (i : Nat) (X Y : Closed) :=
  Compare i X Y ∧ ∀ k, Compare k X Y → i ≤ k

theorem price (a : ¬ Red Z (P h F)) (b : Best l (F ·ₗ Directed.Delay.point h F) Z)
    (w : Compare l (Directed.Delay.point h F) W) :
    (∀ i, Compare i W Z → h ≤ i) ∧
    (l < h → Red W (P h F)) ∧ Compare (l-h) (F ·ₗ Directed.Delay.point h F) W := by
  constructor
  · intro i c
    obtain ⟨j,e,u⟩ := shorter a (w.right c)
    have := b.2 _ u
    omega
  · by_cases d : Red W (P h F)
    · exact ⟨fun _ => d,_,pad .done (Nat.zero_le _),d.trans (restart h F)⟩
    · obtain ⟨j,e,r⟩ := shorter d w
      exact ⟨by omega,by rwa [show l-h = j by omega]⟩

theorem uniform (a : ¬ Red Z (P h F)) (b : Best l (F ·ₗ Directed.Delay.point h F) Z)
    (x : Zero (Directed.Delay.point h F)) :
    Red Z (sub (fun _ => power l (Directed.Delay.point h F))
      (power l (Bohm.closedIn F ·ₗ var ()))) ∧
    (∀ W, Red W (power l (Directed.Delay.point h F)) →
       (∀ i, Compare i W Z → h ≤ i) ∧
       (l < h → Red W (P h F)) ∧ Compare (l-h) (F ·ₗ Directed.Delay.point h F) W) := by
  constructor
  · rw [← powered x]
    simp only [sub,Bohm.closedSub,Bohm.closedSelf]
    exact complete.mp b.1
  · exact fun _ d => price a b (complete.mpr d)

#print axioms price
#print axioms uniform
end FrontierResearch.GeometryPrices

```
