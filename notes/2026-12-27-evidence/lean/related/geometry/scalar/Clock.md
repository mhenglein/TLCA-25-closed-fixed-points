# Clock.lean

Historical Lean input for related/geometry/scalar. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
/- Prepend Prices.lean and Alignment.lean. Compute the exact old
   input age at the first literal open layer, allowing development
   under the binder that has not yet received the decoder. -/
namespace FrontierResearch.GeometryPrices
open T Directed.Budget Directed.Delay FastestPoint.Development
open JoinCost.Zero OpenLabels.Fill Bohm Recurrence Factor
open OpenLabels.Wait (Zero)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {h k l n t i : Nat} {F X Y V W : Closed}

theorem devNormal {u : T A} (r : normal u = true) : dev u = u :=
  normalRigid r (all _)

theorem devChain (h : Nat) (u v : T A) :
    dev (chain h (u ·ₗ v)) = chain h (dev (u ·ₗ v)) := by
  induction h generalizing u v with
  | zero => rfl
  | succ h ih =>
    rw [chain,ih,chain]
    rfl

theorem plainChain (h : Nat) (u v : T A) :
    dev (chain h u ·ₗ v) = dev (chain h u) ·ₗ dev v ∨ h = 0 := by
  cases h with
  | zero => exact Or.inr rfl
  | succ h =>
    left
    rw [chain]
    induction h generalizing u with
    | zero => rfl
    | succ h ih =>
      have back : ∀ w : T A, absHead (chain h (w ·ₗ I)) = false := by
        intro w
        clear ih
        induction h generalizing w with
        | zero => rfl
        | succ h e => rw [chain]; exact e _
      have b := back (u ·ₗ I)
      rw [chain]
      cases e : chain h (u ·ₗ I ·ₗ I) <;> first | rfl | rw [e] at b; cases b

theorem devTick (h k : Nat) (X : Closed) :
    dev (pending (h+1) k X) = pending h k X := by
  unfold pending
  rw [dev, (plainChain (h+1) _ _).resolve_right (by omega),chain,devChain,
    devNormal (seedNormal k), devNormal (codeNormal X),suspend,dev]
  have z := devNormal (suspendNormal h (halfNormal k))
  rw [devRen,z,cancel]
  all_goals intro a e; cases e

theorem stripExact (h : Nat) (F : Closed) :
    power h (Tm F h) = P h F := by
  have aux : ∀ k, power k (pending k h F) = P h F := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [power,devTick,ih]
  exact aux h

def raw (F : Closed) : Closed :=
  Directed.Delay.code F ·ₗ J ·ₗ S ·ₗ K ·ₗ I

theorem renChain (h : Nat) (u : Closed) :
    ren some (chain h u) = chain h (ren some u) := by
  induction h generalizing u with
  | zero => rfl
  | succ h ih => rw [chain,ih,chain]; rfl

theorem beginLayer (h : Nat) (F : Closed) :
    power (h+2) (Tm F h) = raw F ·ₗ dev (Tm F h) := by
  rw [powerAdd,stripExact,power,power,power]
  unfold P
  rw [dev,devNormal (codeNormal F)]
  have l := devNormal (halfNormal h)
  rw [half,dev] at l
  rw [half,dev,devNormal (seedNormal h),T.lam.inj l]
  simp only [call,sub,up,plug,subChain]
  rw [dev,devNormal (codeNormal F)]
  simp only [dev,sub,raw,Tm,Directed.Delay.point,Directed.Delay.call,plug]
  have w : (chain h (ren some (seed h)) ·ₗ ren some (seed h)) =
      ren some (chain h (seed h) ·ₗ seed h) := by rw [ren,renChain]
  rw [w,devRen,cancel,devNormal (codeNormal F)]
  rfl
  all_goals intro a e; cases e

def core (F : Closed) : T Unit :=
  ren Empty.elim (raw F) ·ₗ var ()

def read (n : Nat) (F X : Closed) := sub (fun _ => X) (power n (core F))

theorem spelling (h n : Nat) (F : Closed) (z : Zero (Tm F h)) :
    power (h+2+n) (Tm F h) = read n F (power (1+n) (Tm F h)) := by
  rw [powerAdd,beginLayer,powerAdd,show power 1 (Tm F h) = dev (Tm F h) from rfl]
  have z' : Zero (dev (Tm F h)) := fun _ p => z _ (.step (all _) p)
  unfold read
  rw [← powered z']
  have c : sub (fun _ : Unit => dev (Tm F h)) (core F) = raw F ·ₗ dev (Tm F h) := by
    unfold core
    rw [sub,subRen]
    have w : (fun x : Empty => (fun _ : Unit => dev (Tm F h)) (Empty.elim x)) = var := by
      funext x; cases x
    rw [w,subId]
    rfl
  rw [c]

/- This is the one-layer consequence of the ordinary no-shift
   assumption on all proof loops at the repeated class. -/
def Cancel (F X Y : Closed) :=
  ∀ i j m n, Red (read i F (power m X)) (read j F (power n Y)) →
    ∃ b, Red (power (m+b) X) (power (n+b) Y)

theorem speed (z : Zero (Tm F h)) (w : Zero (Tm F k))
    (p : Chosen (Tm F h) (Tm F k) t l)
    (q : Cancel F (Tm F k) (Tm F h)) : h ≤ k := by
  let c := h+k+2
  have v := tailRed (complete.mp p.1) c
  rw [← powerAdd, ← powerAdd] at v
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show k+2 ≤ t+c from by dsimp [c]; omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show h+2 ≤ l+c from by dsimp [c]; omega)
  rw [hi,hj,spelling k i F w,spelling h j F z] at v
  obtain ⟨b,r⟩ := q _ _ _ _ v
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show t ≤ 1+i+b from by dsimp [c] at hi; omega)
  rw [ha] at r
  have := p.2 a _ (complete.mpr r)
  omega

#print axioms beginLayer
#print axioms spelling
#print axioms speed
end FrontierResearch.GeometryPrices

```
