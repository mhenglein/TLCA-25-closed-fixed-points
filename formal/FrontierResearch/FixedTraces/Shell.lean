import FrontierResearch.FixedTraces.Stage
import FrontierResearch.FixedTraces.Put

/-! A finite shell around a literal stage.

    The open payloads `y` and `z` are kept over an arbitrary type.  The
    Boolean selects which payload occupies the first visible argument.
-/
namespace FrontierResearch.FixedTraces.Shell
open T
open FrontierResearch.FixedTraces.Stage
open FrontierResearch.FixedTraces.Put
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

variable {A B : Type}

def side (c : Stages.Data) (k : Nat) (flip : Bool)
    (y z : T A) : T (Option A) :=
  if flip then
    Stage.stage c k y (Stage.item c (k+1) z ·ₗ Stage.gAt c k)
  else
    Stage.stage c k z (Stage.item c (k+1) y ·ₗ Stage.gAt c k)

def shell (c : Stages.Data) (k : Nat) (flip : Bool)
    (y z : T A) : Nat → T (Option A)
  | 0 => side c k flip y z
  | n+1 =>
      Stage.stage c (k-(n+1)) (Stage.entry c (k-(n+1)))
        (shell c k flip y z n ·ₗ Stage.gAt c (k-(n+1)))

def K (c : Stages.Data) (k : Nat) (flip : Bool)
    (y z : T A) : T A := lam (shell c k flip y z k)

def L (c : Stages.Data) (y : T A) : T A := lam (Stage.item c 0 y)

def falseTower (c : Stages.Data) (j : Nat) (y : T A) : Nat → T (Option A)
  | 0 => Stage.item c j y
  | n+1 =>
      Stage.stage c j (Stage.entry c j)
        (falseTower c (j+1) y n ·ₗ Stage.gAt c j)

theorem falseTowerRed (c : Stages.Data) (j n : Nat) (y : T A) :
    Red (Stage.item c j y) (falseTower c j y n) := by
  induction n generalizing j with
  | zero => exact .refl
  | succ n ih =>
    change Red (Stage.item c j y)
      (Stage.stage c j (Stage.entry c j)
        (falseTower c (j+1) y n ·ₗ Stage.gAt c j))
    exact (Stage.advance c j y).trans
      (.app .refl ((ih (j+1)).app .refl))

theorem shellFalseAt (c : Stages.Data) (k n : Nat) (y : T A)
    (h : n ≤ k) :
    shell c k false y (Stage.entry c k) n =
      falseTower c (k-n) y (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Stage.stage c (k-(n+1)) (Stage.entry c (k-(n+1)))
      (shell c k false y (Stage.entry c k) n ·ₗ
        Stage.gAt c (k-(n+1))) = _
    rw [ih (Nat.le_trans (Nat.le_succ n) h)]
    change Stage.stage c (k-(n+1)) (Stage.entry c (k-(n+1)))
      (falseTower c (k-n) y (n+1) ·ₗ Stage.gAt c (k-(n+1))) = _
    simp only [falseTower]
    have hk : n+1 ≤ k := h
    have hp : 0 < k - n := Nat.sub_pos_of_lt
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hk)
    have hs : k - n = k - (n+1) + 1 := by
      rw [Nat.sub_succ]
      exact (Nat.succ_pred_eq_of_pos hp).symm
    rw [hs]

def trueTower (c : Stages.Data) (j : Nat) (y : T A) : Nat → T (Option A)
  | 0 => side c j true y (Stage.twice c j)
  | n+1 =>
      Stage.stage c j (Stage.entry c j)
        (trueTower c (j+1) y n ·ₗ Stage.gAt c j)

theorem trueBase (c : Stages.Data) (j : Nat) (y : T A) :
    Red (Stage.item c j y) (trueTower c j y 0) := by
  change Red (Stage.item c j y)
    (Stage.stage c j y
      (Stage.item c (j+1) (Stage.twice c j) ·ₗ Stage.gAt c j))
  have g : Red (Stage.gAt (A := A) c j)
      (Stage.item (A := A) c (j+1) (Stage.twice (A := A) c j) ·ₗ
        Stage.gAt (A := A) c j) := by
    exact ((Stages.left (Stage.reachG c) (Stage.wA (Stage.index c j))).trans
      (.step (Stage.finalG c j) .refl)).red
  exact .app .refl g

theorem trueTowerRed (c : Stages.Data) (j n : Nat) (y : T A) :
    Red (Stage.item c j y) (trueTower c j y n) := by
  induction n generalizing j with
  | zero => exact trueBase c j y
  | succ n ih =>
    change Red (Stage.item c j y)
      (Stage.stage c j (Stage.entry c j)
        (trueTower c (j+1) y n ·ₗ Stage.gAt c j))
    exact (Stage.advance c j y).trans
      (.app .refl ((ih (j+1)).app .refl))

theorem shellTrueAt (c : Stages.Data) (k n : Nat) (y : T A)
    (h : n ≤ k) :
    shell c k true y (Stage.twice c k) n =
      trueTower c (k-n) y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Stage.stage c (k-(n+1)) (Stage.entry c (k-(n+1)))
      (shell c k true y (Stage.twice c k) n ·ₗ
        Stage.gAt c (k-(n+1))) = _
    rw [ih (Nat.le_trans (Nat.le_succ n) h)]
    change Stage.stage c (k-(n+1)) (Stage.entry c (k-(n+1)))
      (trueTower c (k-n) y n ·ₗ Stage.gAt c (k-(n+1))) = _
    simp only [trueTower]
    have hk : n+1 ≤ k := h
    have hp : 0 < k - n := Nat.sub_pos_of_lt
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hk)
    have hs : k - n = k - (n+1) + 1 := by
      rw [Nat.sub_succ]
      exact (Nat.succ_pred_eq_of_pos hp).symm
    rw [hs]

theorem supply (c : Stages.Data) (k : Nat) (flip : Bool) (y : T A) :
    Red (L c y) (K c k flip y
      (if flip then Stage.twice c k else Stage.entry c k)) := by
  cases flip with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, L, K]
    rw [shellFalseAt c k k y (Nat.le_refl _)]
    simpa [Nat.sub_self] using (falseTowerRed c 0 (k+1) y).lam
  | true =>
    simp only [↓reduceIte, L, K]
    rw [shellTrueAt c k k y (Nat.le_refl _)]
    simpa [Nat.sub_self] using (trueTowerRed c 0 k y).lam

theorem liftClosedSub (m : Closed) (s : A → T B) :
    sub s (Stage.liftClosed (A := A) m) = Stage.liftClosed (A := B) m := by
  simpa [Stage.liftClosed, Bohm.closedIn] using (Bohm.closedSub (A := A) m s)

theorem wASub (m : T A) (s : A → T B) :
    sub (up s) (Stage.wA m) = Stage.wA (sub s m) := by
  exact BohmSeed.shift s m

theorem indexSub (c : Stages.Data) (k : Nat) (s : A → T B) :
    sub s (Stage.index (A := A) c k) = Stage.index (A := B) c k := by
  induction k with
  | zero => exact liftClosedSub c.t s
  | succ k ih =>
    simp only [Stage.index, sub]
    rw [liftClosedSub, ih]

theorem entrySub (c : Stages.Data) (k : Nat) (s : A → T B) :
    sub s (Stage.entry (A := A) c k) = Stage.entry (A := B) c k := by
  simp only [Stage.entry, sub]
  rw [liftClosedSub, indexSub]

theorem twiceSub (c : Stages.Data) (k : Nat) (s : A → T B) :
    sub s (Stage.twice (A := A) c k) = Stage.twice (A := B) c k := by
  simp only [Stage.twice, sub]
  rw [liftClosedSub, liftClosedSub, indexSub]

theorem fstAuxSub (c : Stages.Data) (s : A → T B) :
    sub (up s) (Stage.fstAux (A := A) c) = Stage.fstAux (A := B) c := by
  simp only [Stage.fstAux, Stage.free, Stage.wA, Stages.auxA, Stages.a3Sub,
    Stages.w, sub, BohmSeed.shift, up, ren]
  rw [liftClosedSub, liftClosedSub]

theorem sndAuxSub (c : Stages.Data) (s : A → T B) :
    sub (up s) (Stage.sndAux (A := A) c) = Stage.sndAux (A := B) c := by
  simp only [Stage.sndAux, Stage.free, Stage.wA, Stages.auxB, Stages.b2Sub,
    Stages.w, sub, BohmSeed.shift, up, ren]
  rw [liftClosedSub, liftClosedSub, liftClosedSub]

theorem fixFSub {X Y : Type} (ρ : X → T Y) (a g : T X) :
    sub ρ (Stages.fixF a g) = Stages.fixF (sub ρ a) (sub ρ g) := by
  simp only [Stages.fixF, Stages.Y, Stages.D, sub, Stages.w,
    BohmSeed.shift, up]
  rfl

theorem fixGSub {X Y : Type} (ρ : X → T Y) (a b : T X) :
    sub ρ (Stages.fixG a b) = Stages.fixG (sub ρ a) (sub ρ b) := by
  simp only [Stages.fixG, fixFSub, Stages.Y, Stages.D, sub, Stages.w,
    BohmSeed.shift, up]
  rfl

theorem GSub (c : Stages.Data) (s : A → T B) :
    sub (up s) (Stage.G (A := A) c) = Stage.G (A := B) c := by
  unfold Stage.G
  rw [fixGSub, fstAuxSub, sndAuxSub]

theorem FSub (c : Stages.Data) (s : A → T B) :
    sub (up s) (Stage.F (A := A) c) = Stage.F (A := B) c := by
  unfold Stage.F
  rw [fixFSub, fstAuxSub, GSub]

theorem gAtSub (c : Stages.Data) (k : Nat) (s : A → T B) :
    sub (up s) (Stage.gAt (A := A) c k) = Stage.gAt (A := B) c k := by
  simp only [Stage.gAt, sub]
  rw [GSub, wASub, indexSub]

theorem fAtSub (c : Stages.Data) (k : Nat) (s : A → T B) :
    sub (up s) (Stage.fAt (A := A) c k) = Stage.fAt (A := B) c k := by
  simp only [Stage.fAt, sub]
  rw [FSub, wASub, indexSub]

theorem opSub (c : Stages.Data) (k : Nat) (y : T A) (s : A → T B) :
    sub (up s) (Stage.op (A := A) c k y) =
      Stage.op (A := B) c k (sub s y) := by
  simp only [Stage.op, Stage.free, sub, up]
  rw [fAtSub, wASub]

theorem stageSub (c : Stages.Data) (k : Nat) (y : T A)
    (r : T (Option A)) (s : A → T B) :
    sub (up s) (Stage.stage (A := A) c k y r) =
      Stage.stage (A := B) c k (sub s y) (sub (up s) r) := by
  simp only [Stage.stage, sub]
  rw [opSub]

theorem itemSub (c : Stages.Data) (k : Nat) (y : T A) (s : A → T B) :
    sub (up s) (Stage.item (A := A) c k y) =
      Stage.item (A := B) c k (sub s y) := by
  simp only [Stage.item]
  rw [stageSub, gAtSub]

theorem sideSub (c : Stages.Data) (k : Nat) (flip : Bool)
    (y z : T A) (s : A → T B) :
    sub (up s) (side (A := A) c k flip y z) =
      side (A := B) c k flip (sub s y) (sub s z) := by
  cases flip <;> simp only [side, Bool.false_eq_true, ↓reduceIte]
  · rw [stageSub]
    simp only [sub]
    rw [itemSub, gAtSub]
  · rw [stageSub]
    simp only [sub]
    rw [itemSub, gAtSub]

theorem shellSubAux (c : Stages.Data) (k : Nat) (flip : Bool)
    (y z : T A) (s : A → T B) (n : Nat) :
    sub (up s) (shell (A := A) c k flip y z n) =
      shell (A := B) c k flip (sub s y) (sub s z) n := by
  induction n with
  | zero => exact sideSub c k flip y z s
  | succ n ih =>
    change sub (up s)
      (Stage.stage c (k-(n+1)) (Stage.entry c (k-(n+1)))
        (shell c k flip y z n ·ₗ Stage.gAt c (k-(n+1)))) = _
    rw [stageSub, entrySub]
    simp only [shell]
    simp only [sub]
    rw [ih, gAtSub]

theorem subK (c : Stages.Data) (k : Nat) (flip : Bool)
    (y z : T A) (s : A → T B) :
    sub s (K (A := A) c k flip y z) =
      K (A := B) c k flip (sub s y) (sub s z) := by
  simp only [K, sub]
  rw [shellSubAux]

theorem outL (c : Stages.Data) (y : T A) :
    Put.out (lam (Stages.body c)) y = L c y := by
  have h (x : Closed) : Stage.liftClosed (A := Empty) x = x :=
    Bohm.closedSelf x
  have a : Stage.fAt (A := Empty) c 0 = Stages.fAt c 0 := by
    simp only [Stage.fAt, Stage.F, Stage.fstAux, Stage.G, Stage.sndAux,
      Stage.index, h]
    rfl
  have b : Stage.gAt (A := Empty) c 0 = Stages.gAt c 0 := by
    simp only [Stage.gAt, Stage.G, Stage.fstAux, Stage.sndAux, Stage.index,
      h]
    rfl
  have e : (fun x : Option Empty => up (Put.arg y) (Option.map some x)) =
      up (Empty.elim : Empty → T A) := by
    funext x
    cases x with
    | none => rfl
    | some x => cases x
  simp only [Put.out, Stages.body, sub, subRen, e, ← a, ← b, fAtSub, gAtSub]
  rfl

end FrontierResearch.FixedTraces.Shell
