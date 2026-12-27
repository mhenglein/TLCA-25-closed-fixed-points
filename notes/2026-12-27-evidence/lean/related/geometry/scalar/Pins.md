# Pins.lean

Historical Lean input for related/geometry/scalar. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Links
/- At one opened level of the actual list with trivial paired prints,
can two root visits with a non-default front input have equal saved
operands? Only weak head positions are numbered here. Projections of
infinite machine walks and normalizing the auxiliary operators of the
example are ordinary arguments. No count theorem is assumed. -/
namespace Geometry.Pins
open FrontierResearch FrontierResearch.T FrontierResearch.Stages
open FrontierResearch.Recurrence FrontierResearch.WeakHead
local infixl:70 " ◇ " => T.app
set_option autoImplicit false
variable {c : Data} {x y : Closed} {i j k : Nat} {u v t : Body}

def Balanced (c : Data) := ∀ n, Beta (entry c n) (twice c n)

noncomputable def weights (h : Balanced c) (limit : Nat) (val : Closed → Int)
    (respect : ∀ {x y}, Beta x y → val x = val y) : Links.Weights c where
  limit := limit
  ok _ := True
  val := val
  pair k := respect (h k).symm
  first _ := trivial
  second _ := trivial
  agree _ _ p q _ := respect (churchRosser.mpr ⟨_,p,q⟩)

theorem one (h : Balanced c) (e : Beta (item c k x) (item c k y)) : Beta x y := by
  classical
  obtain ⟨z,p,q⟩ := churchRosser.mp e
  let val (a : Closed) : Int := if Beta x a then 1 else 0
  have respect : ∀ {a b}, Beta a b → val a = val b := by
    intro a b d
    have r : Beta x a ↔ Beta x b := ⟨fun u => u.trans d,fun u => u.trans d.symm⟩
    simp only [val,r]
  let w := weights h (nodes z + 1) val respect
  have d : val x + 0 = val y + 0 :=
    (Links.compare w z (Nat.lt_succ_self _)).1 trivial trivial .nil .nil p q
  by_cases a : Beta x y
  · exact a
  · simp [val,a,Beta.refl] at d

def both (c : Data) (k : Nat) (x y : Closed) :=
  stage c k x (item c (k+1) y ◇ gAt c k)

theorem outside (h : Balanced c) (d : ¬ Beta x (entry c k)) :
    ¬ Beta (both c k x x) (item c k y) := by
  classical
  intro e
  obtain ⟨z,p,q⟩ := churchRosser.mp e
  let val (a : Closed) : Int := if Beta x a then 1 else 0
  have respect : ∀ {a b}, Beta a b → val a = val b := by
    intro a b g
    simp only [val,show Beta x a ↔ Beta x b from
      ⟨fun u => u.trans g,fun u => u.trans g.symm⟩]
  let w := weights h (nodes z + 1) val respect
  have eq : val x + (val x - val (entry c k) + 0) = val y + 0 :=
    (Links.compare w z (Nat.lt_succ_self _)).1 trivial trivial
      (.cons trivial .nil) .nil p q
  by_cases a : Beta x y <;> simp [val,a,d,Beta.refl] at eq

theorem congrItem (e : Beta x y) : Beta (item c k x) (item c k y) := by
  have wxy : Beta (w x) (w y) := by
    obtain ⟨_,p,q⟩ := churchRosser.mp e
    exact churchRosser.mpr ⟨_,p.map (fun h => h.rename some), q.map (fun h => h.rename some)⟩
  exact .app (.app .refl (.app .refl wxy)) .refl

theorem consEq (p : Beta (item c (k+1) x ◇ u) (item c (k+1) y ◇ v)) :
    Beta (item c (k+1) x) (item c (k+1) y) ∧ Beta u v := by
  obtain ⟨_,q,r⟩ := churchRosser.mp p
  obtain ⟨_,_,rfl,a,b⟩ := nonempty q
  obtain ⟨_,_,e,f,g⟩ := nonempty r
  cases e
  exact ⟨churchRosser.mpr ⟨_,a,f⟩,churchRosser.mpr ⟨_,b,g⟩⟩

def rowTail (c : Data) (k : Nat) (x : Closed) (r : Body) : Nat → Body
  | 0 => r
  | n+1 => item c (k+1) (if n = 0 then x else entry c k) ◇ rowTail c k x r n
def front (c : Data) (k : Nat) (x : Closed) (n : Nat) :=
  if n = 0 then x else entry c k
def state (c : Data) (k : Nat) (x : Closed) (r : Body) (n : Nat) :=
  stage c k (front c k x n) (rowTail c k x r n)

/-- A root transition evaluates the operator alone and then supplies its
last argument exactly once. No other root is contracted on this step. -/
inductive Tick : Body → Body → Prop where
  | mk {a : T (Option (Option Empty))} {f r : Body} :
      Path f (lam a) → Tick (f ◇ r) (sub (plug r) a)

theorem advance (n : Nat) :
    Tick (state c k x t n) (state c k x t (n+1)) := by
  have e := Tick.mk (r := rowTail c k x t n) (reachRow c k (front c k x n))
  rw [fill] at e
  simpa only [state,stage,front,rowTail,Nat.succ_ne_zero,if_false] using e

theorem baseG (h : Balanced c) :
    Beta (gAt c k) (item c (k+1) (entry c k) ◇ gAt c k) := by
  have p := ((left (reachG c) (w (index c k))).trans (.step (finalG c k) .refl)).red
  exact p.sound.trans (.app (congrItem (h k).symm) .refl)

def EmptyTail (c : Data) (k : Nat) (t : Body) :=
  Beta t (item c (k+1) (entry c k) ◇ t)

theorem emptyG (h : Balanced c) : EmptyTail c k (gAt c k) := baseG h

theorem emptyRight (h : Balanced c) :
    EmptyTail c k (item c (k+1) (twice c k) ◇ gAt c k) := by
  let t := item c (k+1) (twice c k) ◇ gAt c k
  have eq : Beta (gAt c k) t :=
    ((left (reachG c) (w (index c k))).trans (.step (finalG c k) .refl)).red.sound
  exact eq.symm.trans ((baseG h).trans (.app .refl eq))

theorem startNe (h : Balanced c) (d : ¬ Beta x (entry c k))
    (p : EmptyTail c k t) (n : Nat) :
    ¬ Beta t (rowTail c k x t (n+1)) := by
  intro f
  induction n with
  | zero =>
    have w := consEq ((show Beta _ _ from p).symm.trans f)
    exact d (one h w.1).symm
  | succ n ih =>
    have w := consEq ((show Beta _ _ from p).symm.trans f)
    exact ih w.2

theorem numbered (h : Balanced c) (d : ¬ Beta x (entry c k))
    (p : EmptyTail c k t)
    (f : Beta (rowTail c k x t i) (rowTail c k x t j)) : i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => exact False.elim (startNe h d p j f)
  | succ i ih =>
    cases j with
    | zero => exact False.elim (startNe h d p i f.symm)
    | succ j =>
      have q := consEq f
      exact congrArg Nat.succ (ih q.2)

theorem allSame (p : EmptyTail c k t) (i : Nat) :
    Beta (rowTail c k (entry c k) t i) t := by
  induction i with
  | zero => exact .refl
  | succ i ih =>
    simp only [rowTail,ite_self]
    exact (Beta.app .refl ih).trans (show Beta _ _ from p).symm

#print axioms outside
#print axioms advance
#print axioms numbered
#print axioms emptyRight
#print axioms allSame
end Geometry.Pins

```
