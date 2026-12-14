import FrontierResearch.OpenProbe.Action

/-! Carry x as λk.P(k x). The same change of state works for all P. -/
namespace FrontierResearch.OpenProbe.Carrier
open T Factor BohmSeed Bohm Cancel Action
open Injective (it)
open Slots (instantiate)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {F R P : Closed} {x y : T A}

/-- The state lets an arbitrary continuation inspect the current input. -/
def state (p x : T A) := lam (ren some p ·ₗ (var none ·ₗ ren some x))

theorem stateSub (p x : T A) (s : A → T B) :
    sub s (state p x) = state (sub s p) (sub s x) := by
  simp only [state,sub,shift,up]

theorem stateAt (p x k : T A) : Beta (state p x ·ₗ k) (p ·ₗ (k ·ₗ x)) := by
  apply Beta.trans Beta.root
  simp only [sub,cancel,plug]
  exact .refl

theorem zero (x : T A) : Beta (state (closedIn ident) x ·ₗ I) x :=
  (stateAt _ _ _).trans (Beta.root.trans Beta.root)

def next (R : Closed) : Closed :=
  lam (lam (var (some none) ·ₗ lam (var (some none) ·ₗ (closedIn R ·ₗ var none))))

theorem advance (R : Closed) (p x : T A) :
    Beta (closedIn (next R) ·ₗ state p x) (state p (closedIn R ·ₗ x)) := by
  rw [closedIn,next]
  simp only [ren,closedRen,Option.map_none,Option.map_some]
  apply Beta.trans Beta.root
  simp only [sub,closedSub,up,plug]
  apply Beta.lam
  rw [renAsSub some (state _ _),stateSub,← renAsSub,← renAsSub]
  apply (stateAt _ _ _).trans
  apply Beta.app .refl
  apply Beta.trans Beta.root
  simp only [sub,plug,closedSub,ren,closedRen]
  exact .refl

theorem advanced (R : Closed) (p x : T A) (n : Nat) :
    Beta (it (closedIn (next R)) n (state p x))
      (state p (it (closedIn R) n x)) := by
  induction n with
  | zero => exact .refl
  | succ _ ih => exact (Beta.app .refl ih).trans (advance _ _ _)

/-- One closed seed, independent of the function P supplied to the state. -/
def worker (F R : Closed) := Probes.sol (action F (next R)) 0

def answer (F R P : Closed) : Closed :=
  lam (closedIn (worker F R) ·ₗ state (closedIn P) (var none))

theorem atInput (F R P : Closed) (x : T A) :
    Beta (closedIn (answer F R P) ·ₗ x)
      (closedIn (worker F R) ·ₗ state (closedIn P) x) := by
  rw [closedIn,answer,ren,ren]
  rw [closedRen,renAsSub (Option.map Empty.elim),stateSub,closedSub,sub]
  apply Beta.trans Beta.root
  simp only [sub,closedSub,stateSub]
  exact .refl

theorem answerFixed (F R P : Closed) : Fixed (action F R) (answer F R P) := by
  apply (firstClosed _ _ _).trans
  apply Beta.lam
  have s := openAt (Probes.solFixed (action F (next R)) 0)
    (state (closedIn P) (var (none : Option Empty))) 1
  have d : (some : Empty → Option Empty) = Empty.elim := by funext x; cases x
  rw [body,d]
  exact (Beta.app .refl ((atInput F R P _).trans
    (.app .refl (advance R _ _).symm))).trans s.symm

/-- The payload at an arbitrary cut, after applying its operator to a state. -/
theorem atCut (F R : Closed) (x u : T A) (k : Nat) :
    Beta (it (closedIn (action F (next R))) k u ·ₗ state (closedIn ident) x)
      (it (closedIn F) k (u ·ₗ state (closedIn ident) (it (closedIn R) k x))) :=
  (power _ _ _ _ _).trans (itArg _ _ (.app .refl (advanced _ _ _ _)))

/-- A lifted solution that keeps its argument, proved with one finite trace. -/
theorem retains (f : ¬ Erases F) (r : ¬ Erases R) (W : Closed)
    (h : Beta (closedIn (worker F R) ·ₗ state (closedIn ident) (var ())) (closedIn W)) :
    False := by
  obtain ⟨n,k⟩ := Cut.transfer (F := action F (next R)) (i := 0) h
  have b := k (var ()) (var ()) (closedIn ident)
  rw [stateSub,stateSub,closedSub,sub,sub] at b
  have c := (atCut F R _ _ _).symm.trans (b.trans (atCut F R _ _ _))
  have d := cancelHead f _ c
  apply r
  refine ⟨n+1,it R (n+1) ident,?_⟩
  rw [liftIt]
  exact (zero _).symm.trans ((Beta.app d .refl).trans (zero _))

/-- A second member ignores its argument even before evaluation. -/
theorem ignores (F R : Closed) :
    Beta (closedIn (worker F R) ·ₗ state (closedIn (const ident)) (var ()))
      (closedIn (worker F R ·ₗ const ident) : T Unit) := by
  apply Beta.app .refl
  unfold state
  rw [closedRen]
  apply Beta.lam
  exact constApply (closedIn ident) _

theorem different (f : ¬ Erases F) (r : ¬ Erases R) :
    ¬ Beta (answer F R ident) (answer F R (const ident)) := by
  intro a
  have b := Beta.app (weaken a Empty.elim) (.refl (m := var ()))
  exact retains f r _ ((atInput F R ident _).symm.trans (b.trans
    ((atInput F R (const ident) _).trans (ignores F R))))

end FrontierResearch.OpenProbe.Carrier
