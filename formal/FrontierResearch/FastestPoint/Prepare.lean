import FrontierResearch.FastestPoint.Grid
import FrontierResearch.VisibleRecursion.Rigidity

/-! A view that works with Ω after k iterations has the same achievable
    time on every member of the kth image, allowing arbitrary reductions
    confined to the argument before the timed part begins. -/
namespace FrontierResearch.FastestPoint.Prepare
open T BohmView BohmSeed Bohm Directed.Budget VisibleRecursion VisibleRecursion.Time
open Injective (it itSub itAdd itCongr box fst snd subBox boxCongr fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F G S X Y Z H : Closed} {v : View Empty} {i j k n p h : Nat}

variable {A B : Type} {l r e : T Bool}

def act (e : T Bool) (m : T A) : T A := sub (fun _ => m) e

theorem actSub (s : A → T B) (e : T Bool) (m : T A) :
    sub s (act e m) = act e (sub s m) := by
  rw [act,subSub]; rfl

theorem actPar (e : T Bool) {m n : T A} (p : Par m n) : Par (act e m) (act e n) :=
  (Par.refl e).subst (fun _ => p)

theorem actRed (e : T Bool) {m n : T A} (p : Red m n) : Red (act e m) (act e n) :=
  p.map (f := act e) (fun d => actPar e d)

theorem actLift (e : T Bool) (X : Closed) :
    act e (closedIn X : T A) = closedIn (act e X) := by
  rw [closedIn,closedIn,renAsSub,renAsSub,actSub]

theorem fillMask (m : T A) {x : B} {s t : A → T B}
    (h : ∀ y, Mask x (s y) (t y)) : Mask x (sub s m) (sub t m) := by
  induction m generalizing B with
  | var => exact h _
  | app _ _ i j => exact .app (i h) (j h)
  | lam _ ih =>
    apply Mask.lam
    apply ih
    intro y
    cases y with
    | none => exact .var
    | some y => exact (h y).rename some

theorem actMask (e : T Bool) (p : Mask false l r) :
    Mask false (act e l) (act e r) := fillMask e (fun _ => p)


theorem project (h : Mask false l (closedIn X)) (o : Observes Empty.elim l v)
    (w : Within p X v) (Y : Closed) : Within p (sub (fill Y Y) l) v := by
  obtain ⟨q,d,a⟩ := w
  have d' := Directed.Budget.map (fun t : Closed => (closedIn t : T Bool))
    (fun t => t.rename Empty.elim) d
  have a' : See none Empty.elim (closedIn q : T Bool) v := by
    rw [closedIn,renAsSub]
    exact a.instantiate (fun y => nomatch y)
  obtain ⟨_,r,z⟩ := Rigidity.transfer h (fun y => nomatch y) o d' a'
  exact ⟨_,Directed.Budget.map (sub (fill Y Y)) (fun t => t.subst (fun _ => .refl _)) r,
    z.instantiate (fun x => nomatch x)⟩

def hole (F : Closed) (k : Nat) : T Bool := it (closedIn F) k (var false)

theorem fillHole (s : Bool → T A) (F : Closed) (k : Nat) :
    sub s (hole F k) = it (closedIn F) k (s false) := by
  rw [hole,itSub,closedSub]; rfl

theorem useHole (h : Reads (act e (it F k Probes.loopZero)) v) :
    Observes Empty.elim (act e (hole F k)) v := by
  apply openBottom
  rw [actSub,fillHole,closedSelf]
  exact h

theorem pullImage (h : Red (it F k Y) X) :
    ∃ l, Red (hole F k) l ∧ Mask false l (closedIn X) := by
  let s := fill (closedIn Y : T Bool) (var true)
  have a : Mask false (hole F k) (sub s (hole F k)) :=
    Mask.inst _ _ _ (by intro x hx; cases x <;> first | contradiction | rfl)
  have b : sub s (hole F k) = closedIn (it F k Y) := by
    rw [fillHole,Rigidity.liftIter]; rfl
  rw [b] at a
  exact a.pullRed (h.map (f := closedIn) (fun p => p.rename Empty.elim))

theorem free (h : Reads (act e (it F k Probes.loopZero)) v)
    (a : Beta (it F k Y) X) (b : Beta (it F k S) Z) (w : Within p (act e X) v) :
    ∃ V, Red Z V ∧ Within p (act e V) v := by
  obtain ⟨Q,t,u⟩ := churchRosser.mp a
  obtain ⟨l,r,m⟩ := pullImage t
  have d := actMask e m
  rw [actLift] at d
  have f := project d ((useHole h).beta (actRed e r).sound) (faster w (actRed e u)) S
  rw [actSub] at f
  have c := r.map (f := sub (fill S S)) (fun p => p.subst (fun _ => .refl _))
  rw [fillHole,closedSelf] at c
  obtain ⟨V,s,z⟩ := churchRosser.mp (c.sound.symm.trans b)
  exact ⟨V,z,faster f (actRed e s)⟩


end FrontierResearch.FastestPoint.Prepare
