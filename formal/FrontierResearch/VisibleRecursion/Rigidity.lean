import FrontierResearch.VisibleRecursion.Transfer

/-! When an observation succeeds with Ω in the hole, its exact parallel
    budget is independent of the filling. -/
namespace FrontierResearch.VisibleRecursion.Rigidity
open T BohmView BohmSeed Bohm Directed.Budget Time
open Injective (it itSub itAdd itCongr box fst snd subBox boxCongr fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F G S X Y Z H : Closed} {v : View Empty} {i j k n p h : Nat}

variable {A B : Type} {x : A} {f : B → A} {m l r : T A} {w : View B}

theorem forcedHole (d : Head x m) (a : ∀ y, f y ≠ x) (u : See none f m w) :
    w = .hole := by
  induction d generalizing w with
  | var =>
    cases u with
    | skip => rfl
    | sym => exact (a _ rfl).elim
  | app _ ih =>
    cases u with
    | skip => rfl
    | ap z r _ => cases ih r; cases z

theorem previous (a : ∀ y, f y ≠ x) (u : See (some x) f m w)
    (d : Par m l) (z : See none f l w) : See none f m w := by
  induction w generalizing A with
  | hole => exact .skip
  | sym =>
    cases u with
    | sym => exact .sym
    | except b => cases forcedHole (b.par d) a z
  | abs _ ih =>
    cases u with
    | except b => cases forcedHole (b.par d) a z
    | abs q =>
      cases d with
      | lam g =>
        cases z with
        | abs s => exact .abs (ih (avoidSome a) q g s)
  | ap _ _ ih jh =>
    cases u with
    | except b => cases forcedHole (b.par d) a z
    | ap e q r =>
      cases d with
      | root => obtain ⟨_,b⟩ := q.headed e; cases b
      | app g t =>
        cases z with
        | ap _ l s => exact .ap e (ih a q g l) (jh a r t s)

theorem already (a : ∀ y, f y ≠ x) (u : See (some x) f m w)
    (d : Red m l) (z : See none f l w) : See none f m w := by
  induction d with
  | refl => exact z
  | step q _ ih => exact previous a u q (ih (u.par q) z)

theorem pull (a : Mask x m l) (d : Rounds p l r) :
    ∃ q, Rounds p m q ∧ Mask x q r := by
  induction d generalizing m with
  | done => exact ⟨_,.done,a⟩
  | more t _ ih =>
    obtain ⟨_,b,c⟩ := a.pull t
    obtain ⟨_,e,z⟩ := ih c
    exact ⟨_,.more b e,z⟩

theorem transfer (a : Mask x m l) (fresh : ∀ y, f y ≠ x)
    (b : Observes f m w) (d : Rounds p l r) (u : See none f r w) :
    ∃ q, Rounds p m q ∧ See none f q w := by
  obtain ⟨q,e,z⟩ := pull a d
  obtain ⟨_,r',s⟩ := b.beta (erase e).sound
  exact ⟨q,e,already fresh (z.project u) r' s⟩


def probe (H F : Closed) (k : Nat) : T Bool :=
  closedIn H ·ₗ it (closedIn F) k (var false)

theorem fillProbe (H F : Closed) (k : Nat) (s : Bool → T A) :
    sub s (probe H F k) = closedIn H ·ₗ it (closedIn F) k (s false) := by
  rw [probe,sub,closedSub,itSub,closedSub]; rfl

theorem liftIter (F X : Closed) (k : Nat) :
    (closedIn (it F k X) : T A) = it (closedIn F) k (closedIn X) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (app (closedIn F)) ih

theorem equalTime (a : Reads (H ·ₗ it F k Probes.loopZero) v)
    (b : Within p (H ·ₗ it F k X) v) (Y : Closed) : Within p (H ·ₗ it F k Y) v := by
  have z : Observes Empty.elim (probe H F k) v := by
    apply openBottom
    rw [fillProbe,closedSelf,closedSelf]
    exact a
  let s := fill (closedIn X) (var true)
  have u : Mask false (probe H F k) (sub s (probe H F k)) :=
    Mask.inst _ _ _ (by intro d hd; cases d <;> first | contradiction | rfl)
  have e : sub s (probe H F k) = closedIn (H ·ₗ it F k X) := by
    rw [fillProbe]
    change closedIn H ·ₗ it (closedIn F) k (closedIn X) =
      closedIn H ·ₗ closedIn (it F k X)
    rw [liftIter]
  rw [e] at u
  obtain ⟨q,d,j⟩ := b
  have d' := Directed.Budget.map (fun a : Closed => (closedIn a : T Bool))
    (fun t => t.rename Empty.elim) d
  have j' : See none Empty.elim (closedIn q : T Bool) v := by
    rw [closedIn,renAsSub]
    exact j.instantiate (fun y => nomatch y)
  obtain ⟨_,r',w'⟩ := transfer u (fun y => nomatch y) z d' j'
  have r := Directed.Budget.map (sub (fill Y Y)) (fun t => t.subst (fun _ => .refl _)) r'
  rw [fillProbe,closedSelf,closedSelf] at r
  exact ⟨_,r,w'.instantiate (fun x => nomatch x)⟩

end FrontierResearch.VisibleRecursion.Rigidity
