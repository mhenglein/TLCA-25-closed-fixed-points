import FrontierResearch.JoinCost.Delay
import FrontierResearch.FastestPoint.Development

/-! If an application exposes a binder sooner than the argument could,
the same budget works with a fresh variable in place of that argument. -/
namespace FrontierResearch.JoinCost.Expose
open T Directed.Budget FastestPoint.Development FrontierResearch.JoinCost.Zero
open FrontierResearch.JoinCost.Delay (Blocks zeroBlock lambdaBlock)
open OpenLabels.Wait (Zero)
open Factor (absHead)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {F X Y : Closed} {i j h : Nat}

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

def Shows (i : Nat) (m : T A) := ∃ b, Rounds i m (lam b)

theorem faster {m n : T A} (p : Shows i m) (r : Red m n) : Shows i n := by
  obtain ⟨_,a⟩ := p
  obtain ⟨_,b,c⟩ := rectangle a r
  obtain ⟨_,rfl,_⟩ := Shorten.binder c
  exact ⟨_,b⟩

theorem advance {m : T A} (p : Shows (i+1) m) : Shows i (dev m) := by
  obtain ⟨_,a⟩ := p
  cases a with
  | more d t => exact faster ⟨_,t⟩ (.step (finish d) .refl)

theorem pull {m : T Unit} (p : Shows i (sub (fun _ => X) m)) (q : ¬ Shows i X) :
    Shows i m := by
  have a : ∀ _x : Unit, absHead X = false := by
    intro _
    cases e : X with
    | app => rfl
    | var => rfl
    | lam => rw [e] at q; exact (q ⟨_,pad .done (Nat.zero_le i)⟩).elim
  induction i generalizing X m with
  | zero =>
    obtain ⟨_,t⟩ := p
    cases m with
    | var => exact (q ⟨_,t⟩).elim
    | app => cases t
    | lam => exact ⟨_,.done⟩
  | succ i ih =>
    have w := advance p
    rw [commute (s := fun _ => X) a] at w
    have l : ¬ Shows i (dev X) := by
      rintro ⟨_,r⟩
      exact q ⟨_,.more (all _) r⟩
    have k : ∀ _x : Unit, absHead (dev X) = false := by
      intro _
      cases e : dev X with
      | app => rfl
      | var => rfl
      | lam => rw [e] at l; exact (l ⟨_,pad .done (Nat.zero_le _)⟩).elim
    obtain ⟨_,t⟩ := ih w l k
    exact ⟨_,.more (all _) t⟩

theorem before (p : Shows i (F ·ₗ X)) (q : ¬ Shows i X) :
    ∀ Y : Closed, Shows i (F ·ₗ Y) := by
  have w : Shows i (sub (fun _ => X) (Bohm.closedIn F ·ₗ var ())) := by
    rw [sub,Bohm.closedSub,Bohm.closedSelf]; exact p
  obtain ⟨_,r⟩ := pull w q
  intro Y
  have u := Directed.Budget.map (sub (fun _ => Y)) (fun d => d.subst (fun _ => .refl _)) r
  rw [sub,Bohm.closedSub,Bohm.closedSelf] at u
  exact ⟨_,u⟩

theorem least {i : Nat} (p : Shows i X) : ∃ k, Shows k X ∧ ∀ v, v < k → ¬ Shows v X := by
  by_cases a : ∃ v, v < i ∧ Shows v X
  · obtain ⟨_,_,q⟩ := a
    exact least q
  · exact ⟨i,p,fun v d b => a ⟨v,d,b⟩⟩
termination_by i

theorem proceed (h : Nat) (F : Closed) :
    Red (dev (Directed.Delay.half h ·ₗ Directed.Delay.seed h ·ₗ Directed.Delay.code F))
      (F ·ₗ Directed.Delay.point h F) := by
  have a := Factor.normalRigid (Directed.Delay.halfNormal h) (all _)
  have d := Factor.normalRigid (Directed.Delay.seedNormal h) (all _)
  have e := Factor.normalRigid (Directed.Delay.codeNormal F) (all _)
  unfold Directed.Delay.half at a ⊢
  rw [dev] at a
  rw [dev,dev,T.lam.inj a,d,e]
  case x_3 => intro x w; cases w
  simp only [Directed.Delay.call,sub,up,plug,Directed.Delay.subChain]
  apply Red.trans Generator.fire
  simp only [sub,plug,Directed.Delay.subChain,cancel]
  exact .app ((Generator.decodeRed _).trans (Generator.compileRed F)) .refl

theorem allInputs (p : Shows i (Directed.Delay.point h F)) :
    ∃ k, ∀ Y : Closed, Shows k (F ·ₗ Y) := by
  obtain ⟨k,⟨_,r⟩,q⟩ := least p
  obtain ⟨j,e,t⟩ := Directed.Delay.spent r
  cases j with
  | zero => cases t
  | succ j => exact ⟨j,before (faster (advance ⟨_,t⟩) (proceed h F)) (q j (by omega))⟩

theorem uniform (f : Genuine F) :
    ∃ b, ∀ h, ∃ U, Rounds b (F ·ₗ Directed.Delay.point h F) U ∧ Blocks F U := by
  by_cases a : ∃ k, ∀ Y : Closed, Shows k (F ·ₗ Y)
  · obtain ⟨k,r⟩ := a
    refine ⟨k,fun h => ?_⟩
    obtain ⟨_,t⟩ := r (Directed.Delay.point h F)
    exact ⟨_,t,lambdaBlock⟩
  · refine ⟨0,fun h => ⟨_,.done,zeroBlock f ?_⟩⟩
    intro b p
    obtain ⟨i,r⟩ := count p
    exact a (allInputs (h := h) (i := i) ⟨b,r⟩)

end FrontierResearch.JoinCost.Expose
