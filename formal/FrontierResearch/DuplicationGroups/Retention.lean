import FrontierResearch.DuplicationGroups.Uniform
import FrontierResearch.Address

/-! The stage induction follows FixedDescent.Saturation.retain, now for an
    arbitrary closed subtree D and an arbitrary list, without the outer box.
    The argument needs a persistent subtree of entry zero. -/
namespace FrontierResearch.DuplicationGroups.Retention
open T Factor BohmSeed Bohm Generator AllPoints Recurrence Probes Width Stages
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {a : T A} {b : T B} {r : A → B} {c : Stages.Data}
variable {D X Y G P W Z : Closed} {e : Program} {i : Nat}

theorem partBack (h : Part D b) (w : ren r a = b) : Part D a := by
  induction h generalizing A with
  | here => rw [Calls.reflectClosed w]; exact .here
  | left _ ih =>
    cases a with
    | app _ _ => exact .left (ih (T.app.inj w).1)
    | _ => contradiction
  | right _ ih =>
    cases a with
    | app _ _ => exact .right (ih (T.app.inj w).2)
    | _ => contradiction
  | under _ ih =>
    cases a with
    | lam _ => exact .under (ih (T.lam.inj w))
    | _ => contradiction

def Keeps (D X : Closed) := ∀ V, Red X V → Part D V
def Eventually (D X : Closed) := ∃ Z, Red X Z ∧ Keeps D Z

theorem join (p : Beta X Z) (k : Keeps D Z) : Eventually D X := by
  obtain ⟨V,l,r⟩ := churchRosser.mp p
  exact ⟨_,l,fun _ q => k _ (r.trans q)⟩

theorem stages (c : Stages.Data) (h : Keeps D X) (p : Body) :
    (∀ {k M R}, M = X ∨ Payload.Has c X k R → Red (stage c k M R) p → Part D p) ∧
    (∀ {k R}, Payload.Has c X k R → Red R p → Part D p) := by
  constructor
  · intro k M R selected path
    obtain ⟨_,_,v,t,travel,rfl,stop,d⟩ := stageCases path
    rcases Payload.onLeft travel selected with eq | later
    · cases stop with
      | visible l =>
        rw [eq] at l
        exact .left (.right (.right (partRen (h _ l) some)))
      | @pending b l =>
        rw [eq] at l
        exact .left (.under (partBack ((stages c h (ren closeName b)).1 (.inr .first) l) rfl))
    · exact .right ((stages c h t).2 later d)
  · intro k R selected path
    cases selected with
    | first =>
      obtain ⟨v,t,rfl,l,_⟩ := nonempty path
      exact .left ((stages c h v).1 (.inl rfl) l)
    | later q =>
      obtain ⟨v,t,rfl,_,d⟩ := nonempty path
      exact .right ((stages c h t).2 q d)
termination_by nodes p
decreasing_by all_goals simp_all only [nodesRen,nodes]; omega

/-- A fixed point need not be listed. We insert entry zero by one
    complete block before comparing with that fixed representative. -/
theorem allClasses (front : Eventually D (entry c 0)) (fixed : Fixed (classifier c) X) :
    Eventually D X := by
  obtain ⟨Y,r,h⟩ := front
  let t := item c 1 X ·ₗ gAt c 0
  have step : Red (item c 0 X) (stage c 0 Y t) :=
    (Links.advance c 0 X).trans (.app (.app .refl (.app .refl (renameRed r some))) .refl)
  apply join (fixed.symm.trans ((Links.applyBody c X).trans (Red.lam step).sound))
  intro V v
  obtain ⟨p,rfl,w⟩ := Shorten.binder v
  exact .under ((stages c h p).1 (.inl rfl) w)

theorem partOfNotLacks (h : ¬ Lacks e i a) : Part (seed e i) a := by
  induction a with
  | var => exact (h trivial).elim
  | lam _ ih => exact .under (ih h)
  | @app A x y ih jh =>
    by_cases p : x ·ₗ y = seed e i
    · have g := partRen (partSelf (seed e i)) (Empty.elim : Empty → A)
      rw [seedRen] at g
      rw [p]; exact g
    by_cases q : Lacks e i x
    · exact .right (jh (fun w => h ⟨p,q,w⟩))
    · exact .left (ih q)

theorem anchor (w : Beta W (P ·ₗ FiniteIterates.candidate G i))
    (y : Fixed G Y) (ne : ¬ Beta W (P ·ₗ Y)) : Eventually (token G i) W := by
  obtain ⟨D,l,r⟩ := churchRosser.mp w
  refine ⟨D,l,?_⟩
  intro V v
  have k := FixedDescent.Live.advance (FixedDescent.Live.padded G P i) (r.trans v)
  obtain ⟨_,t,d,_⟩ := FixedDescent.Live.live k y (fun u => ne ((l.trans v).sound.trans u))
  exact partOfNotLacks (fun miss => d (noMarks t miss))

theorem atPart {p : Address.Route} {x : T A} (h : Address.At p a x) (w : Part D x) :
    Part D a := by
  induction h with
  | here => exact w
  | body _ ih => exact .under (ih (partRen w some))
  | left _ _ ih => exact .left (ih w)
  | right _ _ ih => exact .right (ih w)

/-- The lift must actually keep a stable position. Inverse maps on
    classes alone are not the premise here. -/
theorem lift {q : Closed → Closed} (place : ∀ Y, ∃ p, Address.At p (q Y) Y)
    (congr : ∀ {Y Z}, Beta Y Z → Beta (q Y) (q Z))
    (w : Beta W (q X)) (h : Eventually D X) : Eventually D W := by
  obtain ⟨Y,r,d⟩ := h
  obtain ⟨p,a⟩ := place Y
  apply join (w.trans (congr r.sound))
  intro V v
  obtain ⟨_,k,z⟩ := Address.atRed a v
  exact atPart z (d _ k)

/-- All fixed representatives retain all padded seeds, including those
    with no usable group. P is the projection and q the protected lift. -/
theorem forced {q : Closed → Closed}
    (iso : Transfer.Maps (classifier c) G (fun Z => P ·ₗ Z) q)
    (place : ∀ Y, ∃ p, Address.At p (q Y) Y)
    (w : ∀ i, Beta (entry c 0) (P ·ₗ FiniteIterates.candidate G i))
    (other : Fixed G Y) (ne : ¬ Beta (entry c 0) (P ·ₗ Y))
    (x : Fixed G X) (i : Nat) : Eventually (token G i) X :=
  lift place iso.qCongr (iso.right X x).symm
    (allClasses (anchor (w i) other ne) (iso.down X x))

theorem unusable (h : ∀ i, Beta (FiniteIterates.candidate G i) Z)
    (d : ¬ Beta X Z) (r : Beta X W) {n : Nat} {j : Nat → Nat} :
    ¬ Groups G ident j n W := by
  intro g
  exact d (r.trans (((Width.index g (Nat.zero_le _)).trans (identFixed _)).trans (h _)))

end FrontierResearch.DuplicationGroups.Retention
