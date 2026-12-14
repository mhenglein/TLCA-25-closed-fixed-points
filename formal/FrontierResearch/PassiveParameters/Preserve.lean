import FrontierResearch.PassiveParameters.Frames

namespace FrontierResearch.PassiveParameters.Preserve
open T Relevant Bohm OpenLabels.Wait Frames
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {S R : Closed → Prop} {X Y U V F G : Closed}
variable {m n : T A} {b c : Prop}

theorem fresh (m : T A) (r : A → B) {x : B} (h : ∀ y, x ≠ r y) :
    ¬ Uses x (ren r m) := by
  induction m generalizing B with
  | var y => exact h y
  | app _ _ l t => exact fun u => Or.elim u (l r h) (t r h)
  | lam _ ih =>
    apply ih (Option.map r) (x := some x)
    rintro (_ | y)
    · intro e; cases e
    · exact fun e => h y (Option.some.inj e)

theorem closedUnused (U : Closed) (x : A) : ¬ Uses x (closedIn U) :=
  fresh U _ fun y => nomatch y

theorem tagUnused (U : Closed) (x : A) : ¬ Uses x (tag U) := by
  rw [← tagRen U (Empty.elim : Empty → A)]
  exact closedUnused _ _

theorem rename (f : Frame S X m b) (r : A → B) : Frame S X (ren r m) b := by
  induction f generalizing B with
  | leaf => exact .leaf _
  | slot h => rw [closeRen]; exact .slot h
  | ink h => rw [tagRen]; exact .ink h
  | ap _ _ l t => exact .ap (l r) (t r)
  | bind h _ ih => exact .bind (h.rename (Option.map r)) (ih (Option.map r))

theorem fill (f : Frame S X m b) {s : A → T B} {P : A → Prop}
    (g : ∀ x, Frame S X (s x) (P x)) :
    ∃ d, Frame S X (sub s m) d ∧ (b → d) ∧ (∀ x, Uses x m → P x → d) := by
  induction f generalizing B with
  | leaf x =>
    refine ⟨_,g x,False.elim,fun y h => ?_⟩
    cases (show y = x from h)
    exact id
  | slot h =>
    rw [closedSub]
    exact ⟨_,.slot h,id,fun x u => (closedUnused _ x u).elim⟩
  | ink h =>
    rw [tagSub]
    exact ⟨_,.ink h,id,fun _ _ _ => trivial⟩
  | ap _ _ l r =>
    obtain ⟨_,a,d,e⟩ := l g
    obtain ⟨_,a',d',e'⟩ := r g
    exact ⟨_,.ap a a',Or.imp d d',fun x h k =>
      Or.imp (fun y => e x y k) (fun y => e' x y k) h⟩
  | @bind C t z h _ ih =>
    let Q : Option C → Prop := fun y => y.elim False P
    have lift : ∀ y, Frame S X (up s y) (Q y) := by
      rintro (_ | y)
      · exact .leaf _
      · exact rename (g y) some
    obtain ⟨_,a,d,e⟩ := ih lift
    exact ⟨_,.bind (h.subst (s := up s) (y := none) rfl) a,d,fun x => e (some x)⟩

theorem lamView (s : Zeros S) {t : T (Option A)}
    (f : Frame S X (lam t) b) : Uses none t ∧ Frame S X t b := by
  generalize eq : lam t = u at f
  cases f with
  | bind h g => cases eq; exact ⟨h,g⟩
  | slot h =>
    obtain ⟨_,_,r⟩ := slotApp (A := A) s h
    cases eq.trans r
  | leaf | ap | ink => cases eq

theorem advance (zr : Zeros R) (go : ∀ {U V}, S U → Par U V → R V)
    (f : Frame S X m b) (p : Par m n) :
    ∃ d, Frame R X n d ∧ (b → d) ∧ ∀ x, Uses x m → Uses x n := by
  induction f with
  | leaf => cases p; exact ⟨_,.leaf _,id,fun _ => id⟩
  | slot h =>
    obtain ⟨_,q,rfl⟩ := Recurrence.unrenameStep _ p
    exact ⟨_,.slot (go h q),id,fun x v => (closedUnused _ x v).elim⟩
  | ink h =>
    obtain ⟨_,q,rfl⟩ := tagStep p
    exact ⟨_,.ink (h.trans (Red.step q .refl).sound),id,fun x v => (tagUnused _ x v).elim⟩
  | bind h _ ih =>
    cases p with
    | lam p =>
      obtain ⟨_,g,a,u⟩ := ih p
      exact ⟨_,.bind (u none h) g,a,fun x => u (some x)⟩
  | @ap C _ _ _ _ _ _ l r =>
    cases p with
    | app p q =>
      obtain ⟨_,g,a,u⟩ := l p
      obtain ⟨_,h,d,v⟩ := r q
      exact ⟨_,.ap g h,Or.imp a d,fun x => Or.imp (u x) (v x)⟩
    | @root _ _ _ _ t p q =>
      obtain ⟨_,g,a,u⟩ := l (.lam p)
      obtain ⟨uses,body⟩ := lamView zr g
      obtain ⟨w,h,d,v⟩ := r q
      let P : Option C → Prop := fun y => y.elim w (fun _ => False)
      have plugFrame : ∀ y, Frame R X (plug t y) (P y) := by
        rintro (_ | x)
        · exact h
        · exact .leaf _
      obtain ⟨_,e,i,j⟩ := fill body plugFrame
      refine ⟨_,e,fun z => Or.elim z (fun b => i (a b)) (fun b => j none uses (d b)),?_⟩
      intro x k
      rcases k with k | k
      · exact Uses.subst (x := some x) (s := plug t) (u x k) rfl
      · exact uses.subst (s := plug t) (v x k)

theorem preserve (s : Pool S) (f : Frame S X m b) (p : Par m n) :
    ∃ d, Frame S X n d ∧ (b → d) ∧ ∀ x, Uses x m → Uses x n :=
  advance s.zero (fun h q => s.stays h (.step q .refl)) f p

theorem follow (s : Pool S) (p : Red m n) (f : Frame S X m b) (k : b) :
    ∃ d, Frame S X n d ∧ d := by
  induction p generalizing b with
  | refl => exact ⟨_,f,k⟩
  | step p _ ih =>
    obtain ⟨_,g,h,_⟩ := preserve s f p
    exact ih g (h k)

end FrontierResearch.PassiveParameters.Preserve
