import FrontierResearch.UniformViews.Transfer

/-! A uniform depth on all closed parameter families which give a twice-deep tree at Ω. The transferred time has no additive error. -/
namespace FrontierResearch.UniformViews.Cone
open T Factor BohmView BohmSeed Bohm Probes VisibleRecursion Dilation Spine Transfer Time
open Injective (it itSub itAdd itCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {m p q : T A} {x y : A} {k j n : Nat}
variable {F S H X Y Z : Closed}

variable {J U V : Closed} {t : T Bool} {v : View Empty}

def Below (X Y : Closed) :=
  ∀ (h : Closed) (v : View Empty), Reads (h ·ₗ X) v → Reads (h ·ₗ Y) v

def Like (X Y : Closed) := Below X Y ∧ Below Y X

def Family (F J : Closed) :=
  ∃ Z, Tail.twiceDeep F Z ∧ Like (J ·ₗ omegaTerm) Z

theorem Below.trans (a : Below X Y) (b : Below Y Z) : Below X Z :=
  fun h v d => b h v (a h v d)

theorem twice (a : ¬ Infinite F) (x : Tail.twiceDeep F X) (y : Tail.twiceDeep F Y) :
    Below X Y :=
  fun _ _ => VisibleRecursion.Main.share a x (Tail.once y)

theorem atAnchor (a : ¬ Infinite F) (w : Family F J) (f : Fixed F S) :
    Like (J ·ₗ omegaTerm) S := by
  obtain ⟨_,d,l,r⟩ := w
  have h := Tail.periodDeep (F := F) (Z := S) ⟨0,f⟩
  exact ⟨l.trans (twice a d h),(twice a h d).trans r⟩

theorem left (d : Below X Y) {u : Closed}
    (r : Reads (H ·ₗ sub (fill X u) t) v) : Reads (H ·ₗ sub (fill Y u) t) v := by
  have e := Observes.beta r (VisibleRecursion.Transfer.rightStep H u X t).sound.symm
  exact Observes.beta (d _ _ e) (VisibleRecursion.Transfer.rightStep H u Y t).sound

theorem right (d : Below X Y) {u : Closed}
    (r : Reads (H ·ₗ sub (fill u X) t) v) : Reads (H ·ₗ sub (fill u Y) t) v := by
  have e := Observes.beta r (VisibleRecursion.Transfer.leftStep H u X t).sound.symm
  exact Observes.beta (d _ _ e) (VisibleRecursion.Transfer.leftStep H u Y t).sound

theorem rectangle (w : Below S (J ·ₗ omegaTerm)) (b : Lines F n S t)
    (u : Reads (action F n H J X) v) (Y Z : Closed) :
    Reads (H ·ₗ sub (fill (J ·ₗ Y) (J ·ₗ Z)) t) v := by
  rw [← applyLift]
  apply Time.both (W := X)
  · rw [applyLift]
    exact right w (Observes.beta u (.app .refl (b _).1.symm))
  rw [applyLift]
  exact left w (Observes.beta u (.app .refl (b _).2.symm))

theorem base (w : Like (J ·ₗ omegaTerm) S) (b : Lines F n S t)
    (u : Reads (action F n H J X) v) :
    Reads (action F n H J omegaTerm) v := by
  have d := rectangle w.2 b u omegaTerm omegaTerm
  exact Observes.beta (right w.1 d) (.app .refl (b _).1)

def test (H F J : Closed) (n : Nat) : T Bool :=
  closedIn H ·ₗ it (closedIn F) n (closedIn J ·ₗ var false)

theorem filled (H F J : Closed) (n : Nat) (s : Bool → T A) :
    sub s (test H F J n) = closedIn H ·ₗ it (closedIn F) n (closedIn J ·ₗ s false) := by
  simp only [test,sub,closedSub,itSub]

theorem exactTime (a : Reads (action F n H J omegaTerm) v)
    (b : Within k (action F n H J X) v) (Y : Closed) :
    Within k (action F n H J Y) v := by
  have z : Observes Empty.elim (test H F J n) v := by
    apply openBottom
    rw [filled,closedSelf,closedSelf,closedSelf]
    exact a
  let s := fill (closedIn X) (var true)
  have u : Mask false (test H F J n) (sub s (test H F J n)) :=
    Mask.inst _ _ _ (by intro d hd; cases d <;> first | contradiction | rfl)
  have e : sub s (test H F J n) = closedIn (action F n H J X) := by
    rw [filled]
    change closedIn H ·ₗ it (closedIn F) n (closedIn (J ·ₗ X)) =
      closedIn H ·ₗ closedIn (it F n (J ·ₗ X))
    rw [Rigidity.liftIter]
  rw [e] at u
  obtain ⟨q,d,g⟩ := b
  have d' := Directed.Budget.map (fun a : Closed => (closedIn a : T Bool))
    (fun t => t.rename Empty.elim) d
  have g' : See none Empty.elim (closedIn q : T Bool) v := by
    rw [closedIn,renAsSub]
    exact g.instantiate (fun y => nomatch y)
  obtain ⟨_,r',w'⟩ := Rigidity.transfer u (fun y => nomatch y) z d' g'
  have r := Directed.Budget.map (sub (fill Y Y)) (fun t => t.subst (fun _ => .refl _)) r'
  rw [filled,closedSelf,closedSelf,closedSelf] at r
  exact ⟨_,r,w'.instantiate (fun x => nomatch x)⟩


theorem allTimes (a : ¬ Infinite F) :
    ∃ b, ∀ n ≥ b, ∀ J : Closed, Family F J →
      ∀ (H X Y : Closed) (v : View Empty) (k : Nat),
        Within k (action F n H J X) v → Within k (action F n H J Y) v := by
  obtain ⟨S,f,⟨b,h⟩,_⟩ := Dilation.start a
  refine ⟨b,fun n e J d H X Y v k p => ?_⟩
  obtain ⟨_,r⟩ := h n e
  exact exactTime (base (atAnchor a d f) r (eventual p)) p Y

theorem allViews (a : ¬ Infinite F) :
    ∃ b, ∀ n ≥ b, ∀ J : Closed, Family F J →
      ∀ X Y : Closed, Below (it F n (J ·ₗ X)) (it F n (J ·ₗ Y)) := by
  obtain ⟨b,h⟩ := allTimes a
  refine ⟨b,fun n e J d X Y H v p => ?_⟩
  obtain ⟨_,m⟩ := budget p
  exact eventual (h n e J d H X Y _ _ m)

theorem infinite (h : ∀ b, ∃ n ≥ b, ∃ J, Family F J ∧ ∃ X Y,
    ¬ Below (it F n (J ·ₗ X)) (it F n (J ·ₗ Y))) : Infinite F := by
  apply Classical.byContradiction
  intro a
  obtain ⟨b,u⟩ := allViews a
  obtain ⟨n,e,J,d,X,Y,m⟩ := h b
  exact m (u _ e J d X Y)


end FrontierResearch.UniformViews.Cone
