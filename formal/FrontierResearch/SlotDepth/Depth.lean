import FrontierResearch.SlotDepth.Meet

/-! Cut the two marked recursions at a common depth. A single overlap
at a point with arbitrarily deep preimages supplies both masks. -/
namespace FrontierResearch.SlotDepth.Depth
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes Slots FiniteIterates FiniteSections.Live Frame
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (it itSub)
open FiniteSections.Tag (changed cong)
variable {B : Type} {e : Program} {f : A → B} {g : Nat → B}
variable {m : T A} {l : T B} {c : T Unit}

theorem carry (h : Track e i f g m l) (r : Prefix m) : Prefix l := by
  induction r generalizing B with
  | raw => exact simple (Carry.raw h)
  | layer _ ih =>
    cases h with
    | abs p =>
      cases p with
      | ap u v =>
        cases u
        exact .layer (ih v)

def At (F : Closed) (c : T Unit) (k : Nat) :=
  Reaches (useAt c (it (closedIn F) k (var ())))

theorem cut (h : Reaches (useAt c (sol F i))) : ∃ k, At F c (k+1) := by
  obtain ⟨_,p,r⟩ := h
  have m : Track (compile F) i Empty.elim id (useAt c (sol F i))
      (useAt c (readSeed F i (var 0))) :=
    trackSub (fun _ => tracked _ _) _
  obtain ⟨_,d,k,q⟩ := m.red p
  have t := q _ (nestChain _ _ (openPack (var ())) (Nat.le_refl k))
  rw [changed,readSeedSub,sub,Nat.sub_zero] at t
  have y := (cong c (OpenProbe.Cut.power F i k (var ()))).symm.trans t
  exact ⟨k,Reaches.move ⟨_,.refl,(carry d r).subst _⟩ y⟩

theorem usePower (h : At F c k) (z : T A) :
    Reaches (useAt c (it (closedIn F) k z)) := by
  have t := Reaches.subst h (fun _ => z)
  rw [changed,itSub,closedSub,sub] at t
  exact t

theorem higher (h : At F c k) (d : k ≤ n) (z : T A) :
    Reaches (useAt c (it (closedIn F) n z)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le d
  rw [Nat.add_comm,splitIt]
  exact usePower h _

theorem atDeep (h : At F c k) (d : deep F X) : Reaches (useAt c X) := by
  obtain ⟨t,e⟩ := d k
  have a := usePower h t
  rw [closedSelf] at a
  exact a.move (cong c e.symm)

theorem liftPower (h : Reaches (useAt c (it F k omegaTerm))) : At F c k := by
  apply Frame.lift
  rw [changed,itSub,closedSub,sub]
  have a := h.subst (fun x => var (Empty.elim x : Unit))
  rw [changed,← renAsSub] at a
  change Reaches (useAt c (it (closedIn F) k (closedIn omegaTerm)))
  rw [weakenIt]
  exact a

theorem overlay {v : T Bool} (p : deep F X)
    (l : At F (keepLeft v X) i) (r : At F (keepRight v X) j) :
    ∃ k, ∀ x y : Closed, Reaches (sub (fill (it F k x) (it F k y)) v) := by
  let k := max i j
  obtain ⟨t,g⟩ := p k
  let m := sub (fill (it (closedIn F) k (var false)) (it (closedIn F) k (var true))) v
  have left : Mask false m (sub (fill (closedIn t) (var true)) m) :=
    Mask.inst _ _ _ (by intro z h; cases z <;> first | contradiction | rfl)
  have right : Mask true m (sub (fill (var false) (closedIn t)) m) :=
    Mask.inst _ _ _ (by intro z h; cases z <;> first | contradiction | rfl)
  have e : Beta (it (closedIn F : T Bool) k (closedIn t)) (closedIn X) := by
    rw [weakenIt]; exact weaken g Empty.elim
  have a : Reaches (sub (fill (closedIn t) (var true)) m) := by
    have u := higher l (Nat.le_max_left i j) (var true)
    rw [lsub] at u
    unfold m
    simp only [subFill,itSub,closedSub,sub]
    exact u.move (betaFill e .refl _)
  have b : Reaches (sub (fill (var false) (closedIn t)) m) := by
    have u := higher r (Nat.le_max_right i j) (var false)
    rw [rsub] at u
    unfold m
    simp only [subFill,itSub,closedSub,sub]
    exact u.move (betaFill .refl e _)
  refine ⟨k,?_⟩
  intro x y
  have t := (Meet.perpendicular left right (by decide) a b).subst (fill x y)
  unfold m at t
  simp only [subFill,itSub,closedSub,closedSelf,sub] at t
  exact t

end FrontierResearch.SlotDepth.Depth
