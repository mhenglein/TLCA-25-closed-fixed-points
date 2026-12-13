import FrontierResearch.DuplicationGroups.Bilateral

/-! A collision would provide two edited paths from a prescribed pair
    of fixed points to a common endpoint. Use a C022 escape and entry
    zero as those points. No preservation of tags by the maps is needed. -/
namespace FrontierResearch.DuplicationGroups.Distinct
open T Factor BohmSeed Bohm Generator AllPoints FiniteIterates Stages
open FixedDescent.Bridge (Bridge endpointIff)
open FrontierResearch.Canonical (outer data)
local infixl:70 " ·ₗ " => T.app
variable {F X Y Z P Q : Closed} {i j : Nat}

theorem triple (h : Views.Agree (candidate F i) X) :
    Rows.Triple (Exclusion.rule F X i h) := by
  intro A
  exact ⟨_,rfl⟩

/-- Rule out a simultaneous change on each side followed by a β-join. -/
theorem exclude (m : Choices.Menu) (t : Closed) (g : Membership.Good (data m) Z)
    (x : Fixed F X) (y : Fixed F Y)
    (u : Views.Agree (candidate F i) X) (v : Views.Agree (candidate F j) Y) :
    ¬ Bridge (pad F U) i j X Y (Escapes.point (data m) t) Z := by
  intro h
  obtain ⟨_,_,_,_,_,a,b,d,e,p,q⟩ := (endpointIff (padFixed U x) (padFixed U y)).mp h
  obtain ⟨_,w⟩ := Exclusion.changed v d
  obtain ⟨_,z⟩ := Exclusion.changed u e
  exact Bilateral.disjoint m (triple v) (triple u) t g
    (Jump.trans (Jump.beta _ a) (.step w (Jump.beta _ p)))
    (Jump.trans (Jump.beta _ b) (.step z (Jump.beta _ q)))

/-- The fixed targets in the image may be transported by any pair
    of closed inverse maps on fixed classes. The indices may agree. -/
theorem noBridge (m : Choices.Menu)
    (iso : Transfer.Maps (outer (data m)) F (fun a => P ·ₗ a) (fun a => Q ·ₗ a))
    (i j : Nat) (t : Closed) :
    ¬ Bridge (pad F U) i j (Q ·ₗ Escapes.point (data m) t) (Q ·ₗ entry (data m) 0)
        (Escapes.point (data m) t) (entry (data m) 0) := by
  have x := iso.up _ (Escapes.fixed (data m) t)
  have y := iso.up _ (FrontierResearch.Canonical.leftChoice m 0).fixed
  exact exclude m t ((Membership.lists _).first 0) x y
    (Exclusion.observe iso (fixedCandidate F i) x) (Exclusion.observe iso (fixedCandidate F j) y)

theorem distinct (m : Choices.Menu)
    (iso : Transfer.Maps (outer (data m)) F (fun a => P ·ₗ a) (fun a => Q ·ₗ a))
    (i j : Nat) (h : Beta (candidate F i) (candidate F j)) : i = j := by
  by_cases ne : i = j
  · exact ne
  have x := Escapes.fixed (data m) ident
  have y := (FrontierResearch.Canonical.leftChoice m 0).fixed
  exact (noBridge m iso i j ident (FixedDescent.Bridge.collision h ne
    (padFixed U (iso.up _ x)) (padFixed U (iso.up _ y)) (iso.left _ x) (iso.left _ y))).elim

/-- The literal projections are closed fixed points, with equality
    of their beta classes exactly equality of their indices. -/
theorem projected (m : Choices.Menu)
    (iso : Transfer.Maps (outer (data m)) F (fun a => P ·ₗ a) (fun a => Q ·ₗ a)) :
    (∀ i, Fixed (outer (data m)) (P ·ₗ candidate F i)) ∧
      ∀ i j, Beta (P ·ₗ candidate F i) (P ·ₗ candidate F j) ↔ i = j := by
  refine ⟨fun i => iso.down _ (fixedCandidate _ i),?_⟩
  intro i j
  exact ⟨fun e => distinct m iso i j
    (Transfer.reflects iso (fixedCandidate _ _) (fixedCandidate _ _) e),by rintro rfl; exact .refl⟩

theorem direct (m : Choices.Menu) (i j : Nat) :
    Beta (candidate (outer (data m)) i) (candidate (outer (data m)) j) ↔ i = j :=
  ⟨distinct m (Membership.identity _) i j,by rintro rfl; exact .refl⟩

/-- A two-sided identity on the fixed inputs would give the forbidden
    bridge even with just one tag. Nothing is required of b off the axes. -/
theorem noAxes (m : Choices.Menu)
    (iso : Transfer.Maps (outer (data m)) F (fun a => P ·ₗ a) (fun a => Q ·ₗ a))
    (i : Nat) (b : T Bool) : ¬ Width.Axes F (candidate F i) b := by
  intro h
  let D := Escapes.point (data m) ident
  let C := entry (data m) 0
  have d := Escapes.fixed (data m) ident
  have c := (FrontierResearch.Canonical.leftChoice m 0).fixed
  have x := iso.up D d
  have y := iso.up C c
  let v : T Bool := closedIn P ·ₗ b
  have left : Beta (sub (fill (Q ·ₗ D) (candidate F i)) v) D := by
    simp only [v,sub,closedSub,closedSelf]
    exact (iso.pCongr (h _ x).1).trans (iso.left _ d)
  have right : Beta (sub (fill (Q ·ₗ C) (candidate F i)) (rev v)) C := by
    rw [revSub]
    simp only [v,sub,closedSub,closedSelf]
    exact (iso.pCongr (h _ y).2).trans (iso.left _ c)
  have a := FixedDescent.Bridge.replay (F := pad F U) (j := i) (padFixed U y) left
  have e := FixedDescent.Bridge.replay (F := pad F U) (j := i) (padFixed U x) right
  rw [revSub] at e
  exact noBridge m iso i i ident ⟨_,a,e⟩

/-- Two labels already contradict the two-sided identity test, even if
    both request the same index. No condition on W is needed. -/
theorem atMostOne (m : Choices.Menu)
    (iso : Transfer.Maps (outer (data m)) F (fun a => P ·ₗ a) (fun a => Q ·ₗ a))
    (j : Nat → Nat) (n : Nat) (W : Closed) : ¬ Width.Groups F ident j (n+1) W := by
  intro h
  have d : Width.Groups F ident j 1 W := by
    obtain ⟨t,u,v⟩ := h
    exact ⟨t,u,fun a e => v a (by omega)⟩
  have w := (Width.index d (a := 0) (by decide)).trans (identFixed _)
  obtain ⟨b,p⟩ := Width.extract d w
  exact noAxes m iso _ b p

theorem sharp (m : Choices.Menu)
    (iso : Transfer.Maps (outer (data m)) F (fun a => P ·ₗ a) (fun a => Q ·ₗ a)) :
    (∀ i, Width.Groups F ident (fun _ => i) 0 (ident ·ₗ candidate F i)) ∧
      ∀ j n W, ¬ Width.Groups F ident j (n+1) W :=
  ⟨Width.single F ident,atMostOne m iso⟩

/-- The sharp bound also holds with the projection as observer.
    Wrap a hypothetical two-group term in the lift. -/
theorem projectedSharp (m : Choices.Menu)
    (iso : Transfer.Maps (outer (data m)) F (fun a => P ·ₗ a) (fun a => Q ·ₗ a)) :
    (∀ i, Width.Groups F P (fun _ => i) 0 (P ·ₗ candidate F i)) ∧
      ∀ j n W, ¬ Width.Groups F P j (n+1) W := by
  refine ⟨Width.single F P,?_⟩
  intro j n W h
  apply atMostOne m iso j n (Q ·ₗ W)
  obtain ⟨t,d,u⟩ := h
  refine ⟨closedIn Q ·ₗ t,by rw [sub,closedSub,closedSelf,d],?_⟩
  intro a e Z z
  rw [sub,closedSub,closedSelf]
  exact (iso.qCongr (u a e Z z)).trans ((iso.right Z z).trans (identFixed _).symm)

/-- The entire projected sequence lies beyond the two displayed families. -/
theorem further (m : Choices.Menu)
    (iso : Transfer.Maps (outer (data m)) F (fun a => P ·ₗ a) (fun a => Q ·ₗ a)) :
    let C := outer (data m)
    let s := fun i => P ·ₗ candidate F i
    (∀ i, Fixed C (s i)) ∧ (∀ i j, Beta (s i) (s j) ↔ i = j) ∧
      (∀ i H, Choices.Fpc H → ¬ Beta (s i) (H ·ₗ C)) ∧
      ∀ i t, ¬ Beta (s i) (Escapes.point (data m) t) :=
  ⟨(projected m iso).1,(projected m iso).2,fun i _ h => Membership.canonical m iso i h,
    Escapes.outside m iso⟩

/-- A bridge is possible for another pair of *distinct* points of
    the very same program. The test depends on choosing the two targets. -/
theorem control (m : Choices.Menu)
    (iso : Transfer.Maps (outer (data m)) F (fun a => P ·ₗ a) (fun a => Q ·ₗ a))
    (i j : Nat) (ne : i ≠ j) :
    let X := candidate F j
    let Y := candidate F i
    Fixed F X ∧ Fixed F Y ∧ ¬ Beta X Y ∧ Bridge (pad F U) i j X Y X Y :=
  ⟨fixedCandidate _ _,fixedCandidate _ _,fun h => ne (distinct m iso _ _ h.symm),
    FixedDescent.Bridge.tagged i j (padFixed U (fixedCandidate _ _))⟩

end FrontierResearch.DuplicationGroups.Distinct
