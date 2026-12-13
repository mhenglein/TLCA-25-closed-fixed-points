import FrontierResearch.DuplicationGroups.Width

/-! Present only the maps on closed fixed points and the literal list
    calculations as hypotheses. No transport of marked sites is assumed. -/
namespace FrontierResearch.DuplicationGroups.Transfer
open T Factor BohmSeed Bohm Generator AllPoints Probes FiniteIterates Width
open FixedDescent.Live (direct Batch collect padded)
local infixl:70 " ·ₗ " => T.app
variable {F G X H W : Closed} {c : Stages.Data} {p q : Closed → Closed}

structure Maps (F G : Closed) (p q : Closed → Closed) : Prop where
  down : ∀ X, Fixed G X → Fixed F (p X)
  up : ∀ Y, Fixed F Y → Fixed G (q Y)
  pCongr : ∀ {X Y}, Beta X Y → Beta (p X) (p Y)
  qCongr : ∀ {X Y}, Beta X Y → Beta (q X) (q Y)
  left : ∀ Y, Fixed F Y → Beta (p (q Y)) Y
  right : ∀ X, Fixed G X → Beta (q (p X)) X

theorem reflects (m : Maps F G p q) {X Y : Closed} (x : Fixed G X) (y : Fixed G Y)
    (h : Beta (p X) (p Y)) : Beta X Y :=
  (m.right X x).symm.trans ((m.qCongr h).trans (m.right Y y))

theorem infinite (m : Maps F G p q) (h : Infinite F) : Infinite G := by
  obtain ⟨u,f,d⟩ := h
  refine ⟨fun i => q (u i),fun i => m.up _ (f i),?_⟩
  intro i j w
  exact d i j ((m.left _ (f i)).symm.trans ((m.pCongr w).trans (m.left _ (f j))))

/-- The source classifier links projections of the target's actual tags. -/
theorem collapse (m : Maps (Stages.classifier c) G p q)
    (l : ∀ i, Beta (Stages.entry c i) (p (candidate G i)))
    (r : ∀ i, Beta (Stages.twice c i) (p (candidate G 0))) (i : Nat) :
    Beta (candidate G i) (candidate G 0) := by
  have a := fixedCandidate G i
  have b := fixedCandidate G 0
  apply reflects m a b
  exact (m.down _ a).symm.trans ((Beta.app .refl (l i).symm).trans
    ((Links.realize c i).trans ((Beta.app .refl (r i)).trans (m.down _ b))))

/-- The original tests and a simultaneous labelled template. The latter
    permits any number of separate groups with the same index. -/
theorem tests (h : ∀ i, Beta (candidate G i) X) (w : Beta W (H ·ₗ X)) :
    (∀ l, Batch (pad G U) G H (fun _ => direct) l W) ∧
    ∀ (j : Nat → Nat) (n : Nat), ∃ D, Red W D ∧ ∀ V, Red D V → Groups G H j n V := by
  constructor
  · intro l
    exact collect (s := fun i => H ·ₗ candidate G i) l (padded G H)
      (fun i _ => (Beta.app .refl (h i)).trans w.symm)
  intro j n
  have d := collisionAxes (F := G) (i := 0) (n := 1) (by decide) ((h 0).trans (h 1).symm)
  obtain ⟨b,u⟩ := d
  exact many (fixedCandidate G 0) u (fun k _ => (h (j k)).trans (h 0).symm)
    (w.trans (.app .refl (h 0).symm))

theorem obstruction (m : Maps (Stages.classifier c) G p q)
    (l : ∀ i, Beta (Stages.entry c i) (p (candidate G i)))
    (r : ∀ i, Beta (Stages.twice c i) (p (candidate G 0)))
    (h : Infinite (Stages.classifier c)) :
    Infinite G ∧ ∃ X, Fixed G X ∧ (∀ i, Beta (candidate G i) X) ∧
      ∀ H W, Beta W (H ·ₗ X) →
        (∀ l, Batch (pad G U) G H (fun _ => direct) l W) ∧
        ∀ (j : Nat → Nat) (n : Nat), ∃ D, Red W D ∧ ∀ V, Red D V → Groups G H j n V :=
  ⟨infinite m h,_,fixedCandidate G 0,collapse m l r,fun _ _ w => tests (collapse m l r) w⟩

/-- Two-sided identities on fixed points transfer by definable maps.
    Here the maps are given by actual closed functions. -/
theorem transport {P Q : Closed}
    (m : Maps F G (fun Z => P ·ₗ Z) (fun Z => Q ·ₗ Z))
    {b : T Bool} (x : Fixed F X) (h : Axes F X b) :
    ∃ a, Axes G (Q ·ₗ X) a := by
  let a := closedIn Q ·ₗ sub (fun k => closedIn P ·ₗ var k) b
  have read (Y Z : Closed) :
      sub (fill Y Z) a = Q ·ₗ sub (fill (P ·ₗ Y) (P ·ₗ Z)) b := by
    simp only [a,sub,closedSub,closedSelf,subSub]
    congr 2
    funext k; cases k <;> rfl
  refine ⟨a,?_⟩
  intro Y y
  rw [read,read]
  have g := h _ (m.down _ y)
  exact ⟨(m.qCongr ((betaFill .refl (m.left _ x) b).trans g.1)).trans (m.right Y y),
    (m.qCongr ((betaFill (m.left _ x) .refl b).trans g.2)).trans (m.right Y y)⟩

/-- The order-three transfer of identity only needs the two definable
    maps. Every tag attains one group and no fixed class admits two. -/
theorem identityBound {P Q : Closed}
    (m : Maps ident G (fun Z => P ·ₗ Z) (fun Z => Q ·ₗ Z)) :
    Infinite G ∧ (∀ i, Groups G ident (fun _ => i) 0 (ident ·ₗ candidate G i)) ∧
      ∀ X, Fixed G X → ∀ j W, Beta W X → ¬ Groups G ident j 1 W := by
  refine ⟨infinite m identityInfinite,single G ident,?_⟩
  intro Z z j W w g
  obtain ⟨b,h⟩ := extract g w
  have rev : Maps G ident (fun Z => Q ·ₗ Z) (fun Z => P ·ₗ Z) :=
    ⟨m.up,m.down,m.qCongr,m.pCongr,m.right,m.left⟩
  obtain ⟨a,u⟩ := transport rev z h
  exact noClosedAxes a (P ·ₗ Z) (P ·ₗ Z)
    (fun Y => (u _ (identFixed Y)).1) (fun Y => (u _ (identFixed Y)).2)

end FrontierResearch.DuplicationGroups.Transfer
