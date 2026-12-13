import FrontierResearch.DuplicationGroups.Slow

/-! The action of closed inverse maps is unique at every fixed input.
    Coverage is enough. No action on non-fixed inputs is prescribed. -/
namespace FrontierResearch.DuplicationGroups.Rigidity
open T Stages FiniteIterates Directed.Budget
open FrontierResearch.Canonical (outer data box inner expose)
local infixl:70 " ·ₗ " => T.app
variable {F G K P Q R S X Y Z : Closed}

/-- Coverage alone. No totality as a map of fixed classes is assumed. -/
def Covers (F G K : Closed) :=
  ∀ Y, Fixed G Y → ∃ X, Fixed F X ∧ Beta (K ·ₗ X) Y

theorem away (m : Choices.Menu) (h : Covers (outer (data m)) (outer (data m)) K)
    (y : Fixed (outer (data m)) Y) (off : ¬ Beta Y (entry (data m) 0))
    (z : Fixed (outer (data m)) Z) (eq : Beta (K ·ₗ Y) Z) : Beta Y Z := by
  have e : Beta Z (box (inner (data m) Z)) := z.symm.trans (expose _ _).par.sound
  obtain ⟨b,t⟩ := compareIff.mp e
  obtain ⟨_,x,l⟩ := h _ (Slow.fixed (data m) b)
  exact Slow.forced m x y off t l eq

theorem preimage (m : Choices.Menu) (h : Covers (outer (data m)) (outer (data m)) K)
    (y : Fixed (outer (data m)) Y) (z : Fixed (outer (data m)) Z)
    (eq : Beta (K ·ₗ Y) Z) : Beta Y Z := by
  have a := (FrontierResearch.Canonical.leftChoice m 0).fixed
  obtain ⟨U,u,p⟩ := h _ a
  have b : Beta U (entry (data m) 0) := by
    by_cases off : Beta U (entry (data m) 0)
    · exact off
    · exact away m h u off a p
  by_cases e : Beta Y (entry (data m) 0)
  · exact (e.trans p.symm).trans ((Beta.app .refl (b.trans e.symm)).trans eq)
  · exact away m h y e z eq

/-- A closed term whose image on fixed inputs covers all C022 fixed
    classes acts as the identity on all those inputs. -/
theorem rigid (m : Choices.Menu) (h : Covers (outer (data m)) (outer (data m)) K)
    (y : Fixed (outer (data m)) Y) : Beta (K ·ₗ Y) Y := by
  obtain ⟨_,x,t⟩ := h _ y
  exact (Beta.app .refl (preimage m h x y t).symm).trans t

def compose (P Q : Closed) := lam (w P ·ₗ (w Q ·ₗ var none))

theorem value (P Q Y : Closed) : Beta (compose P Q ·ₗ Y) (P ·ₗ (Q ·ₗ Y)) := by
  apply Beta.root.trans
  simp only [sub,w,plug,cancel]
  exact .refl

theorem inverse (m : Choices.Menu) (p : Covers G (outer (data m)) P)
    (q : Covers (outer (data m)) G Q) (y : Fixed (outer (data m)) Y) :
    Beta (P ·ₗ (Q ·ₗ Y)) Y := by
  have k : Covers (outer (data m)) (outer (data m)) (compose P Q) := by
    intro Z z
    obtain ⟨U,u,a⟩ := p Z z
    obtain ⟨V,v,b⟩ := q U u
    exact ⟨_,v,(value P Q V).trans ((Beta.app .refl b).trans a)⟩
  exact (value _ _ _).symm.trans (rigid m k y)

theorem unique (m : Choices.Menu) (p : Covers G (outer (data m)) P)
    (r : Covers G (outer (data m)) R) (q : Covers (outer (data m)) G Q)
    (x : Fixed G X) : Beta (P ·ₗ X) (R ·ₗ X) := by
  obtain ⟨_,y,e⟩ := q X x
  exact (Beta.app .refl e.symm).trans ((inverse m p q y).trans
    ((inverse m r q y).symm.trans (.app .refl e)))

theorem down (h : Transfer.Maps F G (fun a => P ·ₗ a) (fun a => Q ·ₗ a)) :
    Covers G F P := fun _ y => ⟨_,h.up _ y,h.left _ y⟩

theorem up (h : Transfer.Maps F G (fun a => P ·ₗ a) (fun a => Q ·ₗ a)) :
    Covers F G Q := fun _ x => ⟨_,h.down _ x,h.right _ x⟩

theorem both (m : Choices.Menu)
    (u : Transfer.Maps (outer (data m)) G (fun a => P ·ₗ a) (fun a => Q ·ₗ a))
    (v : Transfer.Maps (outer (data m)) G (fun a => R ·ₗ a) (fun a => S ·ₗ a)) :
    (∀ X, Fixed G X → Beta (P ·ₗ X) (R ·ₗ X)) ∧
      ∀ Y, Fixed (outer (data m)) Y → Beta (Q ·ₗ Y) (S ·ₗ Y) := by
  have a : ∀ X, Fixed G X → Beta (P ·ₗ X) (R ·ₗ X) :=
    fun _ x => unique m (down u) (down v) (up u) x
  refine ⟨a,fun Y y => ?_⟩
  exact (v.right _ (u.up _ y)).symm.trans
    (v.qCongr ((a _ (u.up _ y)).symm.trans (u.left _ y)))

/-- In particular this is the same padded candidate under both maps. -/
theorem sameIndex (m : Choices.Menu)
    (u : Transfer.Maps (outer (data m)) G (fun a => P ·ₗ a) (fun a => Q ·ₗ a))
    (v : Transfer.Maps (outer (data m)) G (fun a => R ·ₗ a) (fun a => S ·ₗ a)) (i : Nat) :
    Fixed (outer (data m)) (P ·ₗ candidate G i) ∧
    Fixed (outer (data m)) (R ·ₗ candidate G i) ∧
    Beta (P ·ₗ candidate G i) (R ·ₗ candidate G i) :=
  ⟨u.down _ (fixedCandidate G i),v.down _ (fixedCandidate G i),
    (both m u v).1 _ (fixedCandidate G i)⟩

theorem indices (m : Choices.Menu)
    (u : Transfer.Maps (outer (data m)) G (fun a => P ·ₗ a) (fun a => Q ·ₗ a))
    (v : Transfer.Maps (outer (data m)) G (fun a => R ·ₗ a) (fun a => S ·ₗ a)) (i j : Nat) :
    Beta (P ·ₗ candidate G i) (R ·ₗ candidate G j) ↔ i = j := by
  have e := (sameIndex m u v j).2.2
  exact ⟨fun h => ((Distinct.projected m u).2 i j).mp (h.trans e.symm),
    fun h => (((Distinct.projected m u).2 i j).mpr h).trans e⟩

/-- Literal seed equality is also sufficient, even across programs. -/
theorem sameCandidate {i j : Nat} (h : Width.token F i = Width.token G j) :
    candidate F i = candidate G j := by
  obtain ⟨rfl,d⟩ := Across.readToken h
  change Width.token F i ·ₗ BohmSeed.tag i ·ₗ Factor.run ·ₗ _ =
    Width.token G i ·ₗ BohmSeed.tag i ·ₗ Factor.run ·ₗ _
  rw [h,d]

theorem exactSeed (m : Choices.Menu)
    (u : Transfer.Maps (outer (data m)) F (fun a => P ·ₗ a) (fun a => Q ·ₗ a))
    (v : Transfer.Maps (outer (data m)) G (fun a => R ·ₗ a) (fun a => S ·ₗ a)) (i j : Nat) :
    Beta (P ·ₗ candidate F i) (R ·ₗ candidate G j) ↔ Width.token F i = Width.token G j := by
  refine ⟨Across.token m u v,fun h => ?_⟩
  have k := Across.sameProgram h
  have d : Covers F (outer (data m)) R := by
    intro Y y
    obtain ⟨Z,z,w⟩ := down v Y y
    exact ⟨Z,(Beta.app k .refl).trans z,w⟩
  have a := unique m (down u) d (up u) (fixedCandidate F i)
  exact a.trans (.app .refl (by rw [sameCandidate h]; exact .refl))

end FrontierResearch.DuplicationGroups.Rigidity
