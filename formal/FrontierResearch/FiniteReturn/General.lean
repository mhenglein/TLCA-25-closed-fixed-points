import FrontierResearch.FiniteReturn.Delay

/-! A necessary quantitative condition on *arbitrary* returns. The
classifier and the maps are unrestricted closed terms. All costs count
parallel rounds from the left side of a comparison only. -/
namespace FrontierResearch.FiniteReturn.General
open T Slots Projection SwapLabels Directed.Budget
local infixl:70 " ·ₗ " => T.app
variable {C U V X Y F P a d : Closed} {i b : Nat}

def probe (V U : Closed) (b : Nat) := Directed.Delay.point (b+4) (assemble V U)

theorem expansion (V U X : Closed) :
    Red (assemble V U ·ₗ X) (enc (V ·ₗ X) (U ·ₗ X)) := by
  apply Red.trans Generator.fire
  simp only [encSub,sub,cancel]
  exact .refl

theorem fixed (V U : Closed) (b : Nat) :
    Fixed (after (assemble U V)) (probe V U b) :=
  (afterApply _ _).trans ((Beta.app .refl (assembleApply _ _ _)).trans
    ((swap _ _).trans ((assembleApply V U _).symm.trans (Directed.Delay.fixed _ _))))

theorem pay (p : Compare (i+b) (probe V U b) (enc a d)) :
    ∃ j, j < i ∧ Compare j (V ·ₗ probe V U b) a ∧ Compare j (U ·ₗ probe V U b) d := by
  obtain ⟨u,h⟩ := Delay.head a d
  have r : Compare 3 (enc a d) (lam u) := ⟨_,h,.refl⟩
  obtain ⟨_,l,z⟩ := p.right r
  obtain ⟨_,rfl,_⟩ := Shorten.binder z
  obtain ⟨j,e,t⟩ := Directed.Delay.spent l
  have m : Red _ (enc (V ·ₗ probe V U b) (U ·ₗ probe V U b)) :=
    (Directed.Delay.restart (b+4) (assemble V U)).trans (expansion V U _)
  exact ⟨j,by omega,Budget.slots (Compare.left ⟨_,t,(erase h).trans z⟩ m)⟩

theorem least {i : Nat} (p : Compare i X Y) :
    ∃ k, Compare k X Y ∧ ∀ j, j < k → ¬ Compare j X Y := by
  by_cases q : ∃ j, j < i ∧ Compare j X Y
  · obtain ⟨_,l,r⟩ := q
    exact least r
  · exact ⟨i,p,fun j l r => q ⟨j,l,r⟩⟩
termination_by i

/-- The terms in the target slots need not be data or even labels. -/
theorem gap (e : Beta (probe V U b) (enc a d)) :
    ∃ k, Compare k (V ·ₗ probe V U b) a ∧ Compare k (U ·ₗ probe V U b) d ∧
      ¬ Compare (k+b) (probe V U b) (enc a d) := by
  obtain ⟨_,p⟩ := compareIff.mp e
  obtain ⟨m,t,h⟩ := least p
  have mb : b < m := by
    by_cases a : m ≤ b
    · obtain ⟨_,lt,_⟩ := pay (i := 0) (Directed.Criteria.extend t (by omega))
      omega
    · omega
  have q : Compare (m-b+b) (probe V U b) (enc a d) := Directed.Criteria.extend t (by omega)
  obtain ⟨n,f,x,y⟩ := pay q
  exact ⟨n,x,y,h _ (by omega)⟩

theorem data (r : Realizes 1 C) (l : Laws C U V) (b : Nat) :
    InRange C (probe V U b) ∧ Fixed L (probe V U b) :=
  (afterIff (sufficient r l) _).mp (fixed V U b)

theorem two (r : Realizes 1 C) (l : Laws C U V) (b : Nat) :
    ∃ j : Fin 2, Beta (probe V U b) (pointAt C j) ∧
      ∃ k, Compare k (V ·ₗ probe V U b) (rep C j) ∧ Compare k (U ·ₗ probe V U b) (rep C j) ∧
        ¬ Compare (k+b) (probe V U b) (pointAt C j) := by
  obtain ⟨j,t⟩ := (restrictedIff r _).mp (data r l b)
  exact ⟨j,t,gap t⟩

/-- Even allowing a bounded extra cost on one side does not suffice to
recover an input comparison on all presentations of either fixed class. -/
theorem neither (r : Realizes 1 C) (l : Laws C U V) (b : Nat) :
    ∃ (X : Closed) (j : Fin 2) (k : Nat), Fixed (after (assemble U V)) X ∧ Beta X (pointAt C j) ∧
      Compare k (V ·ₗ X) (rep C j) ∧ Compare k (U ·ₗ X) (rep C j) ∧
      ¬ Compare (k+b) X (pointAt C j) := by
  obtain ⟨j,t,k,f,g,m⟩ := two r l b
  exact ⟨_,_,_,fixed _ _ _,t,f,g,m⟩

end FrontierResearch.FiniteReturn.General
