import FrontierResearch.FiniteIterates
import FrontierResearch.Directed.Criteria
import FrontierResearch.Links

namespace FrontierResearch.DeedBox.Collision
open T Factor BohmSeed Bohm Recurrence Generator AllPoints Probes FiniteIterates Tail
local infixl:70 " •ₗ " => T.app
variable {G F H X Y W : Closed} {i j : Nat}

/-- The other seed can be replaced by the first BEFORE tracking. -/
theorem single (eq : Beta (sol G i) (sol G j)) (ne : i ≠ j)
    (f : Fixed G X) (b : Beta (H •ₗ X) W) (a : Avoids (compile G) i W) :
    settles G H W := by
  obtain ⟨k,u⟩ := axes eq ne
  obtain ⟨v,t⟩ := u k (Nat.le_refl _)
  let c := closedIn H •ₗ v
  have obs (s : Bool → Closed) : sub s c = H •ₗ sub s v := by
    unfold c; rw [sub,closedSub,closedSelf]
  have l : Beta (sub (fill X (sol G i)) c) W := by
    rw [obs]
    exact (Beta.app .refl ((betaFill .refl eq v).trans
      ((t X).1.trans (fixedIter f _)))).trans b
  have r : Beta (sub (fill (sol G i) X) c) W := by
    rw [obs]
    exact (Beta.app .refl ((t X).2.trans (fixedIter f _))).trans b
  have d : deep G X := fun n => ⟨X,fixedIter f n⟩
  obtain ⟨m,q⟩ := uniformCut d l r a a
  refine ⟨m+(k+1),?_⟩
  intro y
  have z := q y
  rw [obs] at z
  rw [Injective.itAdd]
  exact (Beta.app .refl ((betaFill .refl eq v).trans (t _).1).symm).trans z

def code (F : Closed) := compile (pad F U)

/-- For any varying observer, each collided index is individually
    unavoidable in every representative of every fixed output. -/
theorem mandatory (eq : Beta (candidate F i) (candidate F j)) (ne : i ≠ j)
    (d : varies F H) (f : Fixed F X) (b : Beta (H •ₗ X) W) :
    ¬ Avoids (code F) i W := by
  intro a
  obtain ⟨n,q⟩ := single eq ne (padFixed U f) b a
  have h (y : Closed) : Beta (H •ₗ Injective.it F n y) W :=
    (Beta.app .refl (Injective.itCongr (constApply F U).symm n .refl)).trans (q y)
  obtain ⟨x,y,e⟩ := d n
  exact e ((h x).trans (h y).symm)

theorem variesOfPair (f : Fixed F X) (g : Fixed F Y)
    (e : ¬ Beta (H •ₗ X) (H •ₗ Y)) : varies F H := by
  intro n
  refine ⟨X,Y,fun z => e ?_⟩
  exact (Beta.app .refl (fixedIter f n).symm).trans
    (z.trans (.app .refl (fixedIter g n)))

def Retained (F : Closed) (i : Nat) (W : Closed) :=
  ∃ D, Red W D ∧ ∀ V, Red D V → ¬ Lacks (code F) i V

theorem retain (a : ¬ Avoids (code F) i W) : Retained F i W := by
  apply Classical.byContradiction
  intro h
  apply a
  intro D r
  apply Classical.byContradiction
  exact fun k => h ⟨D,r,fun V v l => k ⟨V,v,l⟩⟩

def Collapse (F : Closed) := ∀ i, Beta (candidate F i) (candidate F 0)

theorem allSeeds (p : Collapse F) (d : varies F H)
    (f : Fixed F X) (b : Beta (H •ₗ X) W) (i : Nat) : Retained F i W :=
  retain (mandatory ((p i).trans (p (i+1)).symm) (Nat.ne_of_lt (Nat.lt_succ_self i)) d f b)

open Stages Directed.Criteria Directed.Separate Directed.Project

structure Table (c : Stages.Data) : Prop where
  law : Equation c
  first : ∀ k, Beta (entry c k) (candidate (classifier c) k)
  second : ∀ k, Beta (twice c k) (candidate (classifier c) 0)

theorem collapse {c : Stages.Data} (t : Table c) : Collapse (classifier c) := by
  intro i
  exact (fixedCandidate _ i).symm.trans ((Beta.app .refl (t.first i).symm).trans
    ((Links.realize c i).trans ((Beta.app .refl (t.second i)).trans (fixedCandidate _ 0))))

theorem missed {c : Stages.Data} (t : Table c) :
    ∃ s : Nat → Closed, (∀ n, Fixed (classifier c) (s n)) ∧
      (∀ n m, Beta (s n) (s m) → n = m) ∧
      ∀ n i, ¬ Beta (s n) (candidate (classifier c) i) := by
  obtain ⟨_,h⟩ := openCover t.law
  obtain ⟨s,f,e,o⟩ := escape h
  exact ⟨s,f,e,fun n i b => o n _ ⟨i,Or.inl rfl⟩ (b.trans (t.first i).symm)⟩

/-- Join finitely many persistent tails, without requiring a bound
    independent of the chosen list. -/
theorem simultaneously (l : List Nat) (r : ∀ i ∈ l, Retained F i W) :
    ∃ D, Red W D ∧ ∀ V, Red D V → ∀ i ∈ l, ¬ Lacks (code F) i V := by
  induction l with
  | nil => exact ⟨_,.refl,by simp⟩
  | cons i l ih =>
    obtain ⟨A,u,a⟩ := r i (by simp)
    obtain ⟨B,v,b⟩ := ih (fun j m => r j (List.mem_cons_of_mem _ m))
    obtain ⟨D,s,t⟩ := u.confluent v
    refine ⟨D,u.trans s,?_⟩
    intro V p j m
    rcases List.mem_cons.mp m with rfl | e
    · exact a _ (s.trans p)
    · exact b _ (t.trans p) _ e

theorem finiteBatch (d : varies F H) (f : Fixed F X) (b : Beta (H •ₗ X) W)
    (l : List Nat) (p : ∀ i ∈ l, ∃ j, i ≠ j ∧ Beta (candidate F i) (candidate F j)) :
    ∃ D, Red W D ∧ ∀ V, Red D V → ∀ i ∈ l, ¬ Lacks (code F) i V := by
  apply simultaneously
  intro i m
  obtain ⟨j,n,e⟩ := p i m
  exact retain (mandatory e n d f b)

/-- The identity separates infinitely many missed outputs, even though
    every finite batch of the original seeds persists in each of them. -/
theorem obstruction {c : Stages.Data} (t : Table c) :
    Collapse (classifier c) ∧
    ∃ s : Nat → Closed, (∀ n, Fixed (classifier c) (s n)) ∧
      (∀ n m, Beta (ident •ₗ s n) (ident •ₗ s m) → n = m) ∧
      (∀ n i, ¬ Beta (s n) (candidate (classifier c) i)) ∧
      ∀ H, varies (classifier c) H → ∀ X, Fixed (classifier c) X →
      ∀ W, Beta (H •ₗ X) W → ∀ l : List Nat,
      ∃ D, Red W D ∧ ∀ V, Red D V → ∀ i ∈ l, ¬ Lacks (code (classifier c)) i V := by
  obtain ⟨s,f,e,o⟩ := missed t
  refine ⟨collapse t,s,f,fun n m h =>
    e n m ((identFixed _).symm.trans (h.trans (identFixed _))),o,?_⟩
  intro H d X x W w l
  exact simultaneously l (fun i _ => allSeeds (collapse t) d x w i)

/-- Persistence is not sufficient for variation. A constant observer
    can return the very same output as the identity at one point. -/
theorem constantControl {c : Stages.Data} (t : Table c) :
    ∃ H, (∀ X Y : Closed, Beta (H •ₗ X) (H •ₗ Y)) ∧
      ∀ X W : Closed, Beta (H •ₗ X) W → ∀ i, Retained (classifier c) i W := by
  obtain ⟨s,f,e,_⟩ := missed t
  have d : varies (classifier c) ident :=
    variesOfPair (f 0) (f 1) (fun h => Nat.zero_ne_one
      (e _ _ ((identFixed _).symm.trans (h.trans (identFixed _)))))
  refine ⟨const (s 0),fun x y => (constApply _ x).trans (constApply _ y).symm,?_⟩
  intro x w b i
  exact allSeeds (collapse t) d (f 0)
    ((identFixed _).trans ((constApply _ x).symm.trans b)) i

end FrontierResearch.DeedBox.Collision
