import FrontierResearch.AnchorRows.Support
import FrontierResearch.TheoryReturn.Exact

/-! Invariant tests on pairs. The two literal data tags can be read
    even with one additional slot equation. The new tags only have
    to preserve the test on their printed arguments. Adapted from
    TheoryReturn.Wide, using both chain length and endpoint size. -/
namespace FrontierResearch.AnchorRows.Invariant
open T Factor Slots SwapLabels Projection LiteralReturn SuffixReturn.Rules TheoryReturn.Anchors
open Stages Recurrence Pins Table TheoryReturn TheoryReturn.Edge TheoryReturn.Path
open TheoryReturn.Read (same boxMeet impossible)
open TheoryReturn.Wide (Basic frame apart noNormal)
open Injective (box)
local infixl:70 " ·ₗ " => T.app

structure Marks (c : Data) where
  term : Address → Closed
  norm : ∀ i, normal (term i) = true
  away : ∀ i, term i ≠ ident
  lastEq : ∀ i, Beta (last c i) (term i)

structure Test (g : Rule) (b : Frame) (h : Pair → Int) : Prop where
  respect : ∀ {p q}, E p q → h p = h q
  rev : ∀ p, h p.swap = h p
  rawEq : ∀ {p q : Pair}, Eqn b p.1 q.1 → Eqn b p.2 q.2 → h p = h q
  compat : ∀ {X Y p q}, g X p → g Y q → Eqn b X Y → h p = h q

variable {c : Data} {p q t : Pair} {g : Rule} {h : Pair → Int} {X Y P Q M N : Closed}
  {n k : Nat} {b : Frame}
variable (m : Marks c) (x : Basic M) (y : Basic N)

theorem avoids {i : Address} (z : Basic X) (u : Beta X (m.term i)) : False := by
  rcases z with a|rfl
  · obtain ⟨_,l,r⟩ := churchRosser.mp u
    cases Rigid.eq (normalRigid (m.norm i)) r
    have w := OpenLabels.Parts.closedHead (m.norm i)
    generalize m.term i = v at l w
    cases v with
    | lam => exact a _ l
    | var | app => cases w
  · exact m.away i (rigidBeta (normalRigid (m.norm _)) (normalRigid (by rfl)) u.symm)

include x y in
theorem safe {i : Address} {u v j k : Closed} (e : Slot (frame c M N t) u v j k) :
    ¬ Beta v (m.term i) := by
  intro w
  have danger {p : Pair} (a : Lit (lab c p) v) : False := by
    obtain ⟨_,l,r⟩ := churchRosser.mp w
    cases Rigid.eq (normalRigid (m.norm i)) r
    exact noNormal (p := p) (a.red.trans l) (m.norm _)
  rcases e with (a|a)|(a|a)
  · exact avoids m y (a.2.1.red.sound.trans w)
  · exact avoids m x (a.1.red.sound.trans w)
  · exact danger a.2.2.2
  · exact danger a.2.2.1

def Prior (c : Data) (b : Frame) (h : Pair → Int) (n : Nat) :=
  ∀ {i}, i < n → ∀ {p q : Pair} {X Y : Closed},
    Red (lab c p) X → Red (lab c q) Y → Chain b i X Y → h p = h q
def Less (c : Data) (b : Frame) (h : Pair → Int) (n k : Nat) :=
  ∀ {p q : Pair}, Stops.Below b n (lab c p) (lab c q) k → h p = h q

variable (z : Test g (frame c M N t) h) (early : Prior c (frame c M N t) h n)
include x y z early

theorem reaches (l : Red (lab c p) P) (e : Boundary.Reach (frame c M N t) n P Q) :
    h p = h t := by
  obtain ⟨_,lt,_,_,_,_,a,_,(w|w)|(w|w)⟩ := e
  · exact (apart (p := p) x l w.1.red a).elim
  · exact (apart (p := p) y l w.2.1.red a).elim
  · exact early lt l w.2.2.1.red a
  · exact (early lt l w.2.2.2.red a).trans (z.rev t)

theorem front (d : Stops.Below (frame c M N t) n (Z c p) (Z c q) k)
    (ih : Less c (frame c M N t) h n k) : h p = h q := by
  obtain ⟨_,_,l,r,a,lt⟩ := d
  obtain ⟨_,_,i,_,s⟩ := (Shape.raw _ _).follow l
  obtain ⟨_,_,j,_,w⟩ := (Shape.raw _ _).follow r
  rcases Boundary.eitherEnd s w a with ⟨e,_⟩|⟨u,v⟩
  · exact ih ⟨_,_,i,j,e,Nat.lt_trans (TwoClasses.Return.shapeSize s).1 lt⟩
  · exact (reaches x y z early (p := p) i u).trans (reaches x y z early (p := q) j v).symm

theorem tag (l : Stop c g p P) (r : Stop c g q Q) (a : Chain (frame c M N t) n P Q)
    (ih : Less c (frame c M N t) h n (nodes P)) : h p = h q := by
  cases l <;> rename_i u <;> cases r <;> rename_i v <;>
    obtain ⟨e,w⟩ := Stops.tagBelow u v a <;> try contradiction
  · obtain ⟨_,_,i,j,f,_⟩ := w
    obtain ⟨s,t⟩ := boxMeet ⟨_,_,i,j,f⟩
    exact z.rawEq (Exact.sound s) (Exact.sound t)
  · exact front x y z early w ih
  · rw [← z.rev p,← z.rev q]
    exact front x y z early w ih
  · obtain ⟨_,_,i,j,f,_⟩ := w
    exact z.compat (by assumption) (by assumption) (Exact.sound ⟨_,_,i,j,f⟩)
  · obtain ⟨_,_,i,j,f,_⟩ := w
    rw [← z.rev p,← z.rev q]
    exact z.compat (by assumption) (by assumption) (Exact.sound ⟨_,_,i,j,f⟩)

omit x y z early in
theorem clear (e : Stop c g p P) {a b' : Closed} (a' : Chain b n P (a ·ₗ b')) : False := by
  obtain ⟨_,_,rfl⟩ := Table.boxed e
  exact impossible a' (PairedReturn.Read.boxClear _ _)

variable (d : Tape c g)
include m

theorem step (ih : Less c (frame c M N t) h n k)
    (a : Source c X) (b : Source c Y) (l : Red X P) (r : Red Y Q)
    (e : Chain (frame c M N t) n P Q) (lt : nodes P < k) : h (d.assign X) = h (d.assign Y) := by
  rcases Table.split d a l with ⟨i,_,_,rfl,rfl,u⟩ | u <;>
    rcases Table.split d b r with ⟨j,_,_,rfl,rfl,v⟩ | v
  · have f := Stops.pending (m.norm i) (safe m x y) (u.sound.symm.trans (m.lastEq i)) e
    obtain ⟨_,_,l,r,k⟩ := (show Meet _ n _ _ from ⟨_,_,u,v,f⟩).change (m.lastEq i) (m.lastEq j)
    cases Rigid.eq (normalRigid (m.norm i)) l
    cases Rigid.eq (normalRigid (m.norm j)) r
    have eq := same k (m.norm i)
    cases d.number ((m.lastEq i).trans (by rw [eq]; exact (m.lastEq j).symm))
    rfl
  · exact (clear v e.symm).elim
  · exact (clear u e).elim
  · apply tag x y z early u v e
    rintro _ _ ⟨_,_,i,j,f,k⟩
    exact ih ⟨_,_,i,j,f,Nat.lt_trans k lt⟩

include d
noncomputable def weights (m : Marks c) (x : Basic M) (y : Basic N)
    (z : Test g (frame c M N t) h) (early : Prior c (frame c M N t) h n) (d : Tape c g)
    (ih : Less c (frame c M N t) h n k) : Links.Weights c where
  limit := k
  ok := Source c
  val X := h (d.assign X)
  first i := .inr ⟨(i,false),rfl⟩
  second i := .inr ⟨(i,true),rfl⟩
  pair i := (z.respect (d.pairs i)).symm
  agree a b l r := step m x y z early d ih a b l r (.refl _ _)

theorem atLength {p q : Pair} {P Q : Closed}
    (l : Red (lab c p) P) (r : Red (lab c q) Q)
    (a : Chain (frame c M N t) n P Q) : h p = h q := by
  have ih : Less c (frame c M N t) h n (nodes P) := by
    rintro i j ⟨_,_,u,v,e,k⟩
    exact atLength (p := i) (q := j) u v e
  have ok : Weight.Compatible (frame c M N t,n) (weights m x y z early d ih) :=
    fun a b i j => step m x y z early d ih a b i j
  have e := Weight.read ok (M := Dtag p) (N := Dtag q) (.inl ⟨p,rfl⟩) (.inl ⟨q,rfl⟩)
    l r a (Nat.le_refl _)
  change h (d.assign _) = h (d.assign _) at e
  rwa [d.rawTag,d.rawTag] at e
termination_by nodes P

omit early
theorem descend {p q : Pair} {P Q : Closed}
    (l : Red (lab c p) P) (r : Red (lab c q) Q)
    (a : Chain (frame c M N t) n P Q) : h p = h q := by
  induction n using Nat.strongRecOn generalizing p q P Q with
  | ind k ih =>
    apply atLength m x y z _ d l r a
    intro i a u v X Y w e j
    exact ih i a w e j

theorem preserved (e : Eqn (frame c M N t) (lab c p) (lab c q)) : h p = h q := by
  obtain ⟨_,_,_,l,r,a⟩ := extension e
  exact descend m x y z d l r a

theorem answer {H : Closed} (dat : Beta (H ·ₗ Z c t) (lab c t))
    (hit : Beta (H ·ₗ enc M N) (lab c p)) : h p = h t :=
  preserved m x y z d (RawChange.Ground.along (RawChange.Ground.generated _)
    (RawChange.Ground.context (RawChange.Ground.generated _) H (.add ⟨rfl,rfl⟩)) hit dat)

end FrontierResearch.AnchorRows.Invariant
