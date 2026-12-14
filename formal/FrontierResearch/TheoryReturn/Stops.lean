import FrontierResearch.TheoryReturn.Boundary

/-! Project successful stops, or use a shorter chain at both boundaries.
    A pending selector has a normalizable last argument at every link. -/
namespace FrontierResearch.TheoryReturn.Stops
open T Factor Slots Recurrence LiteralReturn Stages SuffixReturn Rules Edge Path Boundary
open Projection SwapLabels Table
local infixl:70 " ·ₗ " => T.app

open TheoryReturn.Read (boxMeet boxParts witnessMeet same impossible)
open Descent (Numbers Goes)
open Mark (Cell Anchor)
open Bridge (closedCell)
open Injective (box)
open PairedReturn.Read (boxClear boxRed)
open TwoClasses.Return (shapeSize)
variable {ch : Choice} {f : Family} {p q : Pair} {i j k len : Nat} {X Y P Q : Closed}

theorem anchorCell {u v t w : Closed} (g : Anchor ch.probe u v t w) :
    ∃ z, Cell ch.probe z v := by
  rcases g with (r|r)|(r|r)
  · exact ⟨_,r.2.1⟩
  · exact ⟨_,r.1⟩
  · obtain ⟨_,_,_,_,_,b⟩ := r
    exact ⟨_,b⟩
  · obtain ⟨_,_,_,_,b,_⟩ := r
    exact ⟨_,b⟩

variable {g : Frame}
theorem pending {M : Closed} (v : normal M = true)
    (safe : ∀ {u w i j : Closed}, Slot g u w i j → ¬ Beta w M)
    (l : Beta Y M) (t : Chain g len (X ·ₗ Y) (P ·ₗ Q)) : Chain g len Y Q := by
  generalize e : X ·ₗ Y = x at t
  generalize z : P ·ₗ Q = y at t
  induction t generalizing X Y with
  | nil =>
    cases e.trans z.symm
    exact .nil
  | cons h _ ih =>
    subst e
    cases h with
    | mark i _ s => cases i <;> exact (safe s l).elim
    | ap _ b =>
      have j := (show Meet g 1 _ _ from ⟨_,_,.refl,.refl,.cons b .nil⟩).left l
      obtain ⟨_,_,r,s,h⟩ := j
      cases Rigid.eq (normalRigid v) r
      cases same h v
      exact .cons b (ih s.sound rfl z)

def Below (g : Frame) (len : Nat) (X Y : Closed) (k : Nat) :=
  ∃ P Q, Red X P ∧ Red Y Q ∧ Chain g len P Q ∧ nodes P < k

theorem tagBelow (l : Red (box X (witness i)) P) (r : Red (box Y (witness j)) Q)
    (h : Chain g len P Q) : i = j ∧ Below g len X Y (nodes P) := by
  obtain ⟨_,_,rfl,a,b⟩ := boxRed l
  obtain ⟨_,_,rfl,u,v⟩ := boxRed r
  obtain ⟨x,y⟩ := boxParts h
  have e : Meet g len (witness i) (witness j) := ⟨_,_,b,v,y⟩
  exact ⟨witnessDistinct _ _ (witnessMeet e).symm,_,_,a,u,x,
    by simp only [box,nodes,nodesRen]; omega⟩

theorem apart (l : Exposed (src ch) p.1 p.2 P) {b : Bool}
    (r : Red (box Y (witness (kind b))) Q) (h : Chain ch.frame len P Q) : False := by
  have t := high b
  cases l <;> rename_i g <;> have := (tagBelow g r h).1 <;> omega

def Less (ch : Choice) (len : Nat) (f : Family) (k : Nat) :=
  ∀ {p q : Pair}, Below ch.frame len (CellAt ch p) (CellAt ch q) k → Goes ch.probe f p q

variable (guard : Guard ch f) (early : Earlier ch f len)
include guard early

theorem small (a : Below ch.frame len (dataAt (src ch) p.1 p.2) (dataAt (src ch) q.1 q.2) k)
    (ih : Less ch len f k) : Goes ch.probe f p q := by
  obtain ⟨_,_,l,r,t,lt⟩ := a
  obtain ⟨_,_,x,y,u⟩ := (Shape.raw _ _).follow l
  obtain ⟨_,_,i,j,v⟩ := (Shape.raw _ _).follow r
  rcases eitherEnd u v t with h|⟨m,n⟩
  · exact ih ⟨_,_,x,i,h.1,Nat.lt_trans (shapeSize u).1 lt⟩
  · exact (reaches guard early (p := p) x y m).trans (reaches guard early (p := q) i j n).symm

theorem plain
    (l : Exposed (src ch) p.1 p.2 P) (r : Exposed (src ch) q.1 q.2 Q)
    (t : Chain ch.frame len P Q) (ih : Less ch len f (nodes P)) : Goes ch.probe f p q := by
  cases l <;> cases r <;> rename_i x y <;>
    obtain ⟨e,d⟩ := tagBelow x y t <;> try contradiction
  · obtain ⟨_,_,i,j,u,_⟩ := d
    obtain ⟨a,b⟩ := boxMeet ⟨_,_,i,j,u⟩
    exact .components (Boundary.changed a) (Boundary.changed b)
  · exact small guard early (p := p) (q := q) d ih
  · exact reverse (small guard early (p := p.swap) (q := q.swap) d ih)

theorem tags
    (l : Shown (src ch) f p P) (r : Shown (src ch) f q Q)
    (t : Chain ch.frame len P Q) (ih : Less ch len f (nodes P)) : Goes ch.probe f p q := by
  rcases l with x | ⟨i,b,M,_,m,u,x⟩ <;> rcases r with y | ⟨j,d,N,_,n,v,y⟩
  · exact plain guard early x y t ih
  · exact (apart (p := p) x y t).elim
  · exact (apart (p := q) y x t.symm).elim
  obtain ⟨e,_,_,l,r,k,_⟩ := tagBelow x y t
  have hb : b = d := by cases b <;> cases d <;> first | rfl | contradiction
  cases hb
  have g := (show Meet ch.frame len _ _ from ⟨_,_,l,r,k⟩).change u v
  obtain ⟨a,w⟩ := boxMeet g
  cases witnessDistinct i j (witnessMeet a).symm
  exact .row m n (Boundary.changed w)

variable (s : ListData (src ch) f)

theorem align (d : Numbers (src ch))
    (l : Source s X p) (r : Source s Y q) (g : Red X P) (u : Red Y Q)
    (w : Chain ch.frame len P Q) (ih : Less ch len f (nodes P)) : Goes ch.probe f p q := by
  rcases casesRed s l g with ⟨i,_,_,rfl,t,rfl⟩ | m <;>
    rcases casesRed s r u with ⟨j,_,_,rfl,a,rfl⟩ | n
  · obtain ⟨_,v,p⟩ := (d i).1
    have b := pending v (g := ch.frame) (by
      intro _ _ _ _ h eq
      have m := anchor h
      obtain ⟨_,s⟩ := anchorCell m
      exact (d i).2 _ _ (p.trans (eq.symm.trans (closedCell s)))) (t.sound.symm.trans p) w
    obtain ⟨_,v',q⟩ := (d j).1
    obtain ⟨_,_,x,y,z⟩ := (show Meet ch.frame len _ _ from ⟨_,_,t,a,b⟩).change p q
    cases Rigid.eq (normalRigid v) x
    cases Rigid.eq (normalRigid v') y
    cases same z v
    cases s.number (p.trans q.symm)
    exact .rel (.inl ⟨.refl,.refl⟩)
  · obtain ⟨_,_,rfl⟩ := boxed n
    exact (impossible w.symm (boxClear _ _)).elim
  · obtain ⟨_,_,rfl⟩ := boxed m
    exact (impossible w (boxClear _ _)).elim
  · exact tags guard early m n w ih

end FrontierResearch.TheoryReturn.Stops
