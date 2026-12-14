import FrontierResearch.DuplicationGroups.Normal
import FrontierResearch.OpenLabels.Parts
import FrontierResearch.SuffixReturn.First
import FrontierResearch.TheoryReturn.Separate

/-! The second list can see every first label. Instead change two cells
    without abstraction reducts, or I, to the target data cells. The same
    bit of every label survives this equation, for either target. -/
namespace FrontierResearch.TheoryReturn.Wide
open T Factor Slots Recurrence LiteralReturn Stages SuffixReturn Rules Edge Path Projection SwapLabels
local infixl:70 " ·ₗ " => T.app

open First (Stop Schedule front)
open TheoryReturn.Read (same noHead boxMeet witnessMeet impossible)
open PairedReturn.Read (boxClear boxRed)
open OpenLabels.Wait (Zero)
open Injective (box)
open Stops (tagBelow pending)
open Boundary (eitherEnd Reach)
open TwoClasses.Return (shapeSize)
variable {c : Data} {X Y P Q M N : Closed} {p q t : Pair} {len k : Nat} {g : Frame}

def Basic (X : Closed) := Zero X ∨ X = ident

theorem noNormal (h : Red (value c p.1 p.2) X) (v : normal X = true) : False := by
  unfold value LiteralReturn.J at h
  rw [outBody] at h
  obtain ⟨_,rfl,e⟩ := Shorten.binder h
  exact DuplicationGroups.Normal.hiddenNF (DuplicationGroups.Exclusion.hidden _ _ _ _) e v

theorem avoids {i : Address} (s : Schedule c) (h : Basic X) (u : Beta X (s.marker i)) : False := by
  rcases h with z|rfl
  · obtain ⟨_,l,r⟩ := churchRosser.mp u
    cases Rigid.eq (normalRigid (s.norm i)) r
    have w := OpenLabels.Parts.closedHead (s.norm i)
    generalize s.marker i = m at l w
    cases m with
    | lam => exact z _ l
    | var | app => cases w
  · exact s.apart i (rigidBeta (normalRigid (s.norm _)) (normalRigid (by rfl)) u.symm)

theorem apart (x : Basic M) (l : Red (value c p.1 p.2) P) (r : Red M Q)
    (h : Chain g len P Q) : False := by
  rcases x with z|rfl
  · unfold value LiteralReturn.J at l
    rw [outBody] at l
    obtain ⟨_,rfl,_⟩ := Shorten.binder l
    exact noHead h.symm (fun _ v => z _ (r.trans v))
  · have v : normal ident = true := by rfl
    cases Rigid.eq (normalRigid v) r
    cases same h.symm v
    exact valueNotI _ _ _ l

abbrev cell (c : Data) (p : Pair) := value c p.1 p.2
abbrev frame (c : Data) (M N : Closed) (t : Pair) : Frame := ⟨M,N,cell c t,cell c t.swap⟩

theorem safe (s : Schedule c) (x : Basic M) (y : Basic N) {i : Address}
    {u v j k : Closed} (e : Slot (frame c M N t) u v j k) : ¬ Beta v (s.marker i) := by
  intro h
  have danger {p : Pair} (a : Lit (cell c p) v) : False := by
    obtain ⟨_,l,r⟩ := churchRosser.mp h
    cases Rigid.eq (normalRigid (s.norm i)) r
    exact noNormal (p := p) (a.red.trans l) (s.norm _)
  rcases e with (a|a)|(a|a)
  · exact avoids s y (a.2.1.red.sound.trans h)
  · exact avoids s x (a.1.red.sound.trans h)
  · exact danger a.2.2.2
  · exact danger a.2.2.1

def selected (p : Pair) := SwapPair (0 : Fin 1) p.1 p.2
noncomputable def color (p : Pair) := Links.mark (selected p)

theorem respect (e : E p q) : color p = color q := by
  have give {a b : Pair} (h : E a b) (x : selected a) : selected b := by
    rcases h with l|l|⟨i,_,y⟩
    · exact transportSwap x l.1 l.2
    · exact (notDiagonal x l.1).elim
    · have eq : i = 0 := by apply Fin.ext; omega
      cases eq
      exact y
  exact congrArg Links.mark (propext ⟨give e,give (flipE e)⟩)

theorem reverse (p : Pair) : color p.swap = color p :=
  congrArg Links.mark (propext ⟨fun h => swapPairReverse h,fun h => swapPairReverse h⟩)

theorem raw (l : Meet g len p.1 q.1) (r : Meet g len p.2 q.2) : color p = color q := by
  have give {a b : Pair} (u : Meet g len a.1 b.1) (v : Meet g len a.2 b.2) (h : selected a) :
      selected b := by
    rcases h with h|h
    · exact .inl ⟨witnessMeet (u.left h.1),witnessMeet (v.left h.2)⟩
    · exact .inr ⟨witnessMeet (u.left h.1),witnessMeet (v.left h.2)⟩
  exact congrArg Links.mark (propext ⟨give l r,give l.symm r.symm⟩)

def Prior (c : Data) (g : Frame) (len : Nat) :=
  ∀ {i}, i < len → ∀ {p q : Pair} {X Y : Closed},
    Red (cell c p) X → Red (cell c q) Y → Chain g i X Y → color p = color q

def Less (c : Data) (g : Frame) (len k : Nat) :=
  ∀ {p q : Pair}, Stops.Below g len (cell c p) (cell c q) k → color p = color q

variable (x : Basic M) (y : Basic N) (early : Prior c (frame c M N t) len)
include x y early

theorem reaches (l : Red (cell c p) P) (e : Reach (frame c M N t) len P Q) :
    color p = color t := by
  obtain ⟨_,lt,_,_,_,_,a,_,(h|h)|(h|h)⟩ := e
  · exact (apart (p := p) x l h.1.red a).elim
  · exact (apart (p := p) y l h.2.1.red a).elim
  · exact early lt l h.2.2.1.red a
  · exact (early lt l h.2.2.2.red a).trans (reverse t)

theorem frontEq (d : Stops.Below (frame c M N t) len (front c p X) (front c q Y) k)
    (ih : Less c (frame c M N t) len k) : color p = color q := by
  obtain ⟨_,_,l,r,h,lt⟩ := d
  obtain ⟨_,_,i,_,s⟩ := (Shape.raw _ _).follow l
  obtain ⟨_,_,j,_,z⟩ := (Shape.raw _ _).follow r
  rcases eitherEnd s z h with ⟨e,_⟩|⟨u,v⟩
  · exact ih ⟨_,_,i,j,e,Nat.lt_trans (shapeSize s).1 lt⟩
  · exact (reaches x y early (p := p) i u).trans (reaches x y early (p := q) j v).symm

theorem exposed (l : Stop c p P) (r : Stop c q Q) (h : Chain (frame c M N t) len P Q)
    (ih : Less c (frame c M N t) len (nodes P)) : color p = color q := by
  cases l <;> rename_i a <;> cases r <;> rename_i b <;>
    obtain ⟨e,d⟩ := tagBelow a b h <;> try contradiction
  · obtain ⟨_,_,l,r,i,_⟩ := d
    obtain ⟨u,v⟩ := boxMeet ⟨_,_,l,r,i⟩
    exact raw u v
  · exact frontEq x y early d ih
  · rw [← reverse p,← reverse q]
    exact frontEq x y early d ih

omit x y early in
theorem clear (e : Stop c p P) {a b : Closed} (h : Chain g len P (a ·ₗ b)) : False := by
  have k : ∃ u v, P = box u v := by
    cases e <;> rename_i l <;> obtain ⟨_,_,h,_⟩ := boxRed l <;> exact ⟨_,_,h⟩
  obtain ⟨_,_,rfl⟩ := k
  exact impossible h (boxClear _ _)

variable (s : Schedule c)

omit early in
theorem markers {i j : Address} {w z : Closed} (l : Beta X (s.marker i)) (r : Beta Y (s.marker j))
    (h : Chain (frame c M N t) len (w ·ₗ X) (z ·ₗ Y)) : i = j := by
  have a := pending (s.norm i) (safe s x y) l h
  obtain ⟨_,_,u,v,k⟩ := (show Meet (frame c M N t) len _ _ from ⟨_,_,.refl,.refl,a⟩).change l r
  cases Rigid.eq (normalRigid (s.norm _)) u
  cases Rigid.eq (normalRigid (s.norm _)) v
  exact s.unique (same k (s.norm _))

theorem step (ih : Less c (frame c M N t) len k)
    (a : s.dom X) (b : s.dom Y) (l : Red X P) (r : Red Y Q)
    (h : Chain (frame c M N t) len P Q) (lt : nodes P < k) : color (s.pair X) = color (s.pair Y) := by
  rcases s.stops a l with ⟨_,_,_,rfl,rfl,i⟩ | i <;>
    rcases s.stops b r with ⟨_,_,_,rfl,rfl,j⟩ | j
  · cases markers x y s i j h
    rfl
  · exact (clear j h.symm).elim
  · exact (clear i h).elim
  · apply exposed x y early i j h
    rintro _ _ ⟨_,_,u,v,e,n⟩
    exact ih ⟨_,_,u,v,e,Nat.lt_trans n lt⟩

noncomputable def weights (x : Basic M) (y : Basic N) (early : Prior c (frame c M N t) len)
    (s : Schedule c) (ih : Less c (frame c M N t) len k) : Links.Weights c where
  limit := k
  ok := s.dom
  val X := color (s.pair X)
  first := s.first
  second := s.second
  pair i := (respect (s.link i)).symm
  agree a b l r := step x y early s ih a b l r (.refl _ _)

include s in
theorem atLength {p q : Pair} {P Q : Closed}
    (l : Red (cell c p) P) (r : Red (cell c q) Q)
    (h : Chain (frame c M N t) len P Q) : color p = color q := by
  have ih : Less c (frame c M N t) len (nodes P) := by
    rintro i j ⟨_,_,u,v,e,k⟩
    exact atLength (p := i) (q := j) u v e
  have ok : Weight.Compatible (frame c M N t,len) (weights x y early s ih) :=
    fun a b i j => step x y early s ih a b i j
  have e := Weight.read ok (s.data _ _) (s.data _ _) l r h (Nat.le_refl _)
  change color (s.pair (LiteralReturn.raw p.1 p.2)) = color (s.pair (LiteralReturn.raw q.1 q.2)) at e
  rwa [s.atData,s.atData] at e
termination_by nodes P

omit early
include s
theorem descend {p q : Pair} {P Q : Closed}
    (l : Red (cell c p) P) (r : Red (cell c q) Q)
    (h : Chain (frame c M N t) len P Q) : color p = color q := by
  induction len using Nat.strongRecOn generalizing p q P Q with
  | ind k ih =>
    apply atLength x y _ s l r h
    intro i a u v X Y d e w
    exact ih i a d e w

theorem preserved (e : Equations.Extend (enc M N) (datum c t)
    (Separate.tag c p) (Separate.tag c q)) : color p = color q := by
  have r : Eqn (frame c M N t) (Separate.tag c p) (Separate.tag c q) := by
    refine RawChange.Ground.least (RawChange.Ground.generated _) ?_ e
    rintro _ _ ⟨rfl,rfl⟩
    exact .chain (.add ⟨rfl,rfl⟩) (.base (outs _ _ _).symm)
  obtain ⟨_,u⟩ := extension r
  obtain ⟨_,_,l,v,h⟩ := u.change (labels _ _ _) (labels _ _ _)
  exact descend x y s l v h

end FrontierResearch.TheoryReturn.Wide
