import FrontierResearch.LabelFibers.Erase

/-! Extend the A076 second list with every first cell exposing two binders. -/
namespace FrontierResearch.LabelFibers.Catalog
open Fiber
open T Factor Slots SwapLabels RawChange.Ground SuffixReturn.Rules
open TheoryReturn TheoryReturn.Edge TheoryReturn.Path Erase LiteralReturn Stages SuffixReturn
open Injective (box fst snd fstBox sndBox)
open TheoryReturn.Wide (cell)
local infixl:70 " ·ₗ " => T.app

def Two (X : Closed) := ∃ v, Red X (lam (lam v))
def unpack (X : Closed) := X ·ₗ ident ·ₗ ident
def decode (X : Closed) : Pair := (fst (unpack X),snd (unpack X))
def pack (p : Pair) := const (const (box p.1 p.2))

/-- A front cell is either a literal label or an input exposing two binders. -/
inductive Front (c : Data) : Pair → Closed → Prop where
  | label (p : Pair) : Front c p (cell c p)
  | extra {X} : Two X → Front c (decode X) X

abbrev Rule := Closed → Pair → Prop
def absent : Rule := fun _ _ => False

inductive Stop (c : Data) (f : Rule) (p : Pair) (P : Closed) : Prop where
  | rawTag : Red (raw p.1 p.2) P → Stop c f p P
  | aTag {X B} : Front c p X → Red (box (enc X B) (witness 1)) P → Stop c f p P
  | bTag {X B} : Front c p.swap X → Red (box (enc X B) (witness 2)) P → Stop c f p P
  | uTag {X} : f X p → Red (box X (witness 3)) P → Stop c f p P
  | vTag {X} : f X p.swap → Red (box X (witness 4)) P → Stop c f p P

structure Tape (c : Data) (f : Rule) where
  dom : Closed → Prop
  pair : Closed → Pair
  data : ∀ u v, dom (raw u v)
  atData : ∀ u v, pair (raw u v) = (u,v)
  first : ∀ k, dom (entry c k)
  second : ∀ k, dom (twice c k)
  link : ∀ k, E (pair (entry c k)) (pair (twice c k))
  marker : Address → Closed
  norm : ∀ i, normal (marker i) = true
  unique : ∀ {i j}, marker i = marker j → i = j
  stops : ∀ {X P}, dom X → Red X P →
    (∃ i g t, X = program c i ∧ P = g ·ₗ t ∧ Beta t (marker i)) ∨ Stop c f (pair X) P

abbrev Schedule (c : Data) := Tape c absent

variable {c : Data} {f : Rule} {g : Frame} {p q : Pair} {X Y P Q : Closed} {k : Nat}

def Guard (s : Tape c f) (g : Frame) : Prop :=
  Split g ∧ (∀ i, Away g (s.marker i)) ∧ ∀ {p X}, Front c p X → Away g X

theorem old (s : First.Schedule c) : Nonempty (Schedule c) := by
  refine ⟨s.dom,s.pair,s.data,s.atData,s.first,s.second,s.link,s.marker,s.norm,s.unique,?_⟩
  intro X P h r
  rcases s.stops h r with a|b
  · exact .inl a
  right
  cases b with
  | rawTag t => exact .rawTag t
  | aTag t => exact .aTag (.label _) t
  | bTag t => exact .bTag (.label _) t

theorem unpacks (p : Pair) : Two (pack p) ∧ E (decode (pack p)) p := by
  have z : Beta (unpack (pack p)) (box p.1 p.2) :=
    (Beta.app (constApply _ _) .refl).trans (constApply _ _)
  exact ⟨⟨_,.refl⟩,.inl ⟨(Beta.app z .refl).trans (fstBox _ _),
    (Beta.app z .refl).trans (sndBox _ _)⟩⟩

theorem decoded (e : Eqn g X Y) : Fiber (Eqn g) (decode X) (decode Y) :=
  .inl ⟨.apply (.apply (.apply e (.base .refl)) (.base .refl)) (.base .refl),
    .apply (.apply (.apply e (.base .refl)) (.base .refl)) (.base .refl)⟩

theorem disjoint (t : Two Y) (u : Eqn g (cell c p) Y) : False := by
  obtain ⟨v,y⟩ := t
  obtain ⟨_,h⟩ := extension u
  obtain ⟨_,_,l,r,w⟩ := h.change .refl y.sound
  have z : PairedReturn.Read.Clear _ := PairedReturn.Trace.outClear l
  unfold cell value LiteralReturn.J at l
  rw [outBody] at l
  obtain ⟨_,rfl,i⟩ := Shorten.binder l
  obtain ⟨_,rfl,j⟩ := Shorten.binder r
  obtain ⟨_,rfl,_⟩ := Shorten.binder j
  exact Read.noHead (Read.bodies w z) (fun _ a => noLam (i.trans a))

theorem clear (h : Stop c f p P) {a b : Closed} (v : Chain g k P (a ·ₗ b)) : False := by
  cases h <;> rename_i l <;> obtain ⟨_,_,rfl,_⟩ := PairedReturn.Read.boxRed l <;>
    exact Read.impossible v (PairedReturn.Read.boxClear _ _)

theorem resultShape {a b : Closed} (v : Chain g k X Y) (l : Shape a b X) :
    ∃ c d, Shape c d Y := by
  induction v generalizing a b with
  | nil => exact ⟨_,_,l⟩
  | cons t _ ih =>
    obtain ⟨_,_,i,_⟩ := Transport.carry l t
    exact ih i

theorem tailShape {a b : Closed} (l : Shape a b (P ·ₗ X)) : b = X := by
  cases l <;> rfl

theorem lastApp (s : Split g) (x : Away g X) (y : Away g Y)
    (v : Chain g k (P ·ₗ X) (Q ·ₗ Y)) : Eqn g X Y := by
  by_cases d : PairedReturn.Read.Clear (P ·ₗ X)
  · exact Exact.sound (k := k) ⟨_,_,.refl,.refl,(Read.parts v d).2⟩
  unfold PairedReturn.Read.Clear at d
  obtain ⟨a,b,l⟩ := Classical.not_forall.mp d |>.imp (fun _ j => Classical.not_forall.mp j)
  have l := Classical.byContradiction l
  obtain ⟨c,f,r⟩ := resultShape v l
  cases tailShape l
  cases tailShape r
  exact Erase.last s x y l r v

theorem normalAgree (u : normal X = true) (v : normal Y = true) (e : Eqn g X Y) : X = Y := by
  obtain ⟨_,_,_,l,r,t⟩ := extension e
  cases Rigid.eq (normalRigid u) l
  cases Rigid.eq (normalRigid v) r
  exact Read.same t u

theorem markers {s : Tape c f} (w : Guard s g) {i j : Address} {a b : Closed}
    (l : Beta X (s.marker i)) (r : Beta Y (s.marker j)) (h : Chain g k (a ·ₗ X) (b ·ₗ Y)) :
    i = j := by
  have t := lastApp w.1 (awayAt (w.2.1 i) l.symm) (awayAt (w.2.1 j) r.symm) h
  exact s.unique (normalAgree (s.norm _) (s.norm _) (along (generated _) t l r))

theorem twoApart {i : Nat} (v : Two X) : ¬ Eqn g X (witness i) := by
  intro h
  obtain ⟨_,l⟩ := v
  obtain ⟨_,a,b⟩ := churchRosser.mp (exactWitness (inside g h))
  cases Rigid.eq (normalRigid (BohmSeed.tagNormal i)) b
  obtain ⟨_,u,w⟩ := l.confluent a
  cases Rigid.eq (normalRigid (BohmSeed.tagNormal i)) w
  obtain ⟨_,e,r⟩ := Shorten.binder u
  obtain ⟨_,f,_⟩ := Shorten.binder r
  cases i <;> cases e <;> cases f

theorem cellApart {i : Nat} : ¬ Eqn g (cell c p) (witness i) := by
  intro h
  obtain ⟨_,a,b⟩ := churchRosser.mp (exactWitness (inside g h))
  cases Rigid.eq (normalRigid (BohmSeed.tagNormal i)) b
  exact Wide.noNormal (p := p) a (BohmSeed.tagNormal i)

def test (i j : Nat) (x y : Closed) : Frame := ⟨witness i,witness j,x,y⟩

theorem guard {s : Tape c f} (n : ∀ a, Two (s.marker a)) {i j : Nat} (h : i ≠ j)
    (x y : Closed) : Guard s (test i j x y) := by
  refine ⟨fun u => h (separate (inside _ u)),fun a => ⟨twoApart (n a),twoApart (n a)⟩,?_⟩
  intro p X f
  cases f with
  | label p => exact ⟨cellApart,cellApart⟩
  | extra u => exact ⟨twoApart u,twoApart u⟩

end FrontierResearch.LabelFibers.Catalog
