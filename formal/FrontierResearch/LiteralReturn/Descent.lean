import FrontierResearch.LiteralReturn.Program

/-! Compare all data, including non-normalizing payloads. In the equality
    mode both endpoints coincide. The second mode allows paired marks. -/
namespace FrontierResearch.LiteralReturn
open T Stages Recurrence Slots PairedReturn.Marks PairedReturn.Read
open Injective (box project)
open TwoClasses.Return (shapeSize)
open SwapLabels (PairRel)
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {P Q X Y U V u v x y : Closed} {m : Bool} {n : Nat}

def Test (m : Bool) (P Q : Closed) := Match P Q ∧ (m = false → P = Q)
def Below (m : Bool) (X Y : Closed) (n : Nat) :=
  ∃ p q, Red X p ∧ Red Y q ∧ Test m p q ∧ nodes p < n

theorem valueNotI (c : Data) (u v : Closed) : ¬ Red (value c u v) ident := by
  intro h
  unfold value J at h
  rw [outBody] at h
  obtain ⟨_,e,l⟩ := Shorten.binder h
  cases lam.inj e
  obtain ⟨_,_,_,_,_,g,_⟩ := stageCases l
  cases g

theorem slots (d : Below m (dataAt c u v) (dataAt c x y) n) :
    Below m (value c u v) (value c x y) n ∧ Below m (value c v u) (value c y x) n := by
  obtain ⟨p,q,l,r,⟨i,j⟩,lt⟩ := d
  obtain ⟨_,_,a,b,s⟩ := (Shape.raw _ _).follow l
  obtain ⟨_,_,g,h,t⟩ := (Shape.raw _ _).follow r
  rcases aligned s t i with w | ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact ⟨⟨_,_,a,g,⟨w.1,fun e => (s.det t (j e)).1⟩,Nat.lt_trans (shapeSize s).1 lt⟩,
           ⟨_,_,b,h,⟨w.2,fun e => (s.det t (j e)).2⟩,Nat.lt_trans (shapeSize s).2 lt⟩⟩
  · exact (valueNotI c u v a).elim
  · exact (valueNotI c x y g).elim

theorem tagged {i j : Nat} (l : Red (box X (witness i)) P)
    (r : Red (box Y (witness j)) Q) (h : Test m P Q) :
    i = j ∧ Below m X Y (nodes P) := by
  have g := (boxMeet (show Meet (box X (witness i)) (box Y (witness j)) from
    ⟨_,_,l,r,h.1⟩)).2
  refine ⟨witnessDistinct _ _ (witnessMeet g).symm,?_⟩
  obtain ⟨a,_,rfl,p,_⟩ := boxRed l
  obtain ⟨b,_,rfl,q,_⟩ := boxRed r
  refine ⟨_,_,p,q,⟨(boxParts h.1).1,?_⟩,by simp only [box,nodes,nodesRen]; omega⟩
  intro e
  have t := (app.inj (app.inj (lam.inj (h.2 e))).1).2
  have f := congrArg (sub (plug ident)) t
  rwa [cancel,cancel] at f

structure Score (m : Bool) where
  f : Closed → Closed → Int
  respects : ∀ {u v x y}, PairRel 1 u v x y → f u v = f x y
  reads : ∀ {u v x y}, Meet u x → Meet v y → (m = false → Beta u x ∧ Beta v y) →
    f u v = f x y

variable (g : Score m)
def Smaller (c : Data) (g : Score m) (n : Nat) :=
  ∀ {u v x y}, Below m (value c u v) (value c x y) n → g.f u v = g.f x y

theorem exposed (l : Exposed c u v P) (r : Exposed c x y Q) (h : Test m P Q)
    (ih : Smaller c g (nodes P)) : g.f u v = g.f x y := by
  cases l <;> cases r <;> rename_i a b <;> obtain ⟨e,d⟩ := tagged a b h <;> try contradiction
  · obtain ⟨_,_,l,r,⟨i,j⟩,_⟩ := d
    obtain ⟨p,q⟩ := boxMeet ⟨_,_,l,r,i⟩
    apply g.reads p q
    intro e
    cases j e
    exact project (l.sound.trans r.sound.symm)
  · exact ih (slots d).1
  · exact ih (slots d).2

namespace Script
variable (s : Script c)

theorem pendingNo (p : s.Pending P u v) (e : Exposed c x y Q)
    (h : Match P Q) : False := by
  obtain ⟨_,_,_,rfl,_⟩ := p
  obtain ⟨_,_,rfl⟩ := e.boxed
  cases h with | mark _ j => exact boxClear _ _ j

theorem sameScore (p : s.Source X u v) (q : s.Source Y x y) (l : Red X P) (r : Red Y Q)
    (h : Test m P Q) (ih : Smaller c g (nodes P)) : g.f u v = g.f x y := by
  rcases s.casesRed p l with a | a <;> rcases s.casesRed q r with b | b
  · obtain ⟨_,_,_,rfl,i,rfl,rfl⟩ := a
    obtain ⟨_,_,_,rfl,j,rfl,rfl⟩ := b
    cases s.lastMatch i j h.1
    rfl
  · exact (s.pendingNo a b h.1).elim
  · exact (s.pendingNo b a h.1.symm).elim
  · exact exposed g a b h ih

theorem assign (X : Closed) : ∃ a, ∀ {u v}, s.Source X u v → a = g.f u v := by
  by_cases h : ∃ x y, s.Source X x y
  · obtain ⟨x,y,i⟩ := h
    exact ⟨_,fun j => g.respects (.inl (s.sourceUnique i j))⟩
  · exact ⟨0,fun j => (h ⟨_,_,j⟩).elim⟩

noncomputable def score (X : Closed) := Classical.choose (s.assign g X)

theorem scoreAt (p : s.Source X u v) : s.score g X = g.f u v :=
  Classical.choose_spec (s.assign g X) p

theorem listed (i : Address) : s.Source (program c i) (s.fst i) (s.snd i) :=
  .inr ⟨_,rfl,rfl,rfl⟩

theorem scorePair (k : Nat) : s.score g (twice c k) = s.score g (entry c k) :=
  (s.scoreAt g (s.listed (k,true))).trans
    ((g.respects (s.pair k)).symm.trans (s.scoreAt g (s.listed (k,false))).symm)

theorem step (ih : Smaller c g n) (p : ∃ u v, s.Source X u v) (q : ∃ x y, s.Source Y x y)
    (l : Red X P) (r : Red Y Q) (h : Test m P Q) (lt : nodes P < n) :
    s.score g X = s.score g Y := by
  obtain ⟨_,_,a⟩ := p
  obtain ⟨_,_,b⟩ := q
  rw [s.scoreAt g a,s.scoreAt g b]
  apply s.sameScore g a b l r h
  rintro _ _ _ _ ⟨_,_,i,j,k,e⟩
  exact ih ⟨_,_,i,j,k,Nat.lt_trans e lt⟩

noncomputable def weights (ih : Smaller c g n) : Links.Weights c where
  limit := n
  ok X := ∃ u v, s.Source X u v
  val := s.score g
  first k := ⟨_,_,s.listed (k,false)⟩
  second k := ⟨_,_,s.listed (k,true)⟩
  pair := s.scorePair g
  agree p q l r := s.step g ih p q l r ⟨.refl _,fun _ => rfl⟩

include s in
theorem descend (ih : Smaller c g (nodes P)) (l : Red (value c u v) P)
    (r : Red (value c x y) Q) (h : Test m P Q) : g.f u v = g.f x y := by
  have p : s.Source (raw u v) u v := .inl rfl
  have q : s.Source (raw x y) x y := .inl rfl
  rw [← s.scoreAt g p,← s.scoreAt g q]
  cases m with
  | false =>
    cases h.2 rfl
    exact Links.read (f := s.weights g ih) ⟨_,_,p⟩ ⟨_,_,q⟩ l r (Nat.le_refl _)
  | true =>
    have t : Compare.Compatible (s.weights g ih) :=
      fun a b i j d => s.step g ih a b i j ⟨d,by simp⟩
    exact Compare.read t ⟨_,_,p⟩ ⟨_,_,q⟩ l r h.1 (Nat.le_refl _)

include s in
theorem compareValues {P Q u v x y : Closed} (l : Red (value c u v) P) (r : Red (value c x y) Q)
    (h : Test m P Q) : g.f u v = g.f x y := by
  apply s.descend g _ l r h
  rintro _ _ _ _ ⟨_,_,i,j,d,lt⟩
  exact compareValues i j d
termination_by nodes P

end Script
end FrontierResearch.LiteralReturn
