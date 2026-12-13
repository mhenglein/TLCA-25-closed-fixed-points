import FrontierResearch.SuffixReturn.Bridge

/-! Read a matched label comparison as a finite Walk.
    Compare the actual stops, including pending selectors. -/
namespace FrontierResearch.SuffixReturn.Descent
open T Factor Recurrence Stages Slots Projection SwapLabels
open LiteralReturn Rules Mark Read Table Bridge
open Injective (box)
open PairedReturn.Read (boxClear boxRed)
open TwoClasses.Return (shapeSize)
local infixl:70 " ·ₗ " => T.app
variable {probe : Probe} {f : Family} {p q : Pair} {i j k : Nat} {X Y P Q : Closed}

def Numbers (c : Data) :=
  ∀ i, (∃ t, normal t = true ∧ Beta (last c i) t) ∧
    ∀ u v, ¬ Beta (last c i) (label (op c 0) u v)

theorem noMark (d : Numbers probe.setup) {a : Address} {X Y u v : Closed}
    (e : Red (last probe.setup a) Y) (l : Shape u v (X ·ₗ Y))
    {t w : Closed} (g : Anchor probe u v t w) : False := by
  have h : ∃ z, Cell probe z v := by
    rcases g with (r|r)|(r|r)
    · exact ⟨_,r.2.1⟩
    · exact ⟨_,r.1⟩
    · obtain ⟨_,_,_,_,_,b⟩ := r
      exact ⟨_,b⟩
    · obtain ⟨_,_,_,_,b,_⟩ := r
      exact ⟨_,b⟩
  obtain ⟨z,b⟩ := h
  cases l <;> exact (d a).2 _ _ (e.sound.trans (closedCell b))

def Below (probe : Probe) (X Y : Closed) (k : Nat) :=
  ∃ P Q, Red X P ∧ Red Y Q ∧ Match probe P Q ∧ nodes P < k

theorem tagBelow (l : Red (box X (witness i)) P) (r : Red (box Y (witness j)) Q)
    (h : Match probe P Q) : i = j ∧ Below probe X Y (nodes P) := by
  obtain ⟨_,_,rfl,a,b⟩ := boxRed l
  obtain ⟨_,_,rfl,u,v⟩ := boxRed r
  obtain ⟨x,y⟩ := boxParts h
  have e : Meet probe (witness i) (witness j) := ⟨_,_,b,v,y⟩
  exact ⟨witnessDistinct _ _ (witnessMeet e).symm,_,_,a,u,x,
    by simp only [box,nodes,nodesRen]; omega⟩

theorem apart (l : Exposed probe.setup p.1 p.2 P) {b : Bool}
    (r : Red (box Y (witness (kind b))) Q) (h : Match probe P Q) : False := by
  have t := high b
  cases l <;> rename_i g <;> have := (tagBelow g r h).1 <;> omega

theorem actual (p : Pair) {c : Data} (l : Red (value c p.1 p.2) X)
    (r : Red (value c p.2 p.1) Y) : InRange (op c 0) (enc X Y) :=
  (onRange _ p.1 p.2).transport ((encCongr l.sound.symm r.sound.symm).trans (outs c _ _).symm)

theorem small (h : Realizes 1 (op probe.setup 0)) (ne : ¬ E probe.l probe.r)
    (a : Below probe (dataAt probe.setup p.1 p.2) (dataAt probe.setup q.1 q.2) k) :
    Below probe (value probe.setup p.1 p.2) (value probe.setup q.1 q.2) k ∧
    Below probe (value probe.setup p.2 p.1) (value probe.setup q.2 q.1) k := by
  obtain ⟨_,_,l,r,t,lt⟩ := a
  obtain ⟨_,_,x,y,u⟩ := (Shape.raw _ _).follow l
  obtain ⟨_,_,i,j,v⟩ := (Shape.raw _ _).follow r
  rcases aligned u v t with g | g | g
  · exact ⟨⟨_,_,x,i,g.1,Nat.lt_trans (shapeSize u).1 lt⟩,
      ⟨_,_,y,j,g.2,Nat.lt_trans (shapeSize u).2 lt⟩⟩
  · exact (hit g (actual p x y) h ne).elim
  · exact (hit g (actual q i j) h ne).elim

abbrev Goes (probe : Probe) (f : Family) := Walk probe.setup f probe.l probe.r
def Less (probe : Probe) (f : Family) (k : Nat) :=
  ∀ {p q : Pair}, Below probe (value probe.setup p.1 p.2) (value probe.setup q.1 q.2) k →
    Goes probe f p q

theorem plain (h : Realizes 1 (op probe.setup 0)) (ne : ¬ E probe.l probe.r)
    (l : Exposed probe.setup p.1 p.2 P) (r : Exposed probe.setup q.1 q.2 Q)
    (t : Match probe P Q) (ih : Less probe f (nodes P)) : Goes probe f p q := by
  cases l <;> cases r <;> rename_i x y <;>
    obtain ⟨e,d⟩ := tagBelow x y t <;> try contradiction
  · obtain ⟨_,_,i,j,u,_⟩ := d
    obtain ⟨a,b⟩ := boxMeet ⟨_,_,i,j,u⟩
    exact .components (changed a) (changed b)
  · exact ih (small (p := p) (q := q) h ne d).1
  · exact ih (small (p := p.swap) (q := q.swap) h ne d).2

theorem tags (h : Realizes 1 (op probe.setup 0)) (ne : ¬ E probe.l probe.r)
    (l : Shown probe.setup f p P) (r : Shown probe.setup f q Q)
    (t : Match probe P Q) (ih : Less probe f (nodes P)) : Goes probe f p q := by
  rcases l with x | ⟨i,b,M,_,m,u,x⟩ <;> rcases r with y | ⟨j,d,N,_,n,v,y⟩
  · exact plain h ne x y t ih
  · exact (apart (p := p) x y t).elim
  · exact (apart (p := q) y x t.symm).elim
  obtain ⟨e,_,_,l,r,k,_⟩ := tagBelow x y t
  have hb : b = d := by cases b <;> cases d <;> first | rfl | contradiction
  cases hb
  have g := (show Meet probe _ _ from ⟨_,_,l,r,k⟩).change u v
  obtain ⟨a,w⟩ := boxMeet g
  cases witnessDistinct i j (witnessMeet a).symm
  exact .row m n (changed w)

variable (s : ListData probe.setup f)

theorem align (d : Numbers probe.setup) (h : Realizes 1 (op probe.setup 0)) (ne : ¬ E probe.l probe.r)
    (l : Source s X p) (r : Source s Y q) (g : Red X P) (u : Red Y Q)
    (w : Match probe P Q) (ih : Less probe f (nodes P)) : Goes probe f p q := by
  rcases casesRed s l g with ⟨i,_,_,rfl,t,rfl⟩ | m <;>
    rcases casesRed s r u with ⟨j,_,_,rfl,a,rfl⟩ | n
  · cases w with
    | mark l _ e => exact (noMark d t l e).elim
    | ap _ b =>
      obtain ⟨_,v,p⟩ := (d i).1
      obtain ⟨_,v',q⟩ := (d j).1
      obtain ⟨_,_,x,y,z⟩ := (show Meet probe _ _ from ⟨_,_,t,a,b⟩).change p q
      cases Rigid.eq (normalRigid v) x
      cases Rigid.eq (normalRigid v') y
      cases same z v
      cases s.number (p.trans q.symm)
      exact .rel (.inl ⟨.refl,.refl⟩)
  · obtain ⟨_,_,rfl⟩ := boxed n
    cases w with | mark _ e => exact (boxClear _ _ e).elim
  · obtain ⟨_,_,rfl⟩ := boxed m
    cases w with | mark e => exact (boxClear _ _ e).elim
  · exact tags h ne m n w ih

end FrontierResearch.SuffixReturn.Descent
