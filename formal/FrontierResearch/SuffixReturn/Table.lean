import FrontierResearch.SuffixReturn.Rules

/-! Extend the literal program by two kinds of incoming tags.
    Their payloads may be arbitrary decodings. Only the original
    return tags require literal data at the first exposed stop. -/
namespace FrontierResearch.SuffixReturn.Table
open T Recurrence LiteralReturn Slots Stages SwapLabels Projection Rules
open Injective (box project boxCongr)
open PairedReturn.Read (boxRed)
local infixl:70 " ·ₗ " => T.app

def kind (b : Bool) : Nat := if b then 4 else 3
def payload (j : Nat) (X : Closed) := box (witness j) X
def tag (j : Nat) (b : Bool) (X : Closed) := box (payload j X) (witness (kind b))

def Shown (c : Data) (f : Family) (p : Pair) (P : Closed) :=
  Exposed c p.1 p.2 P ∨
  ∃ j b X Y, Accept f j b X p ∧ Beta Y (payload j X) ∧
    Red (box Y (witness (kind b))) P

structure ListData (c : Data) (f : Family) where
  number : ∀ {i j}, Beta (last c i) (last c j) → i = j
  atSide : Address → Pair
  pair : ∀ k, Admitted c f (atSide (k,false)) (atSide (k,true))
  print : Address → Closed
  stops : ∀ i {P}, Red (print i) P → Shown c f (atSide i) P
  builds : ∀ i, Dispatch.Builds c i (print i)

variable {c : Data} {f : Family} {p q a d : Pair} {j k : Nat} {X Y P R : Closed}

theorem high (b : Bool) : 2 < kind b := by cases b <;> decide

theorem separate (l : Exposed c p.1 p.2 P) {b : Bool}
    (r : Red (box Y (witness (kind b))) P) : False := by
  have t := high b
  cases l <;> rename_i z <;> have := (joinBox z r).1 <;> omega

theorem togetherOld (l : Exposed c p.1 p.2 P) (r : Exposed c q.1 q.2 P)
    (ih : ∀ {a d : Pair} {Q : Closed}, Red (value c a.1 a.2) Q →
      Red (value c d.1 d.2) Q → nodes Q < nodes P → E a d) : E p q := by
  cases l <;> cases r <;> rename_i x y <;> obtain ⟨e,h⟩ := joinBox x y <;> try contradiction
  · obtain ⟨_,g,u,_⟩ := h
    exact .inl (project (g.sound.trans u.sound.symm))
  · obtain ⟨_,g,u,t⟩ := h
    obtain ⟨_,i,w,s⟩ := TwoClasses.Return.encSmaller g u
    exact ih i w (Nat.lt_trans s t)
  · obtain ⟨_,g,u,t⟩ := h
    obtain ⟨_,i,w,s⟩ := TwoClasses.Return.encSmaller g u
    exact pairRelReverse (ih (a := p.swap) (d := q.swap) i w (Nat.lt_trans s t))

theorem shownE (l : Shown c f p P) (r : Shown c f q P)
    (ih : ∀ {a d : Pair} {Q : Closed}, Red (value c a.1 a.2) Q →
      Red (value c d.1 d.2) Q → nodes Q < nodes P → E a d) : E p q := by
  rcases l with x | ⟨i,b,M,_,m,u,x⟩ <;> rcases r with y | ⟨j,t,N,_,n,v,y⟩
  · exact togetherOld x y ih
  · exact (separate (p := p) x y).elim
  · exact (separate (p := q) y x).elim
  obtain ⟨h,_,l,r,_⟩ := joinBox x y
  have hb : b = t := by cases b <;> cases t <;> first | rfl | contradiction
  cases hb
  obtain ⟨e,w⟩ := project (u.symm.trans (l.sound.trans (r.sound.symm.trans v)))
  cases witnessDistinct i j e
  exact consistent m n w

variable (s : ListData c f)

def Source (s : ListData c f) (X : Closed) (p : Pair) :=
  X = raw p.1 p.2 ∨ ∃ i, X = program c i ∧ p = s.atSide i

theorem listed (i : Address) : Source s (program c i) (s.atSide i) :=
  .inr ⟨_,rfl,rfl⟩

theorem sourceE (l : Source s X p) (r : Source s X q) : E p q := by
  rcases l with rfl | ⟨i,rfl,rfl⟩ <;> rcases r with e | ⟨j,e,rfl⟩
  · exact .inl (project (project (show Beta (raw p.1 p.2) (raw q.1 q.2) by
      rw [e]; exact .refl)).1)
  · cases e
  · cases e
  · have t := (app.inj e).2
    cases s.number (i := i) (j := j) (by rw [t]; exact .refl)
    exact .inl ⟨.refl,.refl⟩

theorem casesRed (e : Source s X p) (l : Red X P) :
    (∃ i g z, P = g ·ₗ z ∧ Red (last c i) z ∧ p = s.atSide i) ∨ Shown c f p P := by
  rcases e with rfl | ⟨i,rfl,rfl⟩
  · exact .inr (.inl (.plain l))
  rcases Dispatch.stops (s.builds i) l with ⟨_,_,u,v⟩ | r
  · exact .inl ⟨_,_,_,u,v,rfl⟩
  · exact .inr (s.stops i r)

theorem boxed (e : Shown c f p P) : ∃ a b, P = box a b := by
  rcases e with t | ⟨_,_,_,_,_,_,h⟩
  · exact t.boxed
  obtain ⟨_,_,i,_⟩ := boxRed h
  exact ⟨_,_,i⟩

theorem compareJoin (l : Source s X p) (r : Source s Y q) (g : Red X P) (u : Red Y P)
    (ih : ∀ {a d : Pair} {Q : Closed}, Red (value c a.1 a.2) Q →
      Red (value c d.1 d.2) Q → nodes Q < nodes P → E a d) : E p q := by
  rcases casesRed s l g with ⟨i,_,_,k,t,rfl⟩ | m <;>
    rcases casesRed s r u with ⟨j,_,_,h,w,rfl⟩ | n
  · have e := (app.inj (k.symm.trans h)).2
    rw [e] at t
    cases s.number (t.sound.trans w.sound.symm)
    exact .inl ⟨.refl,.refl⟩
  · obtain ⟨_,_,d⟩ := boxed n
    cases k.symm.trans d
  · obtain ⟨_,_,d⟩ := boxed m
    cases h.symm.trans d
  · exact shownE m n ih

theorem walk (z : Close c f) (h : Requests c f) (path : Links.Chain c (raw p.1 p.2) (raw q.1 q.2) k X Y)
    (ih : ∀ {a d : Pair} {Q : Closed}, Red (value c a.1 a.2) Q →
      Red (value c d.1 d.2) Q → nodes Q < k → E a d) :
    (∃ w, Source s X w) ∧ (∃ w, Source s Y w) ∧
      ∀ {a d}, Source s X a → Source s Y d → E a d := by
  have v : ∀ {M}, Links.Vertex c (raw p.1 p.2) (raw q.1 q.2) M → ∃ z, Source s M z := by
    intro M t
    cases t with
    | start => exact ⟨p,.inl rfl⟩
    | stop => exact ⟨q,.inl rfl⟩
    | first n => exact ⟨_,listed s (n,false)⟩
    | second n => exact ⟨_,listed s (n,true)⟩
  induction path with
  | refl t => exact ⟨v t,v t,sourceE s⟩
  | link n =>
    have l := listed s (n,false)
    have r := listed s (n,true)
    exact ⟨⟨_,l⟩,⟨_,r⟩,fun a d => transE (sourceE s a l)
      (transE (admittedE z h (s.pair n)) (sourceE s r d))⟩
  | join e u g w t =>
    exact ⟨v e,v u,fun a d => compareJoin s a d g w
      (fun x y lt => ih x y (Nat.lt_trans lt t))⟩
  | symm _ t => exact ⟨t.2.1,t.1,fun a d => flipE (t.2.2 d a)⟩
  | trans _ _ i j =>
    obtain ⟨_,b⟩ := j.1
    exact ⟨i.1,j.2.1,fun a d => transE (i.2.2 a b) (j.2.2 b d)⟩

include s in
theorem reflect (z : Close c f) (h : Requests c f) {p q : Pair} {R : Closed}
    (l : Red (value c p.1 p.2) R) (r : Red (value c q.1 q.2) R) : E p q := by
  apply (walk s z h (p := p) (q := q) (Links.extract l r) _).2.2 (.inl rfl) (.inl rfl)
  intro a d Q x y t
  exact reflect z h x y
termination_by nodes R

include s in
theorem exactKernel (z : Close c f) (h : Requests c f) (g : Covers c) : Realizes 1 (op c 0) := by
  intro u v x y
  constructor
  · intro e
    obtain ⟨_,l,r⟩ := churchRosser.mp ((labels c _ _).symm.trans (e.trans (labels c _ _)))
    exact reflect s z h (p := (u,v)) (q := (x,y)) l r
  · exact fun e => (labels c u v).trans ((preserves g e).trans (labels c x y).symm)

end FrontierResearch.SuffixReturn.Table
