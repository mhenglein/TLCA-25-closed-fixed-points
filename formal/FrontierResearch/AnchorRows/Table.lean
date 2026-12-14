import FrontierResearch.AnchorRows.Pins

/-! What must go wrong in a finite join of two labels? -/
namespace FrontierResearch.AnchorRows.Table
open T Slots SwapLabels Projection LiteralReturn SuffixReturn.Rules TheoryReturn.Anchors
open Injective (box project)
open Pins Recurrence Stages
open PairedReturn.Read (boxRed)
local infixl:70 " ·ₗ " => T.app

inductive Stop (c : Data) (g : Rule) (p : Pair) (P : Closed) : Prop where
  | plain : Red (Dtag p) P → Stop c g p P
  | left : Red (box (Z c p) (witness 1)) P → Stop c g p P
  | right : Red (box (Z c p.swap) (witness 2)) P → Stop c g p P
  | first {X} : g X p → Red (box X (witness 3)) P → Stop c g p P
  | second {X} : g X p.swap → Red (box X (witness 4)) P → Stop c g p P

structure Tape (c : Data) (g : Rule) where
  number : ∀ {i j}, Beta (last c i) (last c j) → i = j
  assign : Closed → Pair
  rawTag : ∀ p, assign (Dtag p) = p
  pairs : ∀ k, E (assign (entry c k)) (assign (twice c k))
  print : Address → Closed
  stop : ∀ i {P}, Red (print i) P → Stop c g (assign (program c i)) P
  builds : ∀ i, Dispatch.Builds c i (print i)

variable {c : Data} {s : SetOfPairs} {p q a b : Pair} {r : Rel} {f g : Rule}
  {X Y P Q : Closed} {n : Nat}

def Small (g : Rule) (r : Rel) (n : Nat) :=
  ∀ {X Y p q P}, g X p → g Y q → Red X P → Red Y P → nodes P < n → r p q

def Read (c : Data) (r : Rel) (n : Nat) :=
  ∀ {p q P}, Red (lab c p) P → Red (lab c q) P → nodes P < n → r p q

theorem exposed (t : Stable r) (l : Stop c g p P) (h : Stop c g q P)
    (lt : nodes P < n) (x : Small g r n) (ih : Read c r n) : r p q := by
  cases l <;> rename_i u <;> cases h <;> rename_i v <;>
    obtain ⟨e,_,i,j,k⟩ := joinBox u v <;> try contradiction
  · exact t.base (.inl (project (i.sound.trans j.sound.symm)))
  · obtain ⟨_,l,h,w⟩ := TwoClasses.Return.encSmaller i j
    exact ih l h (Nat.lt_trans w (Nat.lt_trans k lt))
  · obtain ⟨_,l,h,w⟩ := TwoClasses.Return.encSmaller i j
    exact t.rev (ih (p := p.swap) (q := q.swap) l h (Nat.lt_trans w (Nat.lt_trans k lt)))
  · exact x (by assumption) (by assumption) i j (Nat.lt_trans k lt)
  · exact t.rev (x (p := p.swap) (q := q.swap) (by assumption) (by assumption) i j (Nat.lt_trans k lt))

theorem boxed (h : Stop c g p P) : ∃ a b, P = box a b := by
  cases h <;> rename_i w <;> obtain ⟨_,_,k,_⟩ := boxRed w <;> exact ⟨_,_,k⟩

variable (d : Tape c g)
def Source (c : Data) (X : Closed) := (∃ p, X = Dtag p) ∨ ∃ i, X = program c i

theorem vertex (h : Links.Vertex c (Dtag p) (Dtag q) X) : Source c X := by
  cases h with
  | start => exact .inl ⟨_,rfl⟩
  | stop => exact .inl ⟨_,rfl⟩
  | first k => exact .inr ⟨(k,false),rfl⟩
  | second k => exact .inr ⟨(k,true),rfl⟩

theorem split (h : Source c X) (l : Red X P) :
    (∃ i w z, X = program c i ∧ P = w ·ₗ z ∧ Red (last c i) z) ∨ Stop c g (d.assign X) P := by
  rcases h with ⟨p,rfl⟩ | ⟨i,rfl⟩
  · rw [d.rawTag]
    exact .inr (.plain l)
  rcases Dispatch.stops (d.builds i) l with ⟨_,_,u,v⟩ | h
  · exact .inl ⟨_,_,_,rfl,u,v⟩
  · exact .inr (d.stop i h)

theorem walk (t : Stable r) (x : Small g r n) (ih : Read c r n)
    (path : Links.Chain c (Dtag p) (Dtag q) n X Y) : r (d.assign X) (d.assign Y) := by
  induction path with
  | refl => exact t.base (Pins.refl _)
  | link k => exact t.base (d.pairs k)
  | symm _ l => exact t.sym l
  | trans _ _ l h => exact t.join l h
  | join a b l h lt =>
    rcases split d (vertex a) l with ⟨i,_,_,rfl,u,v⟩ | m <;>
      rcases split d (vertex b) h with ⟨j,_,_,rfl,w,z⟩ | k
    · have e := (app.inj (u.symm.trans w)).2
      rw [e] at v
      cases d.number (v.sound.trans z.sound.symm)
      exact t.base (Pins.refl _)
    · obtain ⟨_,_,e⟩ := boxed k
      cases u.symm.trans e
    · obtain ⟨_,_,e⟩ := boxed m
      cases w.symm.trans e
    · exact exposed t m k lt x ih

include d in
theorem read (t : Stable r) {p q P} (l : Red (lab c p) P) (h : Red (lab c q) P)
    (x : Small g r (nodes P)) : r p q := by
  have ih : Read c r (nodes P) := by
    intro a b Q i j k
    exact read t i j (fun u v w z lt => x u v w z (Nat.lt_trans lt k))
  have e := walk d t x ih (p := p) (q := q) (Links.extract l h)
  rwa [d.rawTag,d.rawTag] at e
termination_by nodes P

def Subrow (g f : Rule) := ∀ {X p}, g X p → f X p

include d in
theorem kernel (a : Supply c s f) (sub : Subrow g f) :
    Beta (lab c p) (lab c q) ↔ Bound c s p q := by
  constructor
  · intro e
    obtain ⟨_,l,h⟩ := churchRosser.mp e
    exact read d (stable a.covers s) l h
      (fun i j u v _ => bounds a.agrees (sub i) (sub j) (u.sound.trans v.sound.symm))
  · rintro (h|⟨_,_,e⟩)
    · exact preserves a.covers h
    · exact (recover e).1

include d in
theorem suspect (a : Supply c s f) (sub : Subrow g f) (l : Red (lab c p) P)
    (h : Red (lab c q) P) (ne : ¬ E p q) :
    ∃ X Y i j Q, g X i ∧ g Y j ∧ Red X Q ∧ Red Y Q ∧ nodes Q < nodes P ∧ ¬ E i j ∧
      s.mem i ∧ s.mem j ∧ Beta X (Z c i) ∧ Beta Y (Z c j) := by
  apply Classical.byContradiction
  intro no
  apply ne
  apply read d stableE l h
  intro X Y i j Q u v w z k
  apply Classical.byContradiction
  intro m
  obtain e|⟨⟨o,y⟩,o',y'⟩ := a.agrees (sub u) (sub v) (w.sound.trans z.sound.symm)
  · exact m e
  exact no ⟨_,_,_,_,_,u,v,w,z,k,m,o,o',y,y'⟩

end FrontierResearch.AnchorRows.Table
