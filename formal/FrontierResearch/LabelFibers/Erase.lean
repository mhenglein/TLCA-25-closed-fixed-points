import FrontierResearch.LabelFibers.Move

/-! A whole slot change costs a step. Remove its two scalar edges when the affected positions start and end away from the first two cells. -/
namespace FrontierResearch.LabelFibers.Erase
open T Slots RawChange.Ground Fiber TheoryReturn TheoryReturn.Edge TheoryReturn.Path

variable {g : Frame} {X Y Z U V : Closed} {n : Nat}
abbrev Away (g : Frame) (x : Closed) := ¬ Eqn g x g.a ∧ ¬ Eqn g x g.b
abbrev Split (g : Frame) := ¬ Eqn g g.a g.b

theorem inside (g : Frame) : BelowP (Eqn g) := by
  intro x y h
  refine least (generated _) ?_ h
  rintro _ _ ⟨rfl,rfl⟩
  exact allSlots _ _ _ _

theorem awayAt (h : Away g X) (w : Beta X Y) : Away g Y :=
  ⟨fun e => h.1 (.chain (.base w) e),fun e => h.2 (.chain (.base w) e)⟩

/-- Keep all other classes literal. Collapse each of the first two
    classes onto one representative, possibly the same for both. -/
structure Eraser (g : Frame) where
  f : Closed → Closed
  fixes : ∀ {x}, Away g x → f x = x
  maps : ∀ {x y k}, Meet g k x y → Meet g k (f x) (f y)
  skips : ∀ {x y u v : Closed}, Slot g x y u v →
    Beta (f x) (f u) ∧ Beta (f y) (f v)

theorem constantMeet (g : Frame) (n : Nat) (X : Closed) : Meet g n X X :=
  ⟨_,_,.refl,.refl,.refl _ _⟩

open Classical in
noncomputable def paint (g : Frame) (u v x : Closed) :=
  if Eqn g x g.a then u else if Eqn g x g.b then v else x

theorem fixes {u v : Closed} (h : Away g X) : paint g u v X = X := by
  simp [paint,h.1,h.2]

theorem maps {u v : Closed} (h : Meet g n X Y) :
    Meet g n (paint g u v X) (paint g u v Y) := by
  have t := Exact.sound h
  have w (z : Closed) : Eqn g X z ↔ Eqn g Y z :=
    ⟨fun a => .chain (.flip t) a,fun a => .chain t a⟩
  unfold paint
  rw [w,w]
  split
  · exact constantMeet _ _ _
  split
  · exact constantMeet _ _ _
  exact h

theorem atMark {u v x y x' y' : Closed} (l : paint g u v x = paint g u v y)
    (a : Lit x x') (b : Lit y y') : Beta (paint g u v x') (paint g u v y') := by
  have q {x z : Closed} (s : Lit x z) : Beta (paint g u v x) (paint g u v z) := by
    obtain ⟨_,_,e,f,h⟩ := maps (u := u) (v := v)
      ((constantMeet g 0 x).change .refl s.red.sound)
    cases h
    exact e.sound.trans f.sound.symm
  exact (q a).symm.trans (l ▸ q b : Beta (paint g u v x) (paint g u v y'))

theorem choose (s : Split g) :
    ∃ u v, paint g u v g.a = paint g u v g.c ∧ paint g u v g.b = paint g u v g.d := by
  have a : Eqn g g.a g.a := .base .refl
  have b : Eqn g g.b g.b := .base .refl
  have d : ¬ Eqn g g.b g.a := fun h => s (.flip h)
  by_cases h : Away g g.c
  · by_cases j : Away g g.d
    · exact ⟨g.c,g.d,by rw [fixes h]; simp [paint,a],by rw [fixes j]; simp [paint,b,d]⟩
    · refine ⟨g.c,g.c,by rw [fixes h]; simp [paint,a],?_⟩
      by_cases u : Eqn g g.d g.a
      · simp [paint,b,d,u]
      · have r : Eqn g g.d g.b := Classical.byContradiction fun e => j ⟨u,e⟩
        simp [paint,b,d,u,r]
  · refine ⟨g.d,g.d,?_,by simp [paint,b,d]⟩
    by_cases u : Eqn g g.c g.a
    · simp [paint,a,u]
    · have r : Eqn g g.c g.b := Classical.byContradiction fun e => h ⟨u,e⟩
      simp [paint,a,u,r]

theorem existsEraser (s : Split g) : Nonempty (Eraser g) := by
  obtain ⟨u,v,a,b⟩ := choose s
  refine ⟨paint g u v,fixes,maps,?_⟩
  rintro x y i j ((h|h)|(h|h))
  · exact ⟨atMark a h.1 h.2.2.1,atMark b h.2.1 h.2.2.2⟩
  · exact ⟨atMark b h.2.1 h.2.2.2,atMark a h.1 h.2.2.1⟩
  · exact ⟨atMark a.symm h.2.2.1 h.1,atMark b.symm h.2.2.2 h.2.1⟩
  · exact ⟨atMark b.symm h.2.2.2 h.2.1,atMark a.symm h.2.2.1 h.1⟩

/-- Either the endpoint reducts already line up, or replay and a
    shorter path suffice for the new comparison on both positions. -/
theorem trace {a b c d : Closed} (z : Eraser g)
    (l : Shape a b X) (r : Shape c d Y) (h : Chain g n X Y) :
    (Chain g n a c ∧ Chain g n b d) ∨
    ∃ k, k < n ∧ Meet g k (z.f a) (z.f c) ∧ Meet g k (z.f b) (z.f d) := by
  induction h generalizing a b with
  | nil =>
    obtain ⟨rfl,rfl⟩ := l.det r rfl
    exact .inl ⟨.nil,.nil⟩
  | @cons n _ _ _ e _ ih =>
    obtain ⟨u,v,t,j⟩ := Transport.carry l e
    rcases j with ⟨p,q⟩|j
    · rcases ih t r with ⟨w,k⟩|⟨k,lt,w,v⟩
      · exact .inl ⟨.cons p w,.cons q k⟩
      · have f : Meet g 1 a u := ⟨_,_,.refl,.refl,.cons p .nil⟩
        have i : Meet g 1 b _ := ⟨_,_,.refl,.refl,.cons q .nil⟩
        exact .inr ⟨1+k,by omega,(z.maps f).trans w,(z.maps i).trans v⟩
    · obtain ⟨p,q⟩ := z.skips j
      rcases ih t r with ⟨w,k⟩|⟨k,lt,w,v⟩
      · exact .inr ⟨n,by omega,(z.maps (k := n) ⟨_,_,.refl,.refl,w⟩).left p.symm,
          (z.maps (k := n) ⟨_,_,.refl,.refl,k⟩).left q.symm⟩
      · exact .inr ⟨k,by omega,w.left p.symm,v.left q.symm⟩

theorem front {a b c d : Closed} (s : Split g) (x : Away g a) (y : Away g c)
    (l : Shape a b X) (r : Shape c d Y) (h : Chain g n X Y) :
    Chain g n a c ∨ ∃ k, k < n ∧ Meet g k a c := by
  obtain ⟨z⟩ := existsEraser s
  rcases trace z l r h with e|⟨k,lt,i,_⟩
  · exact .inl e.1
  · rw [z.fixes x,z.fixes y] at i
    exact .inr ⟨k,lt,i⟩

theorem last {a b c d : Closed} (s : Split g) (x : Away g b) (y : Away g d)
    (l : Shape a b X) (r : Shape c d Y) (h : Chain g n X Y) : Eqn g b d := by
  obtain ⟨z⟩ := existsEraser s
  rcases trace z l r h with e|⟨k,_,_,i⟩
  · exact Exact.sound (k := n) ⟨_,_,.refl,.refl,e.2⟩
  · rw [z.fixes x,z.fixes y] at i
    exact Exact.sound i

theorem project {a b c d : Closed} (s : Split g) (x : Away g a) (y : Away g c)
    (h : Eqn g (enc a b) (enc c d)) : Eqn g a c := by
  obtain ⟨n,_,_,l,r,v⟩ := extension h
  obtain ⟨_,_,i,_,j⟩ := (Shape.raw _ _).follow l
  obtain ⟨_,_,m,_,w⟩ := (Shape.raw _ _).follow r
  rcases front s (awayAt x i.sound) (awayAt y m.sound) j w v with k|⟨_,_,k⟩
  · exact Exact.sound (k := n) ⟨_,_,i,m,k⟩
  · exact Exact.sound (k.change i.sound.symm m.sound.symm)

end FrontierResearch.LabelFibers.Erase
