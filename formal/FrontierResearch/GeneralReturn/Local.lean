import FrontierResearch.GeneralReturn.Isolation

/-! Reading only at the calls made by the recursion. Arbitrary inputs to
    the gate, even arbitrary two-slot terms, may now be on the list. -/
namespace FrontierResearch.GeneralReturn.Local
open T Slots Recurrence TwoClasses.Return TwoClasses.Range TwoClasses.Gate
open Injective (box boxCongr project)
local infixl:70 " ·ₗ " => T.app
variable {H G J X Y Z a b c d : Closed} {s : Stages.Data}

def Avoids (s : Stages.Data) (H : Closed) : Prop :=
  ∀ a b X, Beta X (showPair H a b) → ¬ Stages.Listed s (tag0 X)

def ReadsHere (H : Closed) : Prop :=
  ∀ X Y Z, (∃ a b, Beta X (box a b)) →
    Red (step H X) Z → Red (step H Y) Z →
    Shorten.Smaller (call H ·ₗ X) (call H ·ₗ Y) Z

theorem readSlot {u v w t : Closed}
    (off : ¬ Stages.Listed s (tag0 (enc u v)))
    (l : Red (gate (Stages.classifier s) J ·ₗ enc u v) Z)
    (r : Red (gate (Stages.classifier s) J ·ₗ enc w t) Z) :
    Shorten.Smaller u w Z := by
  rcases gateCases l with i | i <;> rcases gateCases r with j | j
  · obtain ⟨_,p,q,h⟩ := pendingSmaller i j
    obtain ⟨_,x,y,n⟩ := encSmaller p q
    exact ⟨_,x,y,by omega⟩
  · exact (mixed i j).elim
  · exact (mixed j i).elim
  · obtain ⟨_,u,v,h⟩ := boxSmaller i j
    obtain ⟨_,p,q,t⟩ := classifierSmaller off u v
    obtain ⟨_,f,g,m⟩ := boxSmaller p q
    obtain ⟨_,x,y,n⟩ := boxSmaller f g
    obtain ⟨_,l',r',z⟩ := encSmaller x y
    exact ⟨_,l',r',by omega⟩

theorem readHere (p : Avoids s (gate (Stages.classifier s) J)) :
    ReadsHere (gate (Stages.classifier s) J) := by
  rintro X Y Z ⟨a,b,e⟩ l r
  obtain ⟨_,i,j,h⟩ := boxSmaller l r
  have q := p a b _ (encCongr (.app .refl e) (.app .refl (turnCongr e)))
  obtain ⟨_,f,g,m⟩ := readSlot q i j
  exact ⟨_,f,g,by omega⟩

theorem fromPair (e : Red (pairSlot H a b) (call H ·ₗ X)) :
    ∃ u v, Beta X (box u v) := by
  obtain ⟨_,_,w,t⟩ := last e
  obtain ⟨_,rfl⟩ := T.app.inj w
  rcases t with t | ⟨_,_,k,r⟩
  · exact ⟨_,_,t.sound.symm⟩
  exact ⟨_,_,r.sound.symm.trans (k.symm.trans (flipStep _ _ _))⟩

theorem descendHere {Z : Closed} (read : ReadsHere H)
    (l : Red (pairSlot H a b) Z) (r : Red (pairSlot H c d) Z) :
    Related H (box a b) (box c d) := by
  obtain ⟨_,_,rfl,i⟩ := last l
  obtain ⟨_,_,e,j⟩ := last r
  obtain ⟨rfl,rfl⟩ := T.app.inj e
  rcases i with i | ⟨_,f,k,i⟩ <;> rcases j with j | ⟨_,g,t,j⟩
  · exact .inl (i.sound.trans j.sound.symm)
  · exact .inr (.inl (i.sound.trans (j.sound.symm.trans t.symm)))
  · exact .inr (.inr (k.trans (i.sound.trans j.sound.symm)))
  · obtain ⟨_,u,v,h⟩ := read _ _ _ (fromPair f) i j
    exact descendHere read (f.trans u) (g.trans v)
termination_by nodes Z
decreasing_by subst_vars; rw [nodes]; omega

theorem relatedHere (read : ReadsHere H)
    (e : Beta (pairSlot H a b) (pairSlot H c d)) :
    Related H (box a b) (box c d) := by
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  exact descendHere read l r

theorem freshIff (read : ReadsHere H) (l : Fresh H a) (r : Fresh H c) :
    Beta (pairSlot H a b) (pairSlot H c d) ↔ Beta a c ∧ Beta b d := by
  refine ⟨fun e => ?_,fun e => .app .refl (boxCongr e.1 e.2)⟩
  rcases relatedHere read e with h | h | h
  · exact project h
  · exact (l _ _ (project (h.trans (flipStep _ _ _))).1).elim
  · exact (r _ _ (project (h.symm.trans (flipStep _ _ _))).1).elim

theorem symmetricHere (read : ReadsHere H) (e : Beta (showPair H a b) (showPair H b a)) :
    Beta a b := by
  have u : Beta (H ·ₗ showPair H a b) (H ·ₗ showPair H b a) := .app .refl e
  rcases relatedHere (a := a) (b := b) (c := b) (d := a) read (recover e).1 with k | k | k
  · exact (project k).1
  · have t := project (k.trans (flipStep _ _ _))
    exact t.1.trans (u.symm.trans t.2.symm)
  · have t := project ((flipStep _ _ _).symm.trans k)
    exact t.2.symm.trans (u.symm.trans t.1)

theorem allHere (h : Returns H G) (read : ReadsHere H) (X : Closed) :
    Fixed (Projection.after (retract H G)) X ↔ ∃ a, Beta X (showPair H a a) := by
  constructor
  · intro f
    have e := f.symm.trans ((Projection.afterApply _ _).trans
      ((Beta.app .refl (retractApply _ _ _)).trans (exchange _ _ _)))
    have t := symmetricHere read ((act h _ _).symm.trans ((Beta.app .refl e.symm).trans
      (f.trans e)))
    exact ⟨_,e.trans (showCongr H t.symm .refl)⟩
  · rintro ⟨a,e⟩
    exact (Beta.app .refl e).trans ((act h _ _).trans e.symm)

theorem outsideReflect (z : Boxed H) (read : ReadsHere H)
    (e : Beta (outside H X) (outside H Y)) : Beta X Y := by
  have u := ((freshIff read (freshTwo z X) (freshTwo z Y)).mp (recover e).1).1
  have t := (constApply _ ident).symm.trans ((Beta.app u .refl).trans (constApply _ _))
  exact (constApply _ ident).symm.trans ((Beta.app t .refl).trans (constApply _ _))

theorem manyHere (h : Returns H G) (read : ReadsHere H) (z : Boxed H) :
    Infinite (Projection.after (retract H G)) :=
  ⟨fun i => outside H (witness i),fun _ => act h _ _,
    fun i j p => witnessDistinct i j (outsideReflect z read p)⟩

end FrontierResearch.GeneralReturn.Local
