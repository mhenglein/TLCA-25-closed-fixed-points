import FrontierResearch.FiniteReturn.Read

/-! Read a finite path in the given list. The proposed relation on pairs
need only contain E, identify the two orientations of each assigned loop,
and respect reversal. -/
namespace FrontierResearch.FiniteReturn.Descent
open T Stages Recurrence LiteralReturn Table Read
open Injective (box)
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {a : Rows} {R : Rel} {X Y M N P Q u v x y : Closed}
variable (s : ListData c a) (h : Respects a R)

inductive Source (s : ListData c a) : Closed → Closed → Closed → Prop where
  | input {Z r t : Closed} : Input c a Z r t → Source s Z r t
  | entry (i : Address) : Source s (program c i) (s.fst i) (s.snd i)

theorem same (l : Source s X u v) (r : Source s Y x y) (e : X = Y)
    (d : Respects a R) : R u v x y := by
  cases l with
  | input g =>
    cases r with
    | input k => exact sameInput d g k e
    | entry => cases g <;> cases e
  | entry i =>
    cases r with
    | input k => cases k <;> cases e
    | entry j =>
      have f := (app.inj e).2
      cases s.unique ((s.number i).symm.trans (f.symm ▸ s.number j))
      exact d.base (.inl ⟨.refl,.refl⟩)

theorem stop (l : Source s X u v) (p : Red X P) :
    (∃ i f t, P = f ·ₗ t ∧ Beta t (s.mark i) ∧ u = s.fst i ∧ v = s.snd i) ∨
    ∃ Z, Tag c a Z u v ∧ Red Z P := by
  cases l with
  | input t => exact .inr ⟨_,inputTag t,p⟩
  | entry i =>
    rcases s.stops i p with ⟨_,_,e,k⟩ | z
    · exact .inl ⟨_,_,_,e,k,rfl,rfl⟩
    · exact .inr z

include h in
theorem meeting (l : Source s X u v) (r : Source s Y x y)
    (p : Red X P) (q : Red Y P) (ih : Smaller c a R P) : R u v x y := by
  rcases stop s l p with ⟨i,_,_,e,b,rfl,rfl⟩ | ⟨_,g,d⟩ <;>
    rcases stop s r q with ⟨j,_,_,w,z,rfl,rfl⟩ | ⟨_,t,k⟩
  · cases (app.inj (e.symm.trans w)).2
    cases s.unique (b.symm.trans z)
    exact h.base (.inl ⟨.refl,.refl⟩)
  · obtain ⟨_,_,f⟩ := boxed t k
    cases e.symm.trans f
  · obtain ⟨_,_,f⟩ := boxed g d
    cases w.symm.trans f
  · exact tagsAgree h g t d k ih

theorem vertex (l : Input c a X u v) (r : Input c a Y x y)
    (g : Links.Vertex c X Y M) : ∃ k j, Source s M k j := by
  cases g with
  | start => exact ⟨_,_,.input l⟩
  | stop => exact ⟨_,_,.input r⟩
  | first k => exact ⟨_,_,.entry (k,false)⟩
  | second k => exact ⟨_,_,.entry (k,true)⟩

theorem firstVertex {b : Nat} (t : Links.Chain c X Y b M N) :
    Links.Vertex c X Y M ∧ Links.Vertex c X Y N := by
  induction t with
  | refl h => exact ⟨h,h⟩
  | link => exact ⟨.first _,.second _⟩
  | join l r => exact ⟨l,r⟩
  | symm _ ih => exact ih.symm
  | trans _ _ h g => exact ⟨h.1,g.2⟩

include h in
theorem chain (l : Input c a X u v) (r : Input c a Y x y)
    (ih : Smaller c a R P) (t : Links.Chain c X Y (nodes P) M N) :
    ∀ {j k f g}, Source s M j k → Source s N f g → R j k f g := by
  induction t with
  | refl =>
    intro _ _ _ _ p q
    exact same s p q rfl h
  | link k =>
    intro _ _ _ _ p q
    exact h.trans (same s p (.entry (k,false)) rfl h)
      (h.trans (h.base (s.pair k)) (same s (.entry (k,true)) q rfl h))
  | join _ _ m n lt =>
    intro _ _ _ _ p q
    exact meeting s h p q m n (fun z w u => ih z w (weaken u lt))
  | symm _ g =>
    intro _ _ _ _ p q
    exact h.flip (g q p)
  | trans t _ f g =>
    intro _ _ _ _ p q
    obtain ⟨_,_,w⟩ := vertex s l r (firstVertex t).2
    exact h.trans (f p w) (g w q)

include s h in
theorem compare {X Y P u v x y : Closed}
    (l : Input c a X u v) (r : Input c a Y x y)
    (p : Red (J c X) P) (q : Red (J c Y) P) : R u v x y := by
  apply chain s h l r _ (Links.extract p q) (.input l) (.input r)
  rintro _ _ _ _ _ _ z w ⟨_,b,d,lt⟩
  exact compare z w b d
termination_by nodes P

include s h in
theorem reflects (p : Beta (SwapLabels.label (op c 0) u v)
    (SwapLabels.label (op c 0) x y)) : R u v x y := by
  obtain ⟨_,l,r⟩ := churchRosser.mp ((labels c u v).symm.trans (p.trans (labels c x y)))
  exact compare s h (.data _ _) (.data _ _) l r

end FrontierResearch.FiniteReturn.Descent
