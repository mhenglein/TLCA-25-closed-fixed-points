import FrontierResearch.AnchoredTags.Tags

/-! The literal program has a unique address until a tag is exposed.
Only its actual reducts are used in the recursive comparison. -/
namespace FrontierResearch.AnchoredTags.Table
open T Recurrence Stages LiteralReturn Slots SwapLabels Probe Pool Tags
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {c : Stages.Data} {X Y P Q R u v x y : Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (box project)
variable {a : Family c}

structure ListData (a : Family c) where
  apart : ∀ {i j}, Beta (last c i) (last c j) → i = j
  fst : Address → Closed
  snd : Address → Closed
  pair : ∀ k, PairRel 1 (fst (k,false)) (snd (k,false)) (fst (k,true)) (snd (k,true))
  stops : ∀ i {P}, Red (program c i) P →
    (∃ f t, P = f ·ₗ t ∧ Beta t (last c i)) ∨ Stop a P (fst i) (snd i)

variable (s : ListData a)

def Named (X u v : Closed) := Tag a X u v ∨
  ∃ i, X = program c i ∧ u = s.fst i ∧ v = s.snd i

def Pending (P u v : Closed) :=
  ∃ i f t, P = f ·ₗ t ∧ Beta t (last c i) ∧ u = s.fst i ∧ v = s.snd i

theorem plainExtra (pos : 0 < i) (e : raw u v = box X (witness i)) : False :=
  witnessNe (i := 0) (j := i) (by omega) (by rw [(separateBox e).2]; exact .refl)

theorem twoNames (p : Named s X u v) (q : Named s X x y) : PairRel 1 u v x y := by
  rcases p with p | ⟨i,rfl,rfl,rfl⟩
  · cases p with
    | plain u v =>
      rcases q with q | ⟨_,e,_⟩
      · generalize f : raw u v = t at q
        cases q with
        | plain =>
          obtain ⟨eq,_⟩ := separateBox f
          obtain ⟨rfl,rfl⟩ := separateBox eq
          exact .inl ⟨.refl,.refl⟩
        | extra pos => exact (plainExtra pos f).elim
      · cases e
    | extra pos =>
      rcases q with q | ⟨_,e,_⟩
      · generalize f : box _ _ = t at q
        cases q with
        | plain => exact (plainExtra pos f.symm).elim
        | extra => exact .inl ⟨.refl,.refl⟩
      · cases e
  · rcases q with q | ⟨j,e,rfl,rfl⟩
    · cases q
    · cases s.apart (i := i) (j := j) (by rw [(T.app.inj e).2]; exact .refl)
      exact .inl ⟨.refl,.refl⟩

theorem casesRed (p : Named s X u v) (l : Red X R) :
    Pending s R u v ∨ Stop a R u v := by
  rcases p with p | ⟨i,rfl,rfl,rfl⟩
  · cases p with
    | plain => exact .inr (.old (.plain l))
    | extra i g => exact .inr (.extra i g l)
  rcases s.stops i l with ⟨_,_,e,h⟩ | h
  · exact .inl ⟨_,_,_,e,h,rfl,rfl⟩
  exact .inr h

theorem noMix (p : Pending s R u v) (q : Stop a R x y) : False := by
  obtain ⟨_,_,_,rfl,_⟩ := p
  cases q with
  | old e =>
    obtain ⟨_,_,h⟩ := e.boxed
    cases h
  | extra _ _ r =>
    obtain ⟨_,_,e,_⟩ := PairedReturn.Read.boxRed r
    cases e

theorem join (p : Named s X u v) (q : Named s Y x y) (l : Red X R) (r : Red Y R)
    (ih : Smaller a n) (lt : nodes R < n) : PairRel 1 u v x y := by
  rcases casesRed s p l with g | g <;> rcases casesRed s q r with h | h
  · obtain ⟨_,_,_,rfl,d,rfl,rfl⟩ := g
    obtain ⟨_,_,_,e,f,rfl,rfl⟩ := h
    cases (T.app.inj e).2
    cases s.apart (d.symm.trans f)
    exact .inl ⟨.refl,.refl⟩
  · exact (noMix s g h).elim
  · exact (noMix s h g).elim
  · exact agree a g h (fun i j t w b => ih i j t w (Nat.lt_trans b lt))

theorem named (i : Address) : Named s (program c i) (s.fst i) (s.snd i) :=
  .inr ⟨i,rfl,rfl,rfl⟩

theorem vertex {M : Closed} (p : Named s X u v) (q : Named s Y x y)
    (l : Links.Vertex c X Y M) : ∃ a b, Named s M a b := by
  cases l with
  | start => exact ⟨_,_,p⟩
  | stop => exact ⟨_,_,q⟩
  | first k => exact ⟨_,_,named s (k,false)⟩
  | second k => exact ⟨_,_,named s (k,true)⟩

theorem path {M N : Closed} (p : Named s X u v) (q : Named s Y x y)
    (ih : Smaller a n) (t : Links.Chain c X Y n M N) :
    ∃ i j k l, Named s M i j ∧ Named s N k l ∧ PairRel 1 i j k l := by
  induction t with
  | refl f =>
    obtain ⟨_,_,g⟩ := vertex s p q f
    exact ⟨_,_,_,_,g,g,.inl ⟨.refl,.refl⟩⟩
  | link k => exact ⟨_,_,_,_,named s (k,false),named s (k,true),s.pair k⟩
  | join a b l r lt =>
    obtain ⟨_,_,g⟩ := vertex s p q a
    obtain ⟨_,_,h⟩ := vertex s p q b
    exact ⟨_,_,_,_,g,h,join s g h l r ih lt⟩
  | symm _ h =>
    obtain ⟨_,_,_,_,g,k,w⟩ := h
    exact ⟨_,_,_,_,k,g,flipE w⟩
  | trans _ _ f g =>
    obtain ⟨_,_,_,_,b,d,w⟩ := f
    obtain ⟨_,_,_,_,m,k,z⟩ := g
    exact ⟨_,_,_,_,b,k,transE w (transE (twoNames s d m) z)⟩

include s in
theorem descend {X Y u v x y R : Closed} (p : Tag a X u v) (q : Tag a Y x y)
    (l : Red (J c X) R) (r : Red (J c Y) R) : PairRel 1 u v x y := by
  have ih : Smaller a (nodes R) := by
    intro _ _ _ _ _ _ _ i j b d lt
    exact descend i j b d
  obtain ⟨_,_,_,_,g,h,e⟩ := path s (.inl p) (.inl q) ih (Links.extract l r)
  exact transE (twoNames s (.inl p) g) (transE e (twoNames s h (.inl q)))
termination_by nodes R

include s in
theorem exactKernel (d : Covers c) : Realizes 1 (op c 0) := by
  intro u v x y
  constructor
  · intro h
    obtain ⟨_,l,r⟩ := churchRosser.mp ((labels c _ _).symm.trans (h.trans (labels c _ _)))
    exact descend s (.plain _ _) (.plain _ _) l r
  · intro h
    exact (labels c u v).trans ((preserves d h).trans (labels c x y).symm)

include s in
theorem restrictedCount (d : Covers c) :
    Projection.Exactly (fun X => Projection.InRange (op c 0) X ∧ Fixed (candidate c) X) 2 := by
  obtain ⟨f,h,k⟩ := Projection.restricted (exactKernel s d)
  refine ⟨f,h,fun X => Iff.trans ?_ (k X)⟩
  exact ⟨fun ⟨r,p⟩ => ⟨r,(onData d r).symm.trans p⟩,fun ⟨r,p⟩ => ⟨r,(onData d r).trans p⟩⟩

end FrontierResearch.AnchoredTags.Table
