import FrontierResearch.LiteralReturn.Escapes

/-! Bridge from a selector application to the two program hypotheses.
    Only its value on fresh variables is required. Arbitrary reductions,
    including those under unchosen branch binders, are covered by factorization. -/
namespace FrontierResearch.LiteralReturn.Dispatch
open T Stages WeakHead Factor
open Injective (box)
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {m n : T A} {f t P X Y : Closed} {c : Data}

theorem headSub (h : WeakHead.Head m n) (s : A → T B) :
    WeakHead.Head (sub s m) (sub s n) := by
  induction h with
  | root => rw [contractSub]; exact .root
  | left _ ih => exact .left ih

theorem select {j : A} (h : Beta m (var j)) (s : A → T B) : Path (sub s m) (s j) := by
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  have rigid : Rigid (var j) := by intro _ p; cases p; rfl
  cases rigid.eq r
  obtain ⟨_,p,d⟩ := factor l
  cases d
  suffices ∀ {u v : T A}, Path u v → Path (sub s u) (sub s v) from this p
  intro u v e
  induction e with
  | refl => exact .refl
  | step a _ ih => exact .step (headSub a s) ih

theorem consume {b : Body} (a : Path f (lam b)) (d : Red (f ·ₗ t) P) :
    (∃ g z, P = g ·ₗ z ∧ Red t z) ∨ Red (sub (plug t) b) P := by
  obtain ⟨_,p,h⟩ := factor d
  obtain ⟨_,e⟩ := count p
  rcases cut a e with ⟨_,rfl,_⟩ | ⟨_,_,w⟩
  · cases h with | app _ q => exact .inl ⟨_,_,rfl,q⟩
  · have path : ∀ {k} {u v : Closed}, Trace k u v → Path u v := by
      intro k u v z
      induction z with
      | refl => exact .refl
      | step g _ ih => exact .step g ih
    exact .inr ((path w).red.trans h.red)

def Builds (c : Data) (i : Address) (Z : Closed) : Prop :=
  ∃ (b : Shorten.Template) (g : T (Fin 16)) (s : Fin 16 → Closed) (j : Fin 16),
    c.e = Stages.Y ·ₗ lam (lam b) ∧
    sub (plug (last c i)) (sub (up (plug c.e)) b) = sub s g ·ₗ last c i ∧
    Beta g (var j) ∧ s j = lam (ren some Z)

theorem start {b : Shorten.Template} (e : c.e = Stages.Y ·ₗ lam (lam b)) :
    Path c.e (lam (sub (up (plug c.e)) b)) := by
  rw [e]
  exact (fixedUnroll _).trans (.step .root .refl)

theorem reaches {i : Address} (p : Builds c i X) : Red (program c i) X := by
  obtain ⟨_,g,s,j,e,d,h,k⟩ := p
  apply Red.trans (Red.app (start e).red .refl)
  apply Red.trans (Red.step (WeakHead.Head.par .root) .refl)
  rw [d]
  have a := select h s
  rw [k] at a
  apply Red.trans (Red.app a.red .refl)
  exact .step (Stages.fire (cancel _ _)).par .refl

theorem stops {i : Address} (p : Builds c i X) (l : Red (program c i) P) :
    (∃ g z, P = g ·ₗ z ∧ Red (last c i) z) ∨ Red X P := by
  obtain ⟨_,g,s,j,e,d,h,k⟩ := p
  rcases consume (start e) l with q | r
  · exact .inl q
  rw [d] at r
  have a := select h s
  rw [k] at a
  rcases consume a r with q | q
  · exact .inl q
  · rw [cancel] at q
    exact .inr q

structure Table (c : Data) where
  marker : Address → Closed
  norm : ∀ i, normal (marker i) = true
  apart : ∀ i, marker i ≠ ident
  unique : ∀ {i j}, marker i = marker j → i = j
  number : ∀ i, Beta (last c i) (marker i)
  fst : Address → Closed
  snd : Address → Closed
  pair : ∀ k, SwapLabels.PairRel 1 (fst (k,false)) (snd (k,false)) (fst (k,true)) (snd (k,true))
  tag : Address → Closed
  literal : ∀ i, tag i = raw (fst i) (snd i) ∨
    tag i = box (dataAt c (fst i) (snd i)) (witness 1) ∨
    tag i = box (dataAt c (snd i) (fst i)) (witness 2)
  builds : ∀ i, Builds c i (tag i)

def script (d : Table c) : Script c where
  marker := d.marker
  norm := d.norm
  apart := d.apart
  unique := d.unique
  number := d.number
  fst := d.fst
  snd := d.snd
  pair := d.pair
  stops i _ l := by
    rcases stops (d.builds i) l with ⟨_,_,e,w⟩ | r
    · exact .inl ⟨_,_,e,w.sound.symm.trans (d.number i)⟩
    rcases d.literal i with h | h | h <;> rw [h] at r
    · exact .inr (.plain r)
    · exact .inr (.forward r)
    · exact .inr (.backward r)

def Has (d : Table c) (X Y : Closed) :=
  ∃ k, Beta X (d.tag (k,false)) ∧ Beta Y (d.tag (k,true))

theorem toLink (d : Table c) (h : Has d X Y) : Link c X Y := by
  obtain ⟨k,l,r⟩ := h
  exact ⟨k,l.trans (reaches (d.builds (k,false))).sound.symm,
    r.trans (reaches (d.builds (k,true))).sound.symm⟩

theorem covers (d : Table c)
    (a : ∀ u, Has d (raw u u) (raw ident ident))
    (b : Has d (raw (witness 0) (witness 1)) (raw (witness 1) (witness 0)))
    (f : ∀ u v, Has d (box (dataAt c u v) (witness 1)) (raw u v))
    (g : ∀ u v, Has d (box (dataAt c v u) (witness 2)) (raw u v)) : Covers c :=
  ⟨fun _ => toLink d (a _),toLink d b,fun _ _ => toLink d (f _ _),fun _ _ => toLink d (g _ _)⟩

end FrontierResearch.LiteralReturn.Dispatch
