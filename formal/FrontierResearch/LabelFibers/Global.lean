import FrontierResearch.LabelFibers.Readback

/-! Compare paths of paired total maps with arbitrary separate proofs via just one other input. -/
namespace FrontierResearch.LabelFibers.Global
open RawChange.Patterns
open T Slots Projection SwapLabels RawChange.Ground SuffixReturn.Rules
open TheoryReturn.Anchors Fiber Move
local infixl:70 " ·ₗ " => T.app

/-- Only compare the reference slot with a freely chosen slot. -/
def Rich (C B : Closed) (p q : Pair) := ∃ X Y, Joint C B (enc X Y) p q
def AnyJoint (C : Closed) (p q : Pair) := ∃ X Y U V, Joint C (enc X Y) (enc U V) p q

def Weak (C B : Closed) (p q : Pair) :=
  ∃ t X Y U V, Proof C B (enc X Y) t p ∧ Proof C B (enc U V) t q

def Labels (C U : Closed) := ∀ x y, ∃ p, NameAt C U (enc x y) p
def Scalar (C : Closed) (p q : Pair) :=
  ∃ M a b d e, Labels C M ∧ NameAt C M (enc a b) p ∧ NameAt C M (enc d e) q

def Reads (C B : Closed) (r : Rel) :=
  ∀ {p q : Pair} {x y}, Proof C B (enc x y) p q → Fiber r p q

variable {C M N a b u v x y B : Closed} {p q : Pair}

theorem scalar (t : AnyJoint C p q) : Scalar C p q := by
  obtain ⟨a,b,d,e,U,V,h,l,r⟩ := t
  refine ⟨U,a,b,d,e,?_,l.1,r.1⟩
  intro i j
  obtain ⟨k,f,_⟩ := h (enc i j)
  exact ⟨k,f⟩

theorem weak (h : Scalar C p q) (u v : Closed) : Weak C (enc u v) p q := by
  obtain ⟨_,_,_,_,_,f,l,r⟩ := h
  obtain ⟨t,w⟩ := f u v
  exact ⟨t,_,_,_,_,oneProof w l,oneProof w r⟩

theorem upper (r : Reads C B Passive) (h : Weak C B p q) : Fiber Passive p q := by
  obtain ⟨_,_,_,_,_,l,t⟩ := h
  exact Fiber.join (generated _) (fun a => a) (Fiber.sym (generated _) (r l)) (r t)

theorem ofRich (a b : Closed) (h : Rich C (enc a b) p q) : AnyJoint C p q := by
  obtain ⟨_,_,w⟩ := h
  exact ⟨_,_,_,_,w⟩

theorem bothWays (h : Rich C B p q) : Rich C B p.swap q.swap := by
  obtain ⟨_,_,e⟩ := h
  exact ⟨_,_,reversePair e⟩

theorem vertical (h : Span (Rich C B) p q) : Span (Rich C B) p.swap q.swap := by
  induction h with
  | step e => exact .step (bothWays e)
  | flip _ e => exact .flip e
  | chain _ _ e t => exact .chain e t

theorem horizontal (h : Realizes 1 C) (a b z : Closed) (v : Passive x y) (F : Closed) :
    Span (Rich C (enc a b)) (F ·ₗ x,z) (F ·ₗ y,z) := by
  have w {i j : Closed} (u : Beta i j) : Span (Rich C (enc a b)) (i,z) (j,z) :=
    .step ⟨a,b,sameLabel h (.inl ⟨u,.refl⟩)⟩
  induction v generalizing F with
  | base t => exact w (.app .refl t)
  | add t =>
    obtain ⟨i,j,k,l,rfl,rfl⟩ := t
    exact .chain (.flip (.step ⟨i,j,direct C F z _ _⟩)) (.step ⟨k,l,direct C F z _ _⟩)
  | flip _ i => exact .flip (i F)
  | chain _ _ i j => exact .chain (i F) (j F)
  | @apply m n i j _ _ l r =>
    exact .chain (w (fnEq F i m).symm) (.chain (l (plugFn F i))
      (.chain (w ((fnEq F i n).trans (argEq F n i).symm))
        (.chain (r (plugArg F n)) (w (argEq F n j)))))

theorem lowerBound (h : Realizes 1 C) (a b : Closed) (e : Fiber Passive p q) :
    Span (Rich C (enc a b)) p q := by
  have t {i j : Pair} (v : E i j) : Span (Rich C (enc a b)) i j :=
    .step ⟨a,b,sameLabel h v⟩
  have l {x y : Closed} (v : Passive x y) (z : Closed) :
      Span (Rich C (enc a b)) (x,z) (y,z) :=
    .chain (t (j := (ident ·ₗ x,z)) (.inl ⟨(identFixed x).symm,.refl⟩))
      (.chain (horizontal h a b z v ident) (t (i := (ident ·ₗ y,z)) (.inl ⟨identFixed y,.refl⟩)))
  rcases e with v|v|v
  · exact .chain (l v.1 p.2) (vertical (l v.2 q.1))
  · exact .chain (l v.1 p.2) (.chain (t (.inr (.inl ⟨.refl,.refl⟩))) (.flip (l v.2 q.2)))
  · exact t (betaKernel.mp (.inr (.inr
      ⟨restore (fun z => z) (p := p) v.1,restore (fun z => z) (p := q) v.2⟩)))

theorem classification (h : Realizes 1 C) (r : Reads C (enc a b) Passive) :
    (Span (Rich C (enc a b)) p q ↔ Fiber Passive p q) ∧
    (Span (AnyJoint C) p q ↔ Fiber Passive p q) ∧
    (Span (Scalar C) p q ↔ Fiber Passive p q) ∧
    (Span (Weak C (enc a b)) p q ↔ Fiber Passive p q) := by
  have l := lowerBound (p := p) (q := q) h a b
  have j := includeSpan (e := Rich C (enc a b)) (f := AnyJoint C) (fun v => ofRich a b v) (p := p) (q := q)
  have k := includeSpan (p := p) (q := q) (e := AnyJoint C) (f := Scalar C) scalar
  have w := includeSpan (p := p) (q := q) (e := Scalar C) (f := Weak C (enc a b)) (fun v => weak v a b)
  have u := cap (p := p) (q := q) (e := Weak C (enc a b)) (r := Passive) (generated _) (fun e => e) (fun v => upper r v)
  exact ⟨⟨fun e => u (w (k (j e))),l⟩,⟨fun e => u (w (k e)),fun e => j (l e)⟩,
    ⟨fun e => u (w e),fun e => k (j (l e))⟩,⟨u,fun e => w (k (j (l e)))⟩⟩

theorem tested {c : Stages.Data} (s : Catalog.Schedule c) {i j : Nat}
    (n : ∀ a, Catalog.Two (s.marker a)) (d : i ≠ j) :
    Reads (LiteralReturn.op c 0) (enc (witness i) (witness j)) Passive := by
  intro p q x y h
  have g := Catalog.guard n d x y
  exact Fiber.widen (Erase.inside _) (Readback.reflection g (p := p) (q := q) h)

theorem separate (r : Reads C (enc a b) Passive) : ¬ Scalar C diag transposed :=
  fun h => Fiber.different (upper r (weak h a b))

theorem oneLabel {i j : Nat} (h : Realizes 1 C) (r : Reads C (enc a b) Passive)
    (d : i ≠ j) (f : Labels C M) (l : NameAt C M (enc u v) (witness i,witness j))
    (x y : Closed) : NameAt C M (enc x y) (witness i,witness j) := by
  obtain ⟨p,t⟩ := f x y
  have e : Scalar C p (witness i,witness j) := ⟨_,_,_,_,_,f,t,l⟩
  exact t.trans ((h _ _ _ _).mpr (Fiber.single d (upper r (weak e a b))))

theorem forces (h : Realizes 1 C) (d : Laws C M N) (p q : Pair) :
    Joint C (TheoryReturn.Anchors.point C p) (TheoryReturn.Anchors.point C q) p q := by
  have f : Full C M N := by
    intro X
    obtain ⟨a,b,h⟩ := d.1 X
    exact ⟨(a,b),h⟩
  have t (p : Pair) : BothAt C M N (TheoryReturn.Anchors.point C p) p := by
    obtain ⟨v,i,j⟩ := f (TheoryReturn.Anchors.point C p)
    exact ⟨d.2 _ _,j.trans (SwapLabels.reverse h (i.symm.trans (d.2 _ _)))⟩
  exact ⟨M,N,f,t p,t q⟩

theorem noRetract (h : Realizes 1 C) (r : Reads C (enc a b) Passive) : ¬ Retracts C M := by
  intro u
  obtain ⟨_,_,e⟩ := Projection.necessary u
  exact separate r (scalar ⟨_,_,_,_,forces h e _ _⟩)

/-- Postcompose only the first map. No correctness on reversed values
    is required of the postprocessor. -/
theorem transfer {D H : Closed} (d : Laws C M N)
    (all : ∀ v, ∃ z, NameAt D H (name C v) z)
    (l : NameAt D H (name C p) (x,y)) (m : NameAt D H (name C q) (u,v)) :
    Scalar D (x,y) (u,v) := by
  refine ⟨plugArg H M,name C p,name C p.swap,name C q,name C q.swap,?_,?_,?_⟩
  · intro i j
    obtain ⟨k,t,r,_⟩ := d.1 (enc i j)
    obtain ⟨w,s⟩ := all (k,t)
    exact ⟨w,(argEq _ _ _).trans ((Beta.app .refl r).trans s)⟩
  · exact (argEq _ _ _).trans ((Beta.app .refl (d.2 _ _)).trans l)
  · exact (argEq _ _ _).trans ((Beta.app .refl (d.2 _ _)).trans m)

theorem image {D H : Closed} (d : Laws C M N) (r : Reads D (enc a b) Passive)
    (all : ∀ v, ∃ z, NameAt D H (name C v) z)
    (l : NameAt D H (name C p) (x,y)) (m : NameAt D H (name C q) (u,v)) :
    Fiber Passive (x,y) (u,v) :=
  upper r (weak (transfer d all l m) a b)

end FrontierResearch.LabelFibers.Global
