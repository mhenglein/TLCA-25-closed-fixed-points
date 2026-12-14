import FrontierResearch.LabelFibers.Fiber

/-! What two specified inputs can force. Paths use both directions. -/
namespace FrontierResearch.LabelFibers.Move
open T Slots Projection SwapLabels RawChange.Ground RawChange.Patterns SuffixReturn.Rules TheoryReturn.Anchors Fiber
open Injective (box subBox boxCongr)
local infixl:70 " ·ₗ " => T.app

abbrev NameAt (C U X : Closed) (p : Pair) := Beta (U ·ₗ X) (name C p)
def BothAt (C U V X : Closed) (p : Pair) :=
  NameAt C U X p ∧ NameAt C V X p.swap
def Full (C U V : Closed) := ∀ X, ∃ p, BothAt C U V X p
def Joint (C X Y : Closed) (p q : Pair) :=
  ∃ U V, Full C U V ∧ BothAt C U V X p ∧ BothAt C U V Y q
def Proof (C X Y : Closed) (p q : Pair) :=
  Equations.Extend X Y (name C p) (name C q)

abbrev Edge := Pair → Pair → Prop
inductive Span (e : Edge) : Edge where
  | step {p q} : e p q → Span e p q
  | flip {p q} : Span e p q → Span e q p
  | chain {p q t} : Span e p q → Span e q t → Span e p t

variable {C U V X Y x y a b : Closed} {p q : Pair} {e f : Edge} {r : Rel}

theorem includeSpan (i : ∀ {a b}, e a b → f a b) (h : Span e p q) : Span f p q := by
  induction h with
  | step u => exact .step (i u)
  | flip _ u => exact .flip u
  | chain _ _ u v => exact .chain u v

theorem cap (d : Theory r) (k : BelowP r) (i : ∀ {a b}, e a b → Fiber r a b)
    (h : Span e p q) : Fiber r p q := by
  induction h with
  | step u => exact i u
  | flip _ u => exact Fiber.sym d u
  | chain _ _ u v => exact Fiber.join d k u v

theorem oneProof (u : NameAt C U X p) (v : NameAt C U Y q) : Proof C X Y p q :=
  along (generated _) (context (generated _) U (.add ⟨rfl,rfl⟩)) u v

theorem intoProof (j : Joint C X Y p q) : Proof C X Y p q := by
  obtain ⟨_,_,_,l,v⟩ := j
  exact oneProof l.1 v.1

theorem sameLabel (h : Realizes 1 C) (a : E p q) : Joint C X Y p q := by
  have k := (h _ _ _ _).mpr a
  have u (Z : Closed) : BothAt C (const (name C p)) (const (name C p.swap)) Z p :=
    ⟨constApply _ _,constApply _ _⟩
  exact ⟨_,_,fun Z => ⟨_,u Z⟩,u X,(constApply _ _).trans k,
    (constApply _ _).trans (SwapLabels.reverse h k)⟩

theorem reversePair (j : Joint C X Y p q) : Joint C X Y p.swap q.swap := by
  obtain ⟨U,V,d,⟨u,v⟩,l,m⟩ := j
  refine ⟨V,U,?_,⟨v,u⟩,m,l⟩
  intro Z
  obtain ⟨t,h,g⟩ := d Z
  exact ⟨t.swap,g,h⟩

theorem reversePath (j : Span (Joint C X Y) p q) : Span (Joint C X Y) p.swap q.swap := by
  induction j with
  | step u => exact .step (reversePair u)
  | flip _ u => exact .flip u
  | chain _ _ u v => exact .chain u v

def readRaw (C F G : Closed) :=
  lam (ren some C ·ₗ box (ren some F ·ₗ var none) (ren some G ·ₗ var none))

theorem rawAt {F G : Closed} (C : Closed) (u : Beta (F ·ₗ X) a) (v : Beta (G ·ₗ X) b) :
    NameAt C (readRaw C F G) X (a,b) := by
  apply Beta.trans Beta.root
  simp only [sub,subBox,cancel]
  exact Beta.app .refl (boxCongr u v)

theorem allRaw (C F G : Closed) : Full C (readRaw C F G) (readRaw C G F) :=
  fun _ => ⟨_,rawAt C .refl .refl,rawAt C .refl .refl⟩

theorem direct (C F b X Y : Closed) : Joint C X Y (F ·ₗ X,b) (F ·ₗ Y,b) :=
  ⟨_,_,allRaw C F (const b),⟨rawAt C .refl (constApply _ _),rawAt C (constApply _ _) .refl⟩,
    rawAt C .refl (constApply _ _),rawAt C (constApply _ _) .refl⟩

abbrev Walk (C X Y b x y : Closed) := Span (Joint C X Y) (x,b) (y,b)

theorem convert (h : Realizes 1 C) (v : Beta x y) : Walk C X Y b x y :=
  .step (sameLabel h (.inl ⟨v,.refl⟩))

theorem through (h : Realizes 1 C) (v : Equations.Extend X Y x y) (F b : Closed) :
    Walk C X Y b (F ·ₗ x) (F ·ₗ y) := by
  induction v generalizing F with
  | base u => exact convert h (.app .refl u)
  | add u =>
    obtain ⟨rfl,rfl⟩ := u
    exact .step (direct C F b _ _)
  | flip _ u => exact .flip (u F)
  | chain _ _ u v => exact .chain (u F) (v F)
  | @apply a d s t _ _ u v =>
    exact .chain (convert h (fnEq F s a).symm) (.chain (u (plugFn F s))
      (.chain (convert h ((fnEq F s d).trans (argEq F d s).symm))
        (.chain (v (plugArg F d)) (convert h (argEq F d t)))))

theorem oneSide (h : Realizes 1 C) (v : Equations.Extend X Y x y) (b : Closed) :
    Walk C X Y b x y :=
  .chain (convert h (identFixed x).symm) (.chain (through h v ident b) (convert h (identFixed y)))

theorem lower (h : Realizes 1 C) (k : BelowP (Equations.Extend X Y))
    (v : Fiber (Equations.Extend X Y) p q) : Span (Joint C X Y) p q := by
  rcases v with w|w|w
  · exact .chain (oneSide h w.1 p.2) (reversePath (oneSide h w.2 q.1))
  · exact .chain (oneSide h w.1 p.2) (.chain
      (.step (sameLabel h (.inr (.inl ⟨.refl,.refl⟩)))) (.flip (oneSide h w.2 q.2)))
  · exact .step (sameLabel h (betaKernel.mp (.inr (.inr
      ⟨restore k (p := p) w.1,restore k (p := q) w.2⟩))))

theorem sharp (h : Realizes 1 C) (k : BelowP (Equations.Extend X Y))
    (upper : ∀ {a b}, Proof C X Y a b → Fiber (Equations.Extend X Y) a b) :
    Span (Joint C X Y) p q ↔ Fiber (Equations.Extend X Y) p q :=
  ⟨cap (generated _) k (fun v => upper (intoProof v)),lower h k⟩

end FrontierResearch.LabelFibers.Move
