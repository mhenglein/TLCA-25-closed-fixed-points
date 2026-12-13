import FrontierResearch.TwoClasses.Data

/-! A mark relates two passive two-slot terms. At least one side carries
    I in both slots. No synchronisation of pending binders is required.
    Other slots may even be open. -/
namespace FrontierResearch.PairedReturn.Marks
open T Factor Slots Recurrence
open Injective (box)
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {m n p q a b c d : T A}

def Anchor (a b c d : T A) := (a = I ∧ b = I) ∨ (c = I ∧ d = I)

inductive Match : {A : Type} → T A → T A → Prop where
  | v {A : Type} (x : A) : Match (var x) (var x)
  | ap {A : Type} {f g m n : T A} : Match f g → Match m n → Match (app f m) (app g n)
  | abs {A : Type} {m n : T (Option A)} : Match m n → Match (lam m) (lam n)
  | mark {A : Type} {a b c d m n : T A} :
      Shape a b m → Shape c d n → Anchor a b c d → Match m n

theorem Match.refl (m : T A) : Match m m := by
  induction m with
  | var => exact .v _
  | app _ _ l r => exact .ap l r
  | lam _ i => exact .abs i

theorem Match.symm (h : Match m n) : Match n m := by
  induction h with
  | v => exact .v _
  | ap _ _ l r => exact .ap l r
  | abs _ i => exact .abs i
  | mark l r g => exact .mark r l (Or.symm g)

theorem Anchor.subst (g : Anchor a b c d) (s t : A → T B) :
    Anchor (sub s a) (sub s b) (sub t c) (sub t d) := by
  rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

theorem Match.rename (h : Match m n) (r : A → B) : Match (ren r m) (ren r n) := by
  induction h generalizing B with
  | v => exact .v _
  | ap _ _ l u => exact .ap (l _) (u _)
  | abs _ i => exact .abs (i _)
  | mark l u g =>
    rw [BohmSeed.renAsSub,BohmSeed.renAsSub]
    exact .mark (l.subst _) (u.subst _) (g.subst _ _)

theorem Match.subst (h : Match m n) {s t : A → T B} (k : ∀ x, Match (s x) (t x)) :
    Match (sub s m) (sub t n) := by
  induction h generalizing B with
  | v => exact k _
  | ap _ _ l u => exact .ap (l k) (u k)
  | abs _ i =>
    apply Match.abs
    apply i
    intro x
    cases x with
    | none => exact .v _
    | some x => exact (k x).rename some
  | mark l u g => exact .mark (l.subst _) (u.subst _) (g.subst _ _)

theorem Match.cancelShift (h : Match (ren some m) (ren some n)) : Match m n := by
  have u := h.subst (s := plug I) (t := plug I) (fun _ => .refl _)
  rwa [cancel,cancel] at u

theorem Anchor.move {x y u v : T A} (g : Anchor a b c d)
    (i : Red a x) (j : Red b y) (k : Red c u) (l : Red d v) : Anchor x y u v := by
  have r : Rigid (I : T A) := normalRigid (by rfl)
  rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl ⟨r.eq i,r.eq j⟩
  · exact .inr ⟨r.eq k,r.eq l⟩

theorem expose (h : Shape a b m) : ∃ u, Red m (wrap u) := by
  obtain ⟨_,r,f⟩ := h.finish
  cases f with
  | raw => exact ⟨_,r.trans (unroll _ _)⟩
  | layer => exact ⟨_,r⟩

theorem inside (l : Shape a b m) (r : Shape c d n) (g : Anchor a b c d)
    (p₁ : Red m p) (q₁ : Red n q) : Match p q := by
  obtain ⟨_,_,i,j,f⟩ := l.follow p₁
  obtain ⟨_,_,k,t,v⟩ := r.follow q₁
  exact .mark f v (g.move i j k t)

/-- An external application consumes just the outer wrapper. -/
theorem cross {u z : T (Option A)} (l : Shape a b (lam u)) (r : Shape c d n)
    (g : Anchor a b c d) (h : Par u z) (k : Match p q) :
    ∃ v, Red (n ·ₗ q) v ∧ Match (sub (plug p) z) v := by
  obtain ⟨v,e⟩ := expose r
  obtain ⟨_,_,i,j,f⟩ := l.follow (.step (.lam h) .refl)
  obtain ⟨_,_,s,t,b'⟩ := r.follow e
  have guard := g.move i j s t
  refine ⟨q ·ₗ v, (Red.app e .refl).trans ?_,?_⟩
  · apply Red.trans Generator.fire
    rw [sub,sub,plug,cancel]
    exact .refl
  cases f with
  | layer f =>
    generalize eq : wrap v = x at b'
    cases b' <;> first | cases eq | skip
    cases wrapInj eq
    rw [sub,sub,plug,cancel]
    exact .ap k (.mark f (by assumption) (guard.imp And.symm And.symm))

theorem Match.par (h : Match m n) (s : Par m p) : ∃ q, Red n q ∧ Match p q := by
  induction s with
  | var =>
    cases h with
    | v => exact ⟨_,.refl,.v _⟩
    | mark l => cases l
  | lam t ih =>
    cases h with
    | abs a =>
      obtain ⟨_,r,g⟩ := ih a
      exact ⟨_,r.lam,.abs g⟩
    | mark l r g => exact ⟨_,.refl,inside l r g (.step (.lam t) .refl) .refl⟩
  | app t u ih jh =>
    cases h with
    | ap a b =>
      obtain ⟨_,r,g⟩ := ih a
      obtain ⟨_,d,f⟩ := jh b
      exact ⟨_,.app r d,.ap g f⟩
    | mark l r g => exact ⟨_,.refl,inside l r g (.step (.app t u) .refl) .refl⟩
  | root t u ih jh =>
    cases h with
    | mark l r g => exact ⟨_,.refl,inside l r g (.step (.root t u) .refl) .refl⟩
    | ap a b =>
      obtain ⟨_,d,f⟩ := jh b
      cases a with
      | abs e =>
        obtain ⟨_,r,g⟩ := ih e
        refine ⟨_,(Red.app r.lam d).trans Generator.fire,g.subst ?_⟩
        intro i
        cases i with
        | none => exact f
        | some => exact .v _
      | mark l r i =>
        obtain ⟨_,v,w⟩ := cross l r i t f
        exact ⟨_,(Red.app .refl d).trans v,w⟩

theorem Match.red (h : Match m n) (s : Red m p) : ∃ q, Red n q ∧ Match p q := by
  induction s generalizing n with
  | refl => exact ⟨_,.refl,h⟩
  | step t _ ih =>
    obtain ⟨_,v,w⟩ := h.par t
    obtain ⟨_,r,g⟩ := ih w
    exact ⟨_,v.trans r,g⟩

def Meet (m n : T A) := ∃ p q, Red m p ∧ Red n q ∧ Match p q

theorem Meet.symm (h : Meet m n) : Meet n m := by
  obtain ⟨_,_,i,j,k⟩ := h
  exact ⟨_,_,j,i,k.symm⟩

theorem Meet.left (h : Meet m n) (e : Beta m p) : Meet p n := by
  obtain ⟨_,_,i,j,k⟩ := h
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨_,a,b⟩ := i.confluent l
  obtain ⟨_,c,f⟩ := k.red a
  exact ⟨_,_,r.trans b,j.trans c,f⟩

theorem Meet.change (h : Meet m n) (l : Beta m p) (r : Beta n q) : Meet p q :=
  ((h.left l).symm.left r).symm

theorem inputs (R a b : Closed) : Meet (R ·ₗ enc a b) (R ·ₗ enc I I) :=
  ⟨_,_,.refl,.refl,.ap (.refl _) (.mark (.raw _ _) (.raw _ _) (.inr ⟨rfl,rfl⟩))⟩

end FrontierResearch.PairedReturn.Marks
