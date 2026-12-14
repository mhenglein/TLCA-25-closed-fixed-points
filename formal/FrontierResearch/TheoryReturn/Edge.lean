import FrontierResearch.SuffixReturn.Conflict

/-! Structural comparison for one equation between arbitrary closed T terms.
    Follow actual reducts of the four closed cells, retaining literal
    weakening at every binder. Adapted from SuffixReturn.Mark. -/
namespace FrontierResearch.TheoryReturn.Edge
open T Factor Slots Recurrence SuffixReturn
open Bohm (closedIn closedSelf closedSub)
local infixl:70 " ·ₗ " => T.app

structure Frame where
  a : Closed
  b : Closed
  c : Closed
  d : Closed

variable {g : Frame} {A B : Type} {m n p q a b c d : T A}

def Lit (i : Closed) (m : T A) :=
  ∃ x, Red i x ∧ m = closedIn x

theorem Lit.keep {i : Closed} (h : Lit i a) (s : A → T B) : Lit i (sub s a) := by
  obtain ⟨x,u,rfl⟩ := h
  exact ⟨x,u,closedSub _ _⟩

theorem Lit.move {i : Closed} (h : Lit i a) (w : Red a b) : Lit i b := by
  obtain ⟨x,u,rfl⟩ := h
  obtain ⟨z,v,r⟩ := unrename x w
  exact ⟨z,u.trans v,r⟩

theorem Lit.red {i x : Closed} (h : Lit i x) : Red i x := by
  obtain ⟨_,r,rfl⟩ := h
  rw [closedSelf]
  exact r

theorem Lit.notVar {i : Closed} {x : A} (h : Lit i (var x)) : False := by
  obtain ⟨t,_,e⟩ := h
  cases t with
  | var u => cases u
  | app | lam => cases e

theorem Lit.notHead {i : Closed} {x : A} (h : Lit i (var x ·ₗ a)) : False := by
  obtain ⟨t,_,e⟩ := h
  cases t with
  | var u => cases u
  | lam => cases e
  | app f =>
    cases f with
    | var u => cases u
    | app | lam => cases e

def Line (g : Frame) (a b c d : T A) :=
  Lit g.a a ∧ Lit g.b b ∧ Lit g.c c ∧ Lit g.d d

def Turn (g : Frame) (a b c d : T A) := Line g a b c d ∨ Line g b a d c
def Slot (g : Frame) (a b c d : T A) := Turn g a b c d ∨ Turn g c d a b

theorem Line.keep (h : Line g a b c d) (s t : A → T B) :
    Line g (sub s a) (sub s b) (sub t c) (sub t d) :=
  ⟨h.1.keep _,h.2.1.keep _,h.2.2.1.keep _,h.2.2.2.keep _⟩

theorem Line.move {x y u v : T A} (h : Line g a b c d)
    (i : Red a x) (j : Red b y) (k : Red c u) (l : Red d v) : Line g x y u v :=
  ⟨h.1.move i,h.2.1.move j,h.2.2.1.move k,h.2.2.2.move l⟩

theorem Slot.first (h : Slot g a b c d) : ∃ i, Lit i a := by
  rcases h with (p|p)|(p|p)
  · exact ⟨_,p.1⟩
  · exact ⟨_,p.2.1⟩
  · exact ⟨_,p.2.2.1⟩
  · exact ⟨_,p.2.2.2⟩

theorem Slot.subst (h : Slot g a b c d) (s t : A → T B) :
    Slot g (sub s a) (sub s b) (sub t c) (sub t d) :=
  h.imp (fun e => e.imp (fun i => i.keep s t) (fun i => i.keep s t))
    (fun e => e.imp (fun i => i.keep t s) (fun i => i.keep t s))

theorem Slot.move {x y u v : T A} (h : Slot g a b c d)
    (i : Red a x) (j : Red b y) (k : Red c u) (l : Red d v) : Slot g x y u v :=
  h.imp (fun e => e.imp (fun h => h.move i j k l) (fun h => h.move j i l k))
    (fun e => e.imp (fun h => h.move k l i j) (fun h => h.move l k j i))

theorem Slot.reverse (h : Slot g a b c d) : Slot g b a d c :=
  h.imp Or.symm Or.symm

variable {probe : Frame}

inductive Step (probe : Frame) : {A : Type} → T A → T A → Prop where
  | v {A : Type} (x : A) : Step probe (var x) (var x)
  | ap {A : Type} {f g m n : T A} : Step probe f g → Step probe m n → Step probe (app f m) (app g n)
  | abs {A : Type} {m n : T (Option A)} : Step probe m n → Step probe (lam m) (lam n)
  | mark {A : Type} {a b c d m n : T A} :
      Shape a b m → Shape c d n → Slot probe a b c d → Step probe m n

theorem Step.refl (m : T A) : Step probe m m := by
  induction m with
  | var => exact .v _
  | app _ _ l r => exact .ap l r
  | lam _ i => exact .abs i

theorem Step.symm (h : Step probe m n) : Step probe n m := by
  induction h with
  | v => exact .v _
  | ap _ _ l r => exact .ap l r
  | abs _ i => exact .abs i
  | mark l r g => exact .mark r l (Or.symm g)

theorem Step.rename (h : Step probe m n) (r : A → B) : Step probe (ren r m) (ren r n) := by
  induction h generalizing B with
  | v => exact .v _
  | ap _ _ l u => exact .ap (l _) (u _)
  | abs _ i => exact .abs (i _)
  | mark l u g =>
    rw [BohmSeed.renAsSub,BohmSeed.renAsSub]
    exact .mark (l.subst _) (u.subst _) (g.subst _ _)

theorem Step.subst (h : Step probe m n) {s t : A → T B} (k : ∀ x, Step probe (s x) (t x)) :
    Step probe (sub s m) (sub t n) := by
  induction h generalizing B with
  | v => exact k _
  | ap _ _ l u => exact .ap (l k) (u k)
  | abs _ i =>
    apply Step.abs
    apply i
    intro x
    cases x with
    | none => exact .v _
    | some x => exact (k x).rename some
  | mark l u g => exact .mark (l.subst _) (u.subst _) (g.subst _ _)

theorem Step.cancelShift (h : Step probe (ren some m) (ren some n)) : Step probe m n := by
  have u := h.subst (s := plug I) (t := plug I) (fun _ => .refl _)
  rwa [cancel,cancel] at u

theorem expose (h : Shape a b m) : ∃ u, Red m (wrap u) := by
  obtain ⟨_,r,f⟩ := h.finish
  cases f with
  | raw => exact ⟨_,r.trans (unroll _ _)⟩
  | layer => exact ⟨_,r⟩

theorem inside (l : Shape a b m) (r : Shape c d n) (g : Slot probe a b c d)
    (p₁ : Red m p) (q₁ : Red n q) : Step probe p q := by
  obtain ⟨_,_,i,j,f⟩ := l.follow p₁
  obtain ⟨_,_,k,t,v⟩ := r.follow q₁
  exact .mark f v (g.move i j k t)

/-- An external application consumes just the outer wrapper. -/
theorem cross {u z : T (Option A)} (l : Shape a b (lam u)) (r : Shape c d n)
    (g : Slot probe a b c d) (h : Par u z) (k : Step probe p q) :
    ∃ v, Red (n ·ₗ q) v ∧ Step probe (sub (plug p) z) v := by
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
    exact .ap k (.mark f (by assumption) guard.reverse)

theorem Step.par (h : Step probe m n) (s : Par m p) : ∃ q, Red n q ∧ Step probe p q := by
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

theorem Step.red (h : Step probe m n) (s : Red m p) : ∃ q, Red n q ∧ Step probe p q := by
  induction s generalizing n with
  | refl => exact ⟨_,.refl,h⟩
  | step t _ ih =>
    obtain ⟨_,v,w⟩ := h.par t
    obtain ⟨_,r,g⟩ := ih w
    exact ⟨_,v.trans r,g⟩

theorem Step.same (h : Step probe m n) (r : normal m = true) : m = n := by
  induction h with
  | v => rfl
  | ap _ _ i j =>
    simp only [normal,Bool.and_eq_true] at r
    rw [i r.1.2,j r.2]
  | abs _ i => exact congrArg lam (i r)
  | mark l => cases (PairedReturn.Read.noNormal l).symm.trans r

end FrontierResearch.TheoryReturn.Edge
