import FrontierResearch.SuffixReturn.Maps

/-! Adapt the replay of PairedReturn.Marks to one mixed input
    and two data. A consumed wrapper reverses both columns. -/
namespace FrontierResearch.SuffixReturn.Mark
open T Factor Slots Recurrence LiteralReturn Rules Stages
open Bohm (closedIn closedSelf closedSub)
local infixl:70 " ·ₗ " => T.app

structure Probe where
  setup : Data
  l : Pair
  r : Pair

variable {probe : Probe} {A B : Type} {m n p q a b c d : T A}

def Cell (probe : Probe) (i : Pair) (m : T A) :=
  (∃ v, m = lam v) ∧ Beta m (closedIn (labelTerm probe i))
where
  labelTerm (z : Probe) (t : Pair) := SwapLabels.label (op z.setup 0) t.1 t.2

def Row (probe : Probe) (a b c d : T A) :=
  Cell probe probe.l a ∧ Cell probe probe.r.swap b ∧
    ∃ i, (i = probe.l ∨ i = probe.r) ∧ Cell probe i c ∧ Cell probe i.swap d

def Directed (probe : Probe) (a b c d : T A) := Row probe a b c d ∨ Row probe b a d c
def Anchor (probe : Probe) (a b c d : T A) := Directed probe a b c d ∨ Directed probe c d a b

theorem Cell.keep {i : Pair} (g : Cell probe i a) (s : A → T B) : Cell probe i (sub s a) := by
  obtain ⟨⟨_,rfl⟩,h⟩ := g
  refine ⟨⟨_,rfl⟩,?_⟩
  have e := instantiate h s
  rwa [closedSub] at e

theorem Cell.move {i : Pair} (g : Cell probe i a) (l : Red a b) : Cell probe i b := by
  obtain ⟨⟨_,rfl⟩,h⟩ := g
  obtain ⟨_,e,_⟩ := Shorten.binder l
  exact ⟨⟨_,e⟩,l.sound.symm.trans h⟩

theorem Row.keep (g : Row probe a b c d) (s t : A → T B) :
    Row probe (sub s a) (sub s b) (sub t c) (sub t d) := by
  obtain ⟨l,r,_,i,u,v⟩ := g
  exact ⟨l.keep _,r.keep _,_,i,u.keep _,v.keep _⟩

theorem Row.move {x y u v : T A} (g : Row probe a b c d)
    (i : Red a x) (j : Red b y) (k : Red c u) (l : Red d v) : Row probe x y u v := by
  obtain ⟨t,r,_,w,h,s⟩ := g
  exact ⟨t.move i,r.move j,_,w,h.move k,s.move l⟩

theorem Anchor.subst (g : Anchor probe a b c d) (s t : A → T B) :
    Anchor probe (sub s a) (sub s b) (sub t c) (sub t d) :=
  g.imp (fun e => e.imp (fun i => i.keep s t) (fun i => i.keep s t))
    (fun e => e.imp (fun i => i.keep t s) (fun i => i.keep t s))

theorem Anchor.move {x y u v : T A} (g : Anchor probe a b c d)
    (i : Red a x) (j : Red b y) (k : Red c u) (l : Red d v) : Anchor probe x y u v :=
  g.imp (fun e => e.imp (fun h => h.move i j k l) (fun h => h.move j i l k))
    (fun e => e.imp (fun h => h.move k l i j) (fun h => h.move l k j i))

theorem Anchor.reverse (g : Anchor probe a b c d) : Anchor probe b a d c :=
  g.imp Or.symm Or.symm

theorem Row.abs (h : Row probe a b c d) :
    (∃ v, a = lam v) ∧ (∃ v, b = lam v) ∧ (∃ v, c = lam v) ∧ ∃ v, d = lam v := by
  obtain ⟨l,r,_,_,u,v⟩ := h
  exact ⟨l.1,r.1,u.1,v.1⟩

theorem Anchor.abs (h : Anchor probe a b c d) :
    (∃ v, a = lam v) ∧ (∃ v, b = lam v) ∧ (∃ v, c = lam v) ∧ ∃ v, d = lam v := by
  rcases h with (e|e)|(e|e) <;> obtain ⟨l,r,x,y⟩ := e.abs
  · exact ⟨l,r,x,y⟩
  · exact ⟨r,l,y,x⟩
  · exact ⟨x,y,l,r⟩
  · exact ⟨y,x,r,l⟩

inductive Match (probe : Probe) : {A : Type} → T A → T A → Prop where
  | v {A : Type} (x : A) : Match probe (var x) (var x)
  | ap {A : Type} {f g m n : T A} : Match probe f g → Match probe m n → Match probe (app f m) (app g n)
  | abs {A : Type} {m n : T (Option A)} : Match probe m n → Match probe (lam m) (lam n)
  | mark {A : Type} {a b c d m n : T A} :
      Shape a b m → Shape c d n → Anchor probe a b c d → Match probe m n

theorem Match.refl (m : T A) : Match probe m m := by
  induction m with
  | var => exact .v _
  | app _ _ l r => exact .ap l r
  | lam _ i => exact .abs i

theorem Match.symm (h : Match probe m n) : Match probe n m := by
  induction h with
  | v => exact .v _
  | ap _ _ l r => exact .ap l r
  | abs _ i => exact .abs i
  | mark l r g => exact .mark r l (Or.symm g)

theorem Match.rename (h : Match probe m n) (r : A → B) : Match probe (ren r m) (ren r n) := by
  induction h generalizing B with
  | v => exact .v _
  | ap _ _ l u => exact .ap (l _) (u _)
  | abs _ i => exact .abs (i _)
  | mark l u g =>
    rw [BohmSeed.renAsSub,BohmSeed.renAsSub]
    exact .mark (l.subst _) (u.subst _) (g.subst _ _)

theorem Match.subst (h : Match probe m n) {s t : A → T B} (k : ∀ x, Match probe (s x) (t x)) :
    Match probe (sub s m) (sub t n) := by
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

theorem Match.cancelShift (h : Match probe (ren some m) (ren some n)) : Match probe m n := by
  have u := h.subst (s := plug I) (t := plug I) (fun _ => .refl _)
  rwa [cancel,cancel] at u

theorem expose (h : Shape a b m) : ∃ u, Red m (wrap u) := by
  obtain ⟨_,r,f⟩ := h.finish
  cases f with
  | raw => exact ⟨_,r.trans (unroll _ _)⟩
  | layer => exact ⟨_,r⟩

theorem inside (l : Shape a b m) (r : Shape c d n) (g : Anchor probe a b c d)
    (p₁ : Red m p) (q₁ : Red n q) : Match probe p q := by
  obtain ⟨_,_,i,j,f⟩ := l.follow p₁
  obtain ⟨_,_,k,t,v⟩ := r.follow q₁
  exact .mark f v (g.move i j k t)

/-- An external application consumes just the outer wrapper. -/
theorem cross {u z : T (Option A)} (l : Shape a b (lam u)) (r : Shape c d n)
    (g : Anchor probe a b c d) (h : Par u z) (k : Match probe p q) :
    ∃ v, Red (n ·ₗ q) v ∧ Match probe (sub (plug p) z) v := by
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

theorem Match.par (h : Match probe m n) (s : Par m p) : ∃ q, Red n q ∧ Match probe p q := by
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

theorem Match.red (h : Match probe m n) (s : Red m p) : ∃ q, Red n q ∧ Match probe p q := by
  induction s generalizing n with
  | refl => exact ⟨_,.refl,h⟩
  | step t _ ih =>
    obtain ⟨_,v,w⟩ := h.par t
    obtain ⟨_,r,g⟩ := ih w
    exact ⟨_,v.trans r,g⟩

def Meet (probe : Probe) (m n : T A) := ∃ p q, Red m p ∧ Red n q ∧ Match probe p q

theorem Meet.symm (h : Meet probe m n) : Meet probe n m := by
  obtain ⟨_,_,i,j,k⟩ := h
  exact ⟨_,_,j,i,k.symm⟩

theorem Meet.left (h : Meet probe m n) (e : Beta m p) : Meet probe p n := by
  obtain ⟨_,_,i,j,k⟩ := h
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨_,a,b⟩ := i.confluent l
  obtain ⟨_,c,f⟩ := k.red a
  exact ⟨_,_,r.trans b,j.trans c,f⟩

theorem Meet.change (h : Meet probe m n) (l : Beta m p) (r : Beta n q) : Meet probe p q :=
  ((h.left l).symm.left r).symm

end FrontierResearch.SuffixReturn.Mark
