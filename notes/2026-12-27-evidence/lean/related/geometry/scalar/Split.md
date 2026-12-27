# Split.lean

Historical Lean input for related/geometry/scalar. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Shorten
/- Question. Do two readings force a changed split on a common path,
   even when substitutions can be erased or copied below binders?
   This test uses literal normal calls and a second closed fixed value.
   The infinite walk and the counting implication are separate ordinary arguments. -/
namespace Geometry.Tags
open FrontierResearch FrontierResearch.T FrontierResearch.WeakHead
set_option autoImplicit false
variable {A B : Type} {m n p q z v u w : T A} {Q : Closed}
local infixl:70 " ◇ " => T.app

def I : T A := lam (var none)
def erase4 (m : T A) := const (const (const (const m)))
def D : T A := lam (lam (erase4 (var none ◇ I)))
def code (Q : Closed) : T A := ren Empty.elim Q
def P (Q : Closed) (a : T A) :=
  lam (var none ◇ D ◇ ren some (code Q : T A) ◇ ren some a ◇ (var none ◇ var none))
def U (Q : Closed) (a b : T A) := P Q a ◇ P Q b
def K (Q : Closed) (a b : T A) := P Q b ◇ D ◇ code Q ◇ a

theorem codeSub (Q : Closed) (s : A → T B) :
    sub s (code Q) = code Q := by
  have eq : (fun x : Empty => s (Empty.elim x)) =
      (fun x : Empty => var (Empty.elim x : B)) := by funext x; cases x
  rw [code,subRen,eq,code,← subRen Q Empty.elim T.var,subId]

theorem codeRen (Q : Closed) (r : A → B) :
    ren r (code Q) = code Q := by
  rw [code,renRen,code]
  congr 1
  funext x; cases x

theorem USub (Q : Closed) (a b : T A) (s : A → T B) :
    sub s (U Q a b) = U Q (sub s a) (sub s b) := by
  have e (x : T A) : sub (up s) (ren some x) = ren some (sub s x) := by
    rw [subRen,renSub]; rfl
  simp only [U,P,sub,e,codeSub]
  rfl

theorem URen (Q : Closed) (a b : T A) (r : A → B) :
    ren r (U Q a b) = U Q (ren r a) (ren r b) := by
  have e (x : T A) : ren (Option.map r) (ren some x) = ren some (ren r x) := by
    rw [renRen,renRen]; rfl
  simp only [U,P,ren,e,codeRen]
  rfl

theorem Pstep (Q : Closed) (a b : T A) :
    Head (P Q a ◇ b) (b ◇ D ◇ code Q ◇ a ◇ (b ◇ b)) := by
  unfold P
  have h (c : T (Option A)) : Head (lam c ◇ b) (sub (plug b) c) := .root
  have d := h (var none ◇ D ◇ ren some (code Q : T A) ◇ ren some a ◇ (var none ◇ var none))
  simp only [sub,plug,cancel] at d
  exact d

theorem openU (Q : Closed) (a b : T A) : Head (U Q a b) (K Q a b ◇ U Q b b) :=
  Pstep Q a (P Q b)

theorem constSub (x : T A) (s : A → T B) :
    sub s (const x) = const (sub s x) := by
  rw [const,sub,subRen,const,renSub]; rfl

theorem drop (x y : T A) : Head (const x ◇ y) x := by
  have h : Head (lam (ren some x) ◇ y) (sub (plug y) (ren some x)) := .root
  rwa [cancel] at h

/- The two applications take equally many left-spine steps up to
   the next root contraction, then the displayed root contraction. -/
inductive Spike : T A → T A → T A → T A → Prop where
  | root {a b : T (Option A)} {x y : T A} :
      Spike (lam a ◇ x) (lam b ◇ y) (sub (plug x) a) (sub (plug y) b)
  | left {l r j k x y t u : T A} :
      Head l j → Head r k → Spike (j ◇ x) (k ◇ y) t u →
      Spike (l ◇ x) (r ◇ y) t u

theorem last4 (a b : T A) (l r : T A) : Spike (const a ◇ l) (const b ◇ r) a b := by
  have h : Spike (lam (ren some a) ◇ l) (lam (ren some b) ◇ r)
      (sub (plug l) (ren some a)) (sub (plug r) (ren some b)) := .root
  rwa [cancel,cancel] at h

theorem prepare (Q : Closed) (a b c d : T A) :
    Spike (K Q a b) (K Q c d) (code Q ◇ I) (code Q ◇ I) := by
  have h₀ (r : T A) : Head (D ◇ D ◇ r) (lam (erase4 (var none ◇ I)) ◇ r) :=
    .left .root
  have h₁ (r : T A) : Head (lam (erase4 (var none ◇ I)) ◇ r) (erase4 (r ◇ I)) := by
    have h : Head (lam (erase4 (var none ◇ I)) ◇ r)
        (sub (plug r) (erase4 (var none ◇ I))) := .root
    simp only [erase4,constSub,sub,plug] at h
    exact h
  refine .left (.left (Pstep Q b D)) (.left (Pstep Q d D)) ?_
  refine .left (.left (.left (.left (h₀ _)))) (.left (.left (.left (h₀ _)))) ?_
  refine .left (.left (.left (.left (h₁ _)))) (.left (.left (.left (h₁ _)))) ?_
  refine .left (.left (.left (drop _ _))) (.left (.left (drop _ _))) ?_
  refine .left (.left (drop _ _)) (.left (drop _ _)) ?_
  refine .left (drop _ _) (drop _ _) ?_
  exact last4 _ _ _ _
end Geometry.Tags

namespace Geometry.Split
open FrontierResearch FrontierResearch.T FrontierResearch.WeakHead
open FrontierResearch.Factor FrontierResearch.Recurrence
open Geometry.Tags
set_option autoImplicit false
variable {A B : Type} {x y z u v w m n r s : T A}
variable {Q a b X : Closed}
local infixl:70 " ◇ " => T.app

def Can (x : T A) := ∃ c, Red x (lam c)
def Blind (x : T A) := ∀ {B : Type} (e : A → T B), ¬ Can (sub e x)

theorem blindCode (h : ¬ Can X) : Blind (code X : T A) := by
  intro B e
  rw [codeSub]
  rintro ⟨c,d⟩
  obtain ⟨t,p,k⟩ := unrename X d
  cases t with
  | var x => cases x
  | lam => exact h ⟨_,p⟩
  | app => cases k

theorem Blind.under (d : Blind x) (e : A → T B) : Blind (sub e x) := by
  intro C f
  rw [subSub]
  exact d _

theorem Blind.step (d : Blind x) (h : Par x y) : Blind y := by
  rintro B f ⟨c,k⟩
  exact d f ⟨c, .step (h.subst (fun _ => .refl _)) k⟩

theorem notBlind {b : T (Option A)} : ¬ Blind (lam b) :=
  fun d => d (@var A) ⟨_,.refl⟩

/-- Only head convergence is transported, not conversion. -/
inductive Veil : {A : Type} → T A → T A → Prop where
  | var {A : Type} (x : A) : Veil (.var x) (.var x)
  | leaf {A : Type} {x y : T A} : Blind x → Blind y → Veil x y
  | app {A : Type} {x y u v : T A} : Veil x y → Veil u v → Veil (x ◇ u) (y ◇ v)
  | lam {A : Type} {x y : T (Option A)} : Veil x y → Veil (.lam x) (.lam y)

theorem Veil.symm (h : Veil x y) : Veil y x := by
  induction h with
  | var => exact .var _
  | leaf f g => exact .leaf g f
  | app _ _ f g => exact .app f g
  | lam _ f => exact .lam f

theorem Veil.rename (h : Veil x y) (e : A → B) : Veil (ren e x) (ren e y) := by
  induction h generalizing B with
  | var => exact .var _
  | leaf f g =>
    apply Veil.leaf
    · intro C v
      rw [subRen]
      exact f _
    · intro C v
      rw [subRen]
      exact g _
  | app _ _ f g => exact .app (f _) (g _)
  | lam _ f => exact .lam (f _)

theorem Veil.subst (h : Veil x y) {e f : A → T B} (d : ∀ i, Veil (e i) (f i)) :
    Veil (sub e x) (sub f y) := by
  induction h generalizing B with
  | var => exact d _
  | leaf a b => exact .leaf (a.under _) (b.under _)
  | app _ _ a b => exact .app (a d) (b d)
  | lam _ a =>
    refine .lam (a ?_)
    rintro (_|i)
    · exact .var _
    · exact (d i).rename _

theorem Veil.abs {a : T (Option A)} (h : Veil (T.lam a) x) :
    ∃ b, x = T.lam b ∧ Veil a b := by
  cases h with
  | leaf f _ => exact False.elim (notBlind f)
  | lam f => exact ⟨_,rfl,f⟩

theorem Veil.step (p : Par x z) (h : Veil x y) : ∃ t, Par y t ∧ Veil z t := by
  induction p with
  | var => exact ⟨_,.refl _,h⟩
  | lam p f =>
    obtain ⟨_,rfl,a⟩ := h.abs
    obtain ⟨_,q,e⟩ := f a
    exact ⟨_,.lam q,.lam e⟩
  | app p q f g =>
    cases h with
    | leaf a b => exact ⟨_,.refl _,.leaf (a.step (.app p q)) b⟩
    | app a b =>
      obtain ⟨_,k,c⟩ := f a
      obtain ⟨_,l,d⟩ := g b
      exact ⟨_,.app k l,.app c d⟩
  | root p q f g =>
    cases h with
    | leaf a b => exact ⟨_,.refl _,.leaf (a.step (.root p q)) b⟩
    | app a b =>
      obtain ⟨_,rfl,e⟩ := a.abs
      obtain ⟨_,k,c⟩ := f e
      obtain ⟨_,l,d⟩ := g b
      refine ⟨_,.root k l,c.subst ?_⟩
      rintro (_|i)
      · exact d
      · exact .var _

theorem Veil.transfer (p : Red x z) (h : Veil x y) : ∃ t, Red y t ∧ Veil z t := by
  induction p generalizing y with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ f =>
    obtain ⟨_,q,e⟩ := Veil.step a h
    obtain ⟨_,k,g⟩ := f e
    exact ⟨_,.step q k,g⟩

theorem Veil.can (h : Veil x y) (k : Can x) : Can y := by
  obtain ⟨b,p⟩ := k
  obtain ⟨_,q,e⟩ := Veil.transfer p h
  obtain ⟨_,rfl,_⟩ := e.abs
  exact ⟨_,q⟩

theorem zeroApp (d : ¬ Can x) (e : Red (x ◇ y) z) :
    ∃ f t, z = f ◇ t ∧ Red x f ∧ Red y t := by
  generalize he : x ◇ y = h at e
  induction e generalizing x y with
  | refl => exact ⟨_,_,he.symm,.refl,.refl⟩
  | step p _ f =>
    cases he
    cases p with
    | root => exact False.elim (d ⟨_,.refl⟩)
    | app a b =>
      have k : ¬ Can _ := fun ⟨c,l⟩ => d ⟨c,.step a l⟩
      obtain ⟨_,_,rfl,r,s⟩ := f k rfl
      exact ⟨_,_,rfl,.step a r,.step b s⟩

theorem cancelZero (a : ¬ Can x) (b : ¬ Can u) (p : Beta (x ◇ y) (u ◇ v)) :
    Beta x u ∧ Beta y v := by
  obtain ⟨_,r,s⟩ := churchRosser.mp p
  obtain ⟨_,_,rfl,f,g⟩ := zeroApp a r
  obtain ⟨_,_,e,i,j⟩ := zeroApp b s
  cases e
  exact ⟨churchRosser.mpr ⟨_,f,i⟩,churchRosser.mpr ⟨_,g,j⟩⟩

theorem cancelLam {c d : T (Option A)} (p : Beta (lam c) (lam d)) : Beta c d := by
  obtain ⟨_,r,s⟩ := churchRosser.mp p
  obtain ⟨_,rfl,f⟩ := Shorten.binder r
  obtain ⟨_,e,g⟩ := Shorten.binder s
  cases e
  exact churchRosser.mpr ⟨_,f,g⟩


abbrev half (Q a : Closed) : T A := P Q (code a)
abbrev call (Q a : Closed) : T A := half Q a ◇ half Q a
abbrev pending (Q a : Closed) : T A := Tags.K Q (code a) (code a)

theorem codeInj (h : (code a : T A) = code b) : a = b := by
  have e := congrArg (sub (fun _ : A => ident)) h
  have k : (fun x : Empty => (fun _ : A => ident) (Empty.elim x)) = var := by
    funext x; cases x
  simp only [Tags.code,subRen,k,subId] at e
  exact e

theorem callInj (h : (call Q a : T A) = call Q b) : a = b := by
  have e := (T.app.inj (T.app.inj (T.lam.inj (T.app.inj h).1)).1).2
  have k := congrArg (sub (plug (Tags.I : T A))) e
  rw [cancel,cancel] at k
  exact codeInj k

theorem normalRen (x : T A) (f : A → B) : normal (ren f x) = normal x := by
  induction x generalizing B with
  | var => rfl
  | lam _ t => exact t _
  | app m n l r =>
    have e : absHead (ren f m) = absHead m := by cases m <;> rfl
    simp only [ren,normal,e,l,r]

theorem halfNormal (q : normal Q = true) (d : normal a = true) :
    normal (half Q a : T A) = true := by
  simp only [half,P,normal,absHead,Tags.code,normalRen,q,d]
  rfl

theorem kStep (Q a : Closed) : Path (pending Q a : T A) (code Q ◇ Tags.I) := by
  have h : ∀ {i j k l : T A}, Tags.Spike i j k l → Path i k := by
    intro i j k l g
    induction g with
    | root => exact .step .root .refl
    | left p _ _ ih => exact .step (.left p) ih
  exact h (prepare Q (code a) (code a) (code a) (code a))

theorem kFixed (a : Closed) (f : Fixed (Q ◇ ident) X) :
    Beta (pending Q a ◇ code X : T A) (code X) :=
  (Beta.app (kStep Q a).red.sound .refl).trans (Factor.weaken f Empty.elim)

/-- An unmarked term may contain the same literal seed too. -/
inductive Track (Q a X : Closed) : {A : Type} → T A → T A → Prop where
  | var {A : Type} (x : A) : Track Q a X (.var x) (.var x)
  | mark {A : Type} : Track Q a X (call Q a : T A) (code X)
  | app {A : Type} {x y u v : T A} :
      Track Q a X x u → Track Q a X y v → Track Q a X (x ◇ y) (u ◇ v)
  | lam {A : Type} {x u : T (Option A)} :
      Track Q a X x u → Track Q a X (.lam x) (.lam u)

theorem Track.same (x : T A) : Track Q a X x x := by
  induction x with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ f => exact .lam f

theorem Track.rename (h : Track Q a X x y) (e : A → B) :
    Track Q a X (ren e x) (ren e y) := by
  induction h generalizing B with
  | var => exact .var _
  | mark =>
    change Track Q a X (ren e (U Q _ _)) _
    rw [URen,codeRen,codeRen]
    exact .mark
  | app _ _ f g => exact .app (f _) (g _)
  | lam _ f => exact .lam (f _)

theorem Track.subst (h : Track Q a X x y) {e f : A → T B} (d : ∀ i, Track Q a X (e i) (f i)) :
    Track Q a X (sub e x) (sub f y) := by
  induction h generalizing B with
  | var => exact d _
  | mark =>
    change Track Q a X (sub e (U Q _ _)) _
    rw [USub,codeSub,codeSub]
    exact .mark
  | app _ _ l r => exact .app (l d) (r d)
  | lam _ l =>
    refine .lam (l ?_)
    rintro (_|i)
    · exact .var _
    · exact (d i).rename _

theorem Track.neutral (h : Track Q a X x y) (d : normal x = true) : x = y := by
  induction h with
  | var => rfl
  | mark => contradiction
  | app _ _ f g =>
    have e := Bool.and_eq_true_iff.mp d
    rw [f (Bool.and_eq_true_iff.mp e.1).2,g e.2]
  | lam _ f => exact congrArg T.lam (f d)

theorem Track.abs {d : T (Option A)} (e : Track Q a X (T.lam d) x) :
    ∃ c, x = T.lam c ∧ Track Q a X d c := by
  cases e with
  | lam h => exact ⟨_,rfl,h⟩

theorem Track.atApp (e : Track Q a X (x ◇ y) z) :
    x ◇ y = call Q a ∨ ∃ l r, z = l ◇ r ∧ Track Q a X x l ∧ Track Q a X y r := by
  cases e with
  | mark => exact .inl rfl
  | app h k => exact .inr ⟨_,_,rfl,h,k⟩

theorem Track.other (e : Track Q b X (call Q a : T A) z) (ne : a ≠ b)
    (q : normal Q = true) (d : normal a = true) : z = call Q a := by
  rcases e.atApp with k | ⟨_,_,rfl,l,r⟩
  · exact False.elim (ne (callInj k))
  · rw [←l.neutral (halfNormal q d),←r.neutral (halfNormal q d)]

theorem Track.veil (e : Track Q a X x y) (q : Blind (call Q a : T A))
    (d : ¬ Can X) : Veil x y := by
  induction e with
  | var => exact .var _
  | mark => exact .leaf q (blindCode d)
  | app _ _ l r => exact .app (l q) (r q)
  | @lam A _ _ _ l =>
    apply Veil.lam
    apply l
    have h : Blind (sub (fun i : A => T.var (some i)) (call Q a)) := q.under _
    change Blind (sub _ (U Q _ _)) at h
    rw [USub,codeSub] at h
    exact @h


theorem callPar (h : Par (call Q a : T A) z) (q : normal Q = true) (d : normal a = true) :
    z = call Q a ∨ z = pending Q a ◇ call Q a := by
  have f : Rigid (half Q a : T A) := normalRigid (halfNormal q d)
  cases h with
  | app l r => exact .inl (by rw [f l,f r])
  | root l r =>
    cases T.lam.inj (f (.lam l))
    cases f r
    exact .inr (Head.det .root (openU Q (code a) (code a)))

theorem Track.step (h : Track Q a X x y) (p : Par x z)
    (q : normal Q = true) (d : normal a = true) (fix : Fixed (Q ◇ ident) X) :
    ∃ t, Track Q a X z t ∧ Beta y t := by
  induction h with
  | var => cases p; exact ⟨_,.var _,.refl⟩
  | mark =>
    rcases callPar p q d with rfl | rfl
    · exact ⟨_,.mark,.refl⟩
    · exact ⟨_,.app (same _) .mark,(kFixed a fix).symm⟩
  | lam _ l =>
    cases p with
    | lam e =>
      obtain ⟨_,j,k⟩ := l e
      exact ⟨_,.lam j,.lam k⟩
  | app h g l r =>
    cases p with
    | app j k =>
      obtain ⟨_,u,f⟩ := l j
      obtain ⟨_,v,a⟩ := r k
      exact ⟨_,.app u v,.app f a⟩
    | root j k =>
      obtain ⟨_,rfl,u⟩ := h.abs
      obtain ⟨t,tv,wt⟩ := l (.lam j)
      obtain ⟨_,rfl,g'⟩ := tv.abs
      obtain ⟨_,v,f⟩ := r k
      refine ⟨_,g'.subst ?_, (Beta.app wt f).trans .root⟩
      rintro (_|i)
      · exact v
      · exact .var _

theorem Track.follow (h : Track Q a X x y) (p : Red x z)
    (q : normal Q = true) (d : normal a = true) (fix : Fixed (Q ◇ ident) X) :
    ∃ t, Track Q a X z t ∧ Beta y t := by
  induction p generalizing y with
  | refl => exact ⟨_,h,.refl⟩
  | step k _ l =>
    obtain ⟨_,g,u⟩ := h.step k q d fix
    obtain ⟨_,v,r⟩ := l g
    exact ⟨_,v,u.trans r⟩


theorem callBlind (p : ¬ Can (call Q a : Closed)) : Blind (call Q a : T A) := by
  have d : Blind (ren (Empty.elim : Empty → A) (U Q (code a) (code a))) := blindCode p
  rw [URen,codeRen] at d
  exact @d

theorem renId (x : T A) (f : A → A) (e : ∀ i, f i = i) : ren f x = x := by
  induction x with
  | var i => exact congrArg T.var (e i)
  | app _ _ l r => rw [ren,l _ e,r _ e]
  | lam _ l =>
    rw [ren]
    apply congrArg T.lam
    apply l
    rintro (_|i)
    · rfl
    · exact congrArg some (e i)

theorem codeSelf (X : Closed) : (code X : Closed) = X := renId X _ (by intro i; cases i)

/-- The three terms are the default, red-only change and blue-only change.
    No mixed change is used. -/
def Good (x y z : T A) := Beta y z ∧ ¬ Beta x y

theorem Good.symm (p : Good x y z) : Good x z y :=
  ⟨p.1.symm,fun h => p.2 (h.trans p.1.symm)⟩

/-- All ancestors on the returned path are distinguishing, with the two
    changes beta equal to one another. The end explicitly names a moving
    split and retains both individual histories for its two children. -/
inductive Found (Q a b X : Closed) : {A : Type} → T A → T A → T A → Prop where
  | hit {A : Type} {x y u v s t : T A} :
      Track Q a X x u → Track Q a X y v → Track Q b X x s → Track Q b X y t →
      Good (x ◇ y) (u ◇ v) (s ◇ t) → ¬ (Beta u s ∧ Beta v t) →
      Can x → Can u → Can s → Found Q a b X (x ◇ y) (u ◇ v) (s ◇ t)
  | left {A : Type} {x y u v s t : T A} :
      Good (x ◇ y) (u ◇ v) (s ◇ t) → Found Q a b X x u s →
      Found Q a b X (x ◇ y) (u ◇ v) (s ◇ t)
  | right {A : Type} {x y u v s t : T A} :
      Good (x ◇ y) (u ◇ v) (s ◇ t) → Found Q a b X y v t →
      Found Q a b X (x ◇ y) (u ◇ v) (s ◇ t)
  | body {A : Type} {x u s : T (Option A)} :
      Good (.lam x) (.lam u) (.lam s) → Found Q a b X x u s →
      Found Q a b X (.lam x) (.lam u) (.lam s)

structure Setup (Q a b X : Closed) : Prop where
  normalQ : normal Q = true
  red : normal a = true
  blue : normal b = true
  diff : a ≠ b
  first : ¬ Can (call Q a : Closed)
  second : ¬ Can (call Q b : Closed)
  opaqueX : ¬ Can X

theorem locate (ctx : Setup Q a b X)
    (r : Track Q a X x y) (s : Track Q b X x z) (g : Good x y z) :
    Found Q a b X x y z := by
  induction x with
  | var => cases r; exact False.elim (g.2 .refl)
  | lam _ f =>
    obtain ⟨_,rfl,u⟩ := r.abs
    obtain ⟨_,rfl,v⟩ := s.abs
    exact .body g (f u v ⟨cancelLam g.1,fun e => g.2 (.lam e)⟩)
  | @app A x t l k =>
    rcases r.atApp with e | ⟨u,v,rfl,ru,rv⟩
    · rw [e] at g s
      rw [s.other ctx.diff ctx.normalQ ctx.red] at g
      exact False.elim (g.symm.2 .refl)
    rcases s.atApp with e | ⟨i,j,rfl,si,sj⟩
    · rw [e] at g r
      exact False.elim (g.2 (by rw [r.other ctx.diff.symm ctx.normalQ ctx.blue]; exact .refl))
    by_cases h : Beta u i ∧ Beta v j
    · by_cases d : Beta x u
      · exact .right g (k rv sj ⟨h.2,fun e => g.2 (.app d e)⟩)
      · exact .left g (l ru si ⟨h.1,d⟩)
    · have p := ru.veil (callBlind ctx.first) ctx.opaqueX
      have q := si.veil (callBlind ctx.second) ctx.opaqueX
      have c : Can x := by
        by_cases c : Can x
        · exact c
        · exact False.elim (h (cancelZero (fun f => c (p.symm.can f))
              (fun f => c (q.symm.can f)) g.1))
      exact .hit ru rv si sj g h c (p.can c) (q.can c)

/-- Any common reduct works, without minimality or a choice of head strategy. -/
theorem collision (ctx : Setup Q a b X) (fix : Fixed (Q ◇ ident) X)
    (d : ¬ Beta (call Q a) X) {S : Closed}
    (l : Red (call Q a) S) (r : Red (call Q b) S) :
    ∃ R B, Track Q a X S R ∧ Track Q b X S B ∧
      Beta X R ∧ Beta X B ∧ Found Q a b X S R B := by
  obtain ⟨R,g,e⟩ := Track.follow .mark l ctx.normalQ ctx.red fix
  obtain ⟨B,h,f⟩ := Track.follow .mark r ctx.normalQ ctx.blue fix
  rw [codeSelf] at e f
  exact ⟨R,B,g,h,e,f,locate ctx g h ⟨e.symm.trans f,fun p => d (l.sound.trans (p.trans e.symm))⟩⟩

#print axioms locate
#print axioms collision
end Geometry.Split


```
