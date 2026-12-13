import FrontierResearch.Generator

/-! Simultaneous nonrecurrence and universal generation for every attainable
    fixed-point count. Only the input function will have a simple type. -/
namespace FrontierResearch.AllPoints
open T Factor BohmView Bohm Recurrence Generator
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {m n : T A} {F X Y Z D : Closed}

theorem throughPart (p : Part X m) (g : Generates X D) : Generates m D := by
  induction p with
  | here => exact generatesRen g Empty.elim
  | left _ ih => exact generatesLeft ih
  | right _ ih => exact generatesRight ih
  | under _ ih => exact generatesUnder ih

theorem throughTerm (h : Generates m X) (g : Generates X D) : Generates m D := by
  obtain ⟨_,r,p⟩ := h
  exact generatesBack r (throughPart p g)

theorem producesSelf (X : Closed) : Generates X X := ⟨_,.refl,partSelf _⟩

theorem producesStep (h : Red X Y) : Generates X Y := ⟨_,h,partSelf _⟩

/-- Right child continuation, then left child continuation. -/
def joinRight (c a : T A) : T A :=
  lam (ren some c ·ₗ (ren some a ·ₗ var none))

def joinLeft (u c : T A) : T A :=
  lam (ren some u ·ₗ joinRight (ren some c) (var none))

def choices (s r c : T A) : T A :=
  s ·ₗ (c ·ₗ S) ·ₗ (c ·ₗ K) ·ₗ (c ·ₗ I) ·ₗ
    (r ·ₗ joinLeft r c) ·ₗ (r ·ₗ I) ·ₗ r

/-- W = λu c s. s (c S) (c K) (c I) (u u (λa. u u (λb. c (a b)))) (u u I) (u u). -/
def W : T A :=
  lam (lam (lam (choices (var none)
    (var (some (some none)) ·ₗ var (some (some none))) (var (some none)))))

def U : T A := W ·ₗ W

def opened : T A := lam (lam (choices (var none) U (var (some none))))

theorem wNormal : normal (W : T A) = true := rfl

theorem unfoldU : Par (U : T A) opened :=
  .root (.refl _) (.refl _)

theorem applyU (c : T A) :
    Red (U ·ₗ c) (lam (choices (var none) U (ren some c))) :=
  .step (.app unfoldU (.refl _)) (.step (.root (.refl _) (.refl _)) .refl)

theorem joinRightRed (c a b : Closed) :
    Red (joinRight c a ·ₗ b) (c ·ₗ (a ·ₗ b)) := by
  apply Red.trans fire
  rw [sub,sub,cancel,cancel]; exact .refl

theorem joinLeftRed (c a : Closed) :
    Red (joinLeft U c ·ₗ a) (U ·ₗ joinRight c a) := by
  apply Red.trans fire
  rw [sub,cancel,joinRight,sub,sub,BohmSeed.shift,cancel]
  exact .refl

theorem joinRen (c : Closed) :
    ren some (joinLeft U c) = joinLeft U (ren some c) := by
  simp only [joinLeft,joinRight,ren,renRen]
  rfl

/-- Build the requested application tree before applying the continuation.
    In particular the tree need not be normalizing. -/
theorem plant (e : Program) (c : Closed) : Generates (U ·ₗ c) (c ·ₗ eval e) := by
  induction e generalizing c with
  | leaf x => nomatch x
  | s =>
    apply generatesBack (applyU c)
    apply generatesUnder
    iterate 5 apply generatesLeft
    exact generatesRight (generatesRen (producesSelf (c ·ₗ S)) some)
  | k =>
    apply generatesBack (applyU c)
    apply generatesUnder
    iterate 4 apply generatesLeft
    exact generatesRight (generatesRen (producesSelf (c ·ₗ K)) some)
  | i =>
    apply generatesBack (applyU c)
    apply generatesUnder
    iterate 3 apply generatesLeft
    exact generatesRight (generatesRen (producesSelf (c ·ₗ I)) some)
  | node l r ih jh =>
    have g : Generates (U ·ₗ joinLeft U c) (c ·ₗ (eval l ·ₗ eval r)) :=
      throughTerm (ih _) (generatesBack (joinLeftRed _ _)
        (throughTerm (jh _) (producesStep (joinRightRed _ _ _))))
    have v := generatesRen g some
    rw [ren,joinRen] at v
    exact generatesBack (applyU c)
      (generatesUnder (generatesLeft (generatesLeft (generatesRight v))))

theorem universalU : Universal U := by
  intro d
  have r : Red (I ·ₗ eval (compile d)) d :=
    Red.trans fire (compileRed d)
  have h : Generates (U ·ₗ I) d :=
    throughTerm (plant (compile d) I) (producesStep r)
  have g := generatesRen (generatesRen h some) some
  exact generatesBack (.step unfoldU .refl)
    (generatesUnder (generatesUnder (generatesLeft (generatesRight g))))

/-- Follow the last argument under two binders. The rest of the
    variable-headed expression can reduce arbitrarily. -/
inductive Trail : {A : Type} → Nat → T A → Prop where
  | base {A : Type} : Trail 0 (U : T A)
  | more {A : Type} {k : Nat} {l r : T (Option (Option A))} :
      Head none l → Trail k r → Trail (k+1) (lam (lam (app l r)))

variable {i j : Nat}

theorem openedTrail : Trail 1 (opened : T A) :=
  .more (.app (.app (.app (.app (.app .var))))) .base

theorem trailStep (h : Trail i m) (p : Par m n) :
    Trail i n ∨ Trail (i+1) n := by
  induction h with
  | base =>
    cases p with
    | app l r =>
      rw [normalRigid wNormal l, normalRigid wNormal r]
      exact .inl .base
    | root l r =>
      rw [T.lam.inj (normalRigid wNormal (.lam l)),normalRigid wNormal r]
      exact .inr openedTrail
  | more hd _ ih =>
    cases p with | lam a =>
    cases a with | lam b =>
    cases b with
    | app l r =>
      cases ih r with
      | inl t => exact .inl (.more (hd.par l) t)
      | inr t => exact .inr (.more (hd.par l) t)
    | root => cases hd

theorem trailRed (h : Trail i m) (r : Red m n) : ∃ j, i ≤ j ∧ Trail j n := by
  induction r generalizing i with
  | refl => exact ⟨_,Nat.le_refl _,h⟩
  | step p _ ih =>
    cases trailStep h p with
    | inl t => exact ih t
    | inr t =>
      obtain ⟨j,k,v⟩ := ih t
      exact ⟨j,Nat.le_trans (Nat.le_succ _) k,v⟩

theorem trailUnique (h : Trail i m) (r : Trail j m) : i = j := by
  induction h generalizing j with
  | base => cases r; rfl
  | more _ _ ih =>
    cases r with
    | more _ k => exact congrArg Nat.succ (ih k)

theorem trailAdvance (h : Trail i m) : ∃ n, Par m n ∧ Trail (i+1) n := by
  induction h with
  | base => exact ⟨_,unfoldU,openedTrail⟩
  | more hd _ ih =>
    obtain ⟨_,p,k⟩ := ih
    exact ⟨_,.lam (.lam (.app (.refl _) p)),.more hd k⟩

theorem noReturn (h : Trail i m) : ¬ Recurrent m := by
  obtain ⟨_,p,k⟩ := trailAdvance h
  intro a
  obtain ⟨_,b,t⟩ := trailRed k (a _ (.step p .refl))
  exact Nat.ne_of_lt b (trailUnique h t)

theorem trailGenerates (h : Trail i m) (D : Closed) : Generates m D := by
  induction h with
  | base => exact generatesRen (universalU D) Empty.elim
  | more _ _ ih => exact generatesUnder (generatesUnder (generatesRight ih))

/-- Every reduct is universal, and no reduct is recurrent. -/
theorem allReducts (r : Red U X) : Universal X ∧ ¬ Recurrent X := by
  obtain ⟨_,_,h⟩ := trailRed .base r
  exact ⟨trailGenerates h,noReturn h⟩

/-- Store the generator in one component and the original point in another. -/
def duo (d z : Closed) : Closed := lam (var none ·ₗ ren some d ·ₗ ren some z)

def put (z : Closed) := duo U z

def take (F x : Closed) := x ·ₗ const F

def transform (F : Closed) : Closed :=
  lam (lam (var none ·ₗ U ·ₗ (var (some none) ·ₗ ren some (ren some (const F)))))

theorem takePut (F z : Closed) : Beta (take F (put z)) (F ·ₗ z) := by
  unfold take put duo
  apply Beta.trans Beta.root
  rw [sub,sub,cancel,cancel]
  exact .app (constApply _ _) .refl

theorem putTake (F x : Closed) : Beta (transform F ·ₗ x) (put (take F x)) := by
  apply Beta.trans Beta.root
  rw [sub,sub,sub,sub,sub,sub,BohmSeed.shift,cancel]
  exact .refl

theorem putCongr (h : Beta X Y) : Beta (put X) (put Y) :=
  .lam (.app .refl (weaken h some))

theorem takeCongr (F : Closed) (h : Beta X Y) : Beta (take F X) (take F Y) :=
  .app h .refl

theorem putFixed (h : Fixed F X) : Fixed (transform F) (put X) :=
  (putTake _ _).trans (putCongr ((takePut _ _).trans h))

theorem takeFixed (h : Fixed (transform F) Y) : Fixed F (take F Y) :=
  (takePut _ _).symm.trans (takeCongr _ ((putTake _ _).symm.trans h))

def transformIso (F : Closed) : Iso (Classes F) (Classes (transform F)) where
  toFun := classMap put putFixed putCongr
  fromFun := classMap (take F) takeFixed (takeCongr F)
  left := by
    intro x
    obtain ⟨⟨z,h⟩,rfl⟩ := Quotient.exists_rep x
    exact Quotient.sound ((takePut _ _).trans h)
  right := by
    intro x
    obtain ⟨⟨z,h⟩,rfl⟩ := Quotient.exists_rep x
    exact Quotient.sound ((putTake _ _).symm.trans h)

theorem duoStep {x z : Closed} (p : Par (duo x z) Y) :
    ∃ b c, Par x b ∧ Par z c ∧ Y = duo b c := by
  cases p with | lam a =>
  cases a with | app d e =>
  cases d with | app f g =>
  cases f
  obtain ⟨_,u,rfl⟩ := unrenameStep x g
  obtain ⟨_,v,rfl⟩ := unrenameStep z e
  exact ⟨_,_,u,v,rfl⟩

theorem duoRed {x z : Closed} (p : Red (duo x z) Y) :
    ∃ b c, Red x b ∧ Red z c ∧ Y = duo b c := by
  generalize e : duo x z = m at p
  induction p generalizing x z with
  | refl => exact ⟨_,_,.refl,.refl,e.symm⟩
  | step p _ ih =>
    rw [← e] at p
    obtain ⟨_,_,u,v,h⟩ := duoStep p
    obtain ⟨_,_,a,b,t⟩ := ih h.symm
    exact ⟨_,_,.step u a,.step v b,t⟩

theorem duoReflect (h : Recurrent (duo X Z)) : Recurrent X := by
  intro y r
  have step : Red (duo X Z) (duo y Z) :=
    .lam (.app (.app .refl (renameRed r some)) .refl)
  obtain ⟨b,_,s,_,eq⟩ := duoRed (h _ step)
  have g : X = b := renInj some (fun _ _ => Option.some.inj)
    (T.app.inj (T.app.inj (T.lam.inj eq)).1).2
  rw [g]; exact s

theorem putRed (r : Red (put Z) Y) : Universal Y ∧ ¬ Recurrent Y := by
  obtain ⟨_,_,p,_,rfl⟩ := duoRed r
  obtain ⟨u,a⟩ := allReducts p
  exact ⟨fun d => generatesUnder (generatesLeft (generatesRight (generatesRen (u d) some))),
    fun h => a (duoReflect h)⟩

def Restricted (F : Closed) : Prop :=
  ∀ X, Fixed F X → Universal X ∧ ¬ Recurrent X

/-- An arbitrary convertible representative inherits the two conclusions,
    using all reducts of the displayed representative. -/
theorem fromReducts (h : Beta X Y) (r : ∀ Z, Red X Z → Universal Z ∧ ¬ Recurrent Z) :
    Universal Y ∧ ¬ Recurrent Y := by
  obtain ⟨_,u,v⟩ := churchRosser.mp h
  exact ⟨fun d => generatesBack v ((r _ u).1 d),
    fun a => (r _ (u.trans (a _ v))).2 a⟩

theorem transformRestricted (F : Closed) : Restricted (transform F) := by
  intro X h
  exact fromReducts ((putTake F X).symm.trans h) (fun _ => putRed)

theorem packReflect (h : Recurrent (pack X)) : Recurrent X := by
  intro y r
  have step : Red (pack X) (pack y) := .lam (.app .refl (renameRed r some))
  obtain ⟨b,s,eq⟩ := packRed _ (h _ step)
  have g : X = b := renInj some (fun _ _ => Option.some.inj) (T.app.inj (T.lam.inj eq)).2
  rw [g]; exact s

theorem compileRestricted (h : Restricted F) : Restricted (later (compile F)) := by
  intro X hx
  apply fromReducts ((packRead _ X).trans hx)
  intro z p
  obtain ⟨w,d,rfl⟩ := packRed _ p
  have fw : Fixed F w :=
    (Beta.app .refl d.sound.symm).trans ((readFixed hx).trans d.sound)
  obtain ⟨u,n⟩ := h _ fw
  exact ⟨fun t => generatesUnder (generatesRight (generatesRen (u t) some)),
    fun a => n (packReflect a)⟩

def encoded (F : Closed) := later (compile (transform F))

def composedIso (F : Closed) : Iso (Classes F) (Classes (encoded F)) :=
  let a := transformIso F
  let b := fixedIso (transform F)
  { toFun := fun x => b.toFun (a.toFun x)
    fromFun := fun y => a.fromFun (b.fromFun y)
    left := fun x => by rw [b.left, a.left]
    right := fun y => by rw [a.right]; exact b.right y }

/-- Every attainable size still occurs within the restricted family.
    Only the input combinator is typed. -/
theorem representation (F : Closed) :
    normal (encoded F) = true ∧ Typed Empty.elim (encoded F) laterTy ∧
    Restricted (encoded F) ∧ Nonempty (Iso (Classes F) (Classes (encoded F))) :=
  ⟨laterNormal _,typedLater _,compileRestricted (transformRestricted _),⟨composedIso F⟩⟩

theorem dichotomyBack (h : Unique (encoded F) ∨ Infinite (encoded F)) :
    Unique F ∨ Infinite F := by
  cases h with
  | inl s =>
    obtain ⟨x,hx,only⟩ := uniqueBack s
    refine .inl ⟨_,takeFixed hx,?_⟩
    intro y hy
    exact ((takePut F y).trans hy).symm.trans (takeCongr _ (only _ (putFixed hy)))
  | inr s =>
    obtain ⟨f,p,k⟩ := infiniteBack s
    refine .inr ⟨fun i => take F (f i),fun i => takeFixed (p i),?_⟩
    intro i j eq
    have a (n : Nat) := (putTake F (f n)).symm.trans (p n)
    exact k i j ((a i).symm.trans ((putCongr eq).trans (a j)))

theorem restrictedIff : Dichotomy ↔
    ∀ F : Closed, normal F = true → Typed Empty.elim F laterTy → Restricted F →
      Unique F ∨ Infinite F := by
  constructor
  · exact fun h F _ _ _ => h F
  · intro h F
    obtain ⟨a,b,c,_⟩ := representation F
    exact dichotomyBack (h _ a b c)

end FrontierResearch.AllPoints
