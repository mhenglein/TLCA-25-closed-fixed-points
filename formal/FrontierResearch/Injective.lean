import FrontierResearch.BohmSeed

/-! An injective transformation preserving all positive periods.
    The external partition theorem is NOT assumed as an axiom.
    'Realizes C' specifies its exact instance as an explicit hypothesis.
    All results involving such a C are conditional on that hypothesis. -/
namespace FrontierResearch.Injective
open T Factor
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {F G H X Y Z W C D : Closed} {m n : Nat}

def box (x y : T A) : T A := lam (var none ·ₗ ren some x ·ₗ ren some y)
def fst (x : T A) : T A := x ·ₗ K
def snd (x : T A) : T A := x ·ₗ const I

theorem subBox (s : A → T B) (x y : T A) :
    sub s (box x y) = box (sub s x) (sub s y) := by
  rw [box,sub,sub,sub,BohmSeed.shift,BohmSeed.shift]; rfl

theorem boxCongr {X Y Z W : T A} (a : Beta X Y) (b : Beta Z W) : Beta (box X Z) (box Y W) :=
  .lam (.app (.app .refl (weaken a some)) (weaken b some))

theorem fstBox (x y : Closed) : Beta (fst (box x y)) x := by
  apply Beta.trans Beta.root
  rw [sub,sub,cancel,cancel]
  exact (Beta.app Beta.root .refl).trans (constApply _ _)

theorem sndBox (x y : Closed) : Beta (snd (box x y)) y := by
  apply Beta.trans Beta.root
  rw [sub,sub,cancel,cancel]
  exact (Beta.app (constApply _ _) .refl).trans Beta.root

theorem project (h : Beta (box X Z) (box Y W)) : Beta X Y ∧ Beta Z W :=
  ⟨(fstBox _ _).symm.trans ((Beta.app h .refl).trans (fstBox _ _)),
   (sndBox _ _).symm.trans ((Beta.app h .refl).trans (sndBox _ _))⟩

def it (f : T A) : Nat → T A → T A
  | 0, x => x
  | k+1, x => f ·ₗ it f k x

def Periodic (f x : Closed) : Prop := ∃ k, Beta (it f (k+1) x) x

theorem itCongr (a : Beta F G) (k : Nat) (b : Beta X Y) :
    Beta (it F k X) (it G k Y) := by
  induction k with
  | zero => exact b
  | succ k ih => exact .app a ih

theorem periodicCongr (a : Beta F G) (b : Beta X Y) (u : Periodic F X) :
    Periodic G Y := by
  obtain ⟨k,d⟩ := u
  exact ⟨k,(itCongr a k.succ b).symm.trans (d.trans b)⟩

theorem itAdd (F : Closed) (m n : Nat) (X : Closed) :
    it F (m+n) X = it F n (it F m X) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,it,ih]; rfl

theorem times (h : Beta (it F m X) X) (n : Nat) : Beta (it F (m*n) X) X := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [Nat.mul_succ,itAdd]
    exact (itCongr .refl _ ih).trans h

/-- An endomorphism of any set is injective on its periodic points. -/
theorem cancelPeriodic (a : Periodic F X) (b : Periodic F Y)
    (c : Beta (F ·ₗ X) (F ·ₗ Y)) : Beta X Y := by
  obtain ⟨i,r⟩ := a
  obtain ⟨j,s⟩ := b
  have r' := times r (j+1)
  have s' := times s (i+1)
  rw [Nat.mul_comm] at s'
  obtain ⟨k,d⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos i) (Nat.succ_pos j)))
  rw [d,Nat.succ_eq_add_one,Nat.add_comm k 1,itAdd] at r' s'
  exact r'.symm.trans ((itCongr .refl k c).trans s')

/-- One family indexed by closed G,Z. A block contains precisely the
    encodings of G and a periodic input of G with first projection Z. -/
def Block (G Z t : Closed) : Prop :=
  ∃ x, Beta t (box G x) ∧ Periodic G x ∧ Beta (fst x) Z

theorem saturated (a : Block G Z X) (e : Beta X Y) : Block G Z Y := by
  obtain ⟨x,u,v,w⟩ := a
  exact ⟨x,e.symm.trans u,v,w⟩

theorem inBlock : Block G Z (box F X) ↔
    Beta F G ∧ Periodic F X ∧ Beta (fst X) Z := by
  constructor
  · rintro ⟨x,e,p,d⟩
    obtain ⟨a,b⟩ := project e
    exact ⟨a, periodicCongr a.symm b.symm p,(Beta.app b .refl).trans d⟩
  · rintro ⟨a,p,d⟩
    exact ⟨X,boxCongr a .refl,periodicCongr a .refl p,d⟩

theorem contained (a : Block F Z X) (b : Block G W X) (u : Block F Z Y) :
    Block G W Y := by
  obtain ⟨x,h,_,d⟩ := a
  obtain ⟨e,_,k⟩ := inBlock.mp (saturated b h)
  obtain ⟨y,c,p,r⟩ := u
  exact ⟨y,c.trans (boxCongr e .refl),periodicCongr e .refl p,r.trans (d.symm.trans k)⟩

theorem equalOrDisjoint (a : Block F Z X) (b : Block G W X) (t : Closed) :
    Block F Z t ↔ Block G W t := ⟨contained a b,contained b a⟩

/-- The only input needed from Statman and Barendregt, Theorem 1.5. -/
def Realizes (C : Closed) : Prop := ∀ M N : Closed,
  Beta (C ·ₗ M) (C ·ₗ N) ↔ Beta M N ∨ ∃ G Z, Block G Z M ∧ Block G Z N

theorem kernel (r : Realizes C) (H X Y : Closed) :
    Beta (C ·ₗ box H X) (C ·ₗ box H Y) ↔
    Beta X Y ∨ (Periodic H X ∧ Periodic H Y ∧ Beta (fst X) (fst Y)) := by
  rw [r]
  constructor
  · rintro (e | ⟨g,z,a,b⟩)
    · exact .inl (project e).2
    obtain ⟨_,p,u⟩ := inBlock.mp a
    obtain ⟨_,q,v⟩ := inBlock.mp b
    exact .inr ⟨p,q,u.trans v.symm⟩
  · rintro (e | ⟨p,q,u⟩)
    · exact .inl (boxCongr .refl e)
    exact .inr ⟨H,fst Y,inBlock.mpr ⟨.refl,p,u⟩,inBlock.mpr ⟨.refl,q,.refl⟩⟩

/-- For each input function F we take the ordinary fixed point of
    g ↦ (x ↦ ⟨F (fst x), C ⟨g,x⟩⟩). There is no quotation of terms. -/
def cell (c f g x : T A) : T A := box (f ·ₗ fst x) (c ·ₗ box g x)
def body (c f g : T A) : T A :=
  lam (cell (ren some c) (ren some f) (ren some g) (var none))
def builder (c f : T A) : T A := lam (body (ren some c) (ren some f) (var none))
def lift (c f : T A) := point (builder c f)
def uniform (C : Closed) : Closed := lam (lift (ren some C) (var none))

theorem cellSub (s : A → T B) (c f g x : T A) :
    sub s (cell c f g x) = cell (sub s c) (sub s f) (sub s g) (sub s x) := by
  simp only [cell,subBox,sub,fst,K,up]; rfl

theorem bodySub (s : A → T B) (c f g : T A) :
    sub s (body c f g) = body (sub s c) (sub s f) (sub s g) := by
  rw [body,sub,cellSub,BohmSeed.shift,BohmSeed.shift,BohmSeed.shift]; rfl

theorem uniformApply (C F : Closed) : Beta (uniform C ·ₗ F) (lift C F) := by
  apply Beta.trans Beta.root
  simp only [lift,point,delta,sub,BohmSeed.shift,builder,bodySub,cancel]
  exact .refl

theorem unfoldLift (C F X : Closed) :
    Beta (lift C F ·ₗ X) (box (F ·ₗ fst X) (C ·ₗ box (lift C F) X)) := by
  apply Beta.trans (.app (pointFixed (builder C F)).symm .refl)
  apply Beta.trans (.app Beta.root .refl)
  rw [bodySub,cancel,cancel]
  apply Beta.trans Beta.root
  rw [cellSub,cancel,cancel,cancel]
  exact .refl

theorem mapped (C F X : Closed) (n : Nat) :
    Beta (fst (it (lift C F) n X)) (it F n (fst X)) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    exact (Beta.app (unfoldLift _ _ _) .refl).trans
      ((fstBox _ _).trans (.app .refl ih))

theorem reflects (r : Realizes C) (px : Periodic (lift C F) X)
    (py : Periodic (lift C F) Y) (e : Beta (fst X) (fst Y)) : Beta X Y := by
  have d := (kernel r _ _ _).mpr (.inr ⟨px,py,e⟩)
  exact cancelPeriodic px py ((unfoldLift _ _ _).trans
    ((boxCongr (.app .refl e) d).trans (unfoldLift _ _ _).symm))

def OneToOne (H : Closed) := ∀ X Y : Closed, Beta (H ·ₗ X) (H ·ₗ Y) → Beta X Y

theorem injective (r : Realizes C) (F : Closed) : OneToOne (lift C F) := by
  intro x y h
  have e := (project ((unfoldLift _ _ _).symm.trans (h.trans (unfoldLift _ _ _)))).2
  rcases (kernel r _ _ _).mp e with d | ⟨px,py,a⟩
  · exact d
  exact reflects r px py a

theorem itSub (s : A → T B) (f x : T A) (n : Nat) :
    sub s (it f n x) = it (sub s f) n (sub s x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [it,sub,ih]; rfl

/-- Supply the missing coordinate by a second, independent fixed point.
    Only the first projection of a positive iterate has been prescribed. -/
def feedback (C F : Closed) (n : Nat) (Z : Closed) : Closed :=
  let H := lift C F
  lam (ren some C ·ₗ box (ren some H)
    (it (ren some H) n (box (ren some Z) (var none))))

def back (C F : Closed) (n : Nat) (Z : Closed) : Closed :=
  box Z (point (feedback C F n Z))

theorem feedbackEq (C F : Closed) (n : Nat) (Z : Closed) :
    Beta (C ·ₗ box (lift C F) (it (lift C F) n (back C F n Z)))
      (point (feedback C F n Z)) := by
  refine Beta.trans (Beta.symm ?_) (pointFixed (feedback C F n Z))
  apply Beta.trans Beta.root
  rw [sub,cancel,subBox,cancel,itSub,cancel,subBox,cancel]
  exact .refl

theorem forth (h : Beta (it (lift C F) (n+1) X) X) :
    Beta (it F (n+1) (fst X)) (fst X) :=
  (mapped C F X _).symm.trans (.app h .refl)

theorem backPeriod (C : Closed) (h : Beta (it F (n+1) Z) Z) :
    Beta (it (lift C F) (n+1) (back C F n Z)) (back C F n Z) := by
  apply Beta.trans (unfoldLift _ _ _)
  apply boxCongr _ (feedbackEq _ _ _ _)
  exact (Beta.app .refl (mapped C F _ n)).trans
    ((itCongr .refl (n+1) (fstBox _ _)).trans h)

theorem backFst (r : Realizes C) (h : Beta (it (lift C F) (n+1) X) X) :
    Beta (back C F n (fst X)) X :=
  reflects r ⟨n,backPeriod C (forth h)⟩ ⟨n,h⟩ (fstBox _ _)

/-- Existence and uniqueness modulo β of a lift with a given positive period. -/
theorem liftPeriod (r : Realizes C) (h : Beta (it F (n+1) Z) Z) :
    ∃ X, Beta (it (lift C F) (n+1) X) X ∧ Beta (fst X) Z ∧
      ∀ Y, Periodic (lift C F) Y → Beta (fst Y) Z → Beta Y X :=
  ⟨back C F n Z,backPeriod C h,fstBox _ _,
   fun _ p d => reflects r p ⟨n,backPeriod C h⟩ (d.trans (fstBox _ _).symm)⟩

theorem samePeriods (r : Realizes C) (p : Periodic (lift C F) X) (n : Nat) :
    Beta (it (lift C F) (n+1) X) X ↔ Beta (it F (n+1) (fst X)) (fst X) := by
  refine ⟨forth,fun h => ?_⟩
  obtain ⟨y,d,_,u⟩ := liftPeriod r h
  have e := u X p .refl
  exact (itCongr .refl _ e).trans (d.trans e.symm)

theorem backCongr (C F : Closed) (h : Beta X Y) :
    Beta (back C F 0 X) (back C F 0 Y) := by
  have a : Beta (feedback C F 0 X) (feedback C F 0 Y) := by
    unfold feedback
    apply Beta.lam
    apply Beta.app .refl
    exact boxCongr .refl (boxCongr (weaken h some) .refl)
  have b : Beta (delta (feedback C F 0 X)) (delta (feedback C F 0 Y)) :=
    .lam (.app (weaken a some) .refl)
  exact boxCongr h (.app b b)

def fixedIso (r : Realizes C) (F : Closed) :
    Iso (Classes F) (Classes (lift C F)) where
  toFun := classMap (back C F 0) (fun h => backPeriod (n := 0) C h) (backCongr C F)
  fromFun := classMap fst (fun h => forth (n := 0) h) (fun h => .app h .refl)
  left := by
    intro x
    obtain ⟨⟨z,_⟩,rfl⟩ := Quotient.exists_rep x
    exact Quotient.sound (fstBox z _)
  right := by
    intro x
    obtain ⟨⟨z,h⟩,rfl⟩ := Quotient.exists_rep x
    exact Quotient.sound (backFst (n := 0) r h)

theorem representation (r : Realizes C) :
    ∃ U : Closed, ∀ F : Closed, ∃ H : Closed, Beta (U ·ₗ F) H ∧ OneToOne H ∧
      Nonempty (Iso (Classes F) (Classes H)) :=
  ⟨uniform C,fun f => ⟨lift C f,uniformApply _ _,injective r f,⟨fixedIso r f⟩⟩⟩

theorem dichotomyIff (r : Realizes C) :
    Dichotomy ↔ ∀ H, OneToOne H → Unique H ∨ Infinite H := by
  constructor
  · exact fun h f _ => h f
  intro h F
  rcases h _ (injective r F) with ⟨x,hx,u⟩ | ⟨v,hv,d⟩
  · refine .inl ⟨_,forth (n := 0) hx,fun y hy => ?_⟩
    exact (fstBox _ _).symm.trans (.app (u _ (backPeriod (n := 0) C hy)) .refl)
  · exact .inr ⟨fun i => fst (v i),fun i => forth (n := 0) (hv i),fun i j e =>
      d i j (reflects r ⟨0,hv i⟩ ⟨0,hv j⟩ e)⟩

/-! Controls independent of the existence of C. -/
theorem idPeriod (x : Closed) : Periodic ident x := ⟨0,identFixed x⟩

theorem blockTest (z : Closed) :
    ∃ x y, Block ident z (box ident x) ∧ Block ident z (box ident y) ∧ ¬ Beta x y := by
  refine ⟨box z (witness 0),box z (witness 1),
    inBlock.mpr ⟨.refl,idPeriod _,fstBox _ _⟩,
    inBlock.mpr ⟨.refl,idPeriod _,fstBox _ _⟩,fun e => ?_⟩
  cases witnessDistinct _ _ (project e).2

theorem noIdentity : ¬ Realizes ident := by
  intro h
  obtain ⟨x,y,a,b,d⟩ := blockTest ident
  have e := (h _ _).mpr (.inr ⟨ident,ident,a,b⟩)
  exact d (project ((identFixed _).symm.trans (e.trans (identFixed _)))).2

theorem noConstant (D : Closed) : ¬ Realizes (const D) := by
  intro h
  let x := box (witness 0) ident
  let y := box (witness 1) ident
  have e := (kernel h ident x y).mp ((constApply _ _).trans (constApply _ _).symm)
  have b : Beta (witness 0) (witness 1) := by
    rcases e with a | ⟨_,_,a⟩
    · exact (project a).1
    exact (fstBox _ _).symm.trans (a.trans (fstBox _ _))
  cases witnessDistinct _ _ b

/-- Reversing the coordinates gives a genuine cycle of least period two. -/
def swap : Closed := lam (box (snd (var none)) (fst (var none)))

theorem swapBox (X Y : Closed) : Beta (swap ·ₗ box X Y) (box Y X) := by
  apply Beta.trans Beta.root
  rw [subBox]
  exact boxCongr (sndBox _ _) (fstBox _ _)

theorem twoCycle :
    ∃ X, Beta (it swap 2 X) X ∧ ¬ Fixed swap X := by
  refine ⟨box (witness 0) (witness 1),
    (Beta.app .refl (swapBox _ _)).trans (swapBox _ _), fun h => ?_⟩
  cases witnessDistinct _ _ (project (h.symm.trans (swapBox _ _))).1

/-- Lifting existence alone needs no assumption on the second coordinate. -/
theorem twoCycleLift (C : Closed) :
    ∃ X, Beta (it (lift C swap) 2 X) X ∧ ¬ Fixed (lift C swap) X := by
  obtain ⟨x,b,h⟩ := twoCycle
  refine ⟨_,backPeriod (n := 1) C b,fun f => h ?_⟩
  have a := forth (n := 0) f
  exact (Beta.app .refl (fstBox _ _).symm).trans (a.trans (fstBox _ _))

end FrontierResearch.Injective
