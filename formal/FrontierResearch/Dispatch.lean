import FrontierResearch.Order

/-! A normal function of order three with exactly the prescribed fixed classes.
    Its four branches return data, S, application and a recursive computation. -/
namespace FrontierResearch.Dispatch
open T Factor Order
open Factor.Ty
local infixl:70 " ·ₗ " => T.app
local infixr:61 " ⇒ₜ " => Ty.arr
variable {A B : Type} {x y : T A} {e : Program} {F X Y : Closed}

def first : T A := lam (lam (lam (lam (var (some (some (some none)))))))
def second : T A := lam (lam (lam (lam (var (some (some none))))))
def third : T A := lam (lam (lam (lam (var (some none)))))
def last : T A := lam (lam (lam (lam (var none))))
def Q : T A := lam (lam (lam (var (some none))))

theorem shift (s : A → T B) (t : T A) :
    sub (up s) (ren some t) = ren some (sub s t) := by
  rw [subRen,renSub]
  rfl

theorem select (a b c d : T A) :
    Beta (first ·ₗ a ·ₗ b ·ₗ c ·ₗ d) a ∧ Beta (second ·ₗ a ·ₗ b ·ₗ c ·ₗ d) b ∧
    Beta (third ·ₗ a ·ₗ b ·ₗ c ·ₗ d) c ∧ Beta (last ·ₗ a ·ₗ b ·ₗ c ·ₗ d) d := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    apply Beta.trans (.app (.app (.app Beta.root .refl) .refl) .refl)
    simp only [sub,up,plug]
    apply Beta.trans (.app (.app Beta.root .refl) .refl)
    simp only [sub,up,plug,shift,cancel]
    apply Beta.trans (.app Beta.root .refl)
    simp only [sub,up,plug,shift,cancel]
    apply Beta.trans Beta.root
    simp only [sub,plug,cancel]
    exact .refl

abbrev Five (A : Type) := Option (Option (Option (Option (Option A))))
def lift (z : T A) : T (Five A) :=
  ren some (ren some (ren some (ren some (ren some z))))

/-- λd t a b c. d t (a c (b c)) (a c) r -/
def frame (r : T (Five A)) : T A :=
  let d : T (Five A) := var (some (some (some (some none))))
  let t : T (Five A) := var (some (some (some none)))
  let a : T (Five A) := var (some (some none))
  let b : T (Five A) := var (some none)
  let c : T (Five A) := var none
  lam (lam (lam (lam (lam (d ·ₗ t ·ₗ (a ·ₗ c ·ₗ (b ·ₗ c)) ·ₗ (a ·ₗ c) ·ₗ r)))))

def box (w : T A) := frame (lift w)
def decodeAt (x : T A) := x ·ₗ last ·ₗ Q ·ₗ Q ·ₗ Q ·ₗ Q

theorem boxCongr (h : Beta x y) : Beta (box x) (box y) :=
  .lam (.lam (.lam (.lam (.lam (.app .refl
    (weaken (weaken (weaken (weaken (weaken h some) some) some) some) some))))))

theorem decCongr (h : Beta x y) : Beta (decodeAt x) (decodeAt y) :=
  .app (.app (.app (.app (.app h .refl) .refl) .refl) .refl) .refl

def finish (r : T (Five A)) (d t a b c : T A) : T A :=
  sub (plug c) (sub (up (plug b)) (sub (up (up (plug a)))
    (sub (up (up (up (plug t)))) (sub (up (up (up (up (plug d))))) r))))

theorem runFrame (r : T (Five A)) (d t a b c : T A) :
    Beta (frame r ·ₗ d ·ₗ t ·ₗ a ·ₗ b ·ₗ c)
      (d ·ₗ t ·ₗ (a ·ₗ c ·ₗ (b ·ₗ c)) ·ₗ (a ·ₗ c) ·ₗ finish r d t a b c) := by
  apply Beta.trans (.app (.app (.app (.app Beta.root .refl) .refl) .refl) .refl)
  simp only [sub,up,plug]
  apply Beta.trans (.app (.app (.app Beta.root .refl) .refl) .refl)
  simp only [sub,up,plug,shift,cancel]
  apply Beta.trans (.app (.app Beta.root .refl) .refl)
  simp only [sub,up,plug,shift,cancel]
  apply Beta.trans (.app Beta.root .refl)
  simp only [sub,up,plug,shift,cancel]
  apply Beta.trans Beta.root
  simp only [sub,plug,cancel]
  exact .refl

theorem decBox (z : T A) : Beta (decodeAt (box z)) z := by
  apply (runFrame _ _ _ _ _ _).trans
  apply (select _ _ _ _).2.2.2.trans
  simp only [finish,lift,shift,cancel]
  exact .refl

/-- On this image the selector laws hold even for open arguments. -/
def Framed (x : T A) := ∃ r, Beta x (frame r)

theorem Framed.lifted (h : Framed x) : Framed (lift x) := by
  obtain ⟨r,u⟩ := h
  have step {C : Type} {w : T C} (p : Framed w) : Framed (ren some w) := by
    obtain ⟨r',p'⟩ := p
    exact ⟨ren (Option.map (Option.map (Option.map (Option.map (Option.map some))))) r',
      weaken p' some⟩
  exact step (step (step (step (step ⟨r,u⟩))))

theorem Framed.data (h : Framed x) (t a b c : T A) : Beta (x ·ₗ first ·ₗ t ·ₗ a ·ₗ b ·ₗ c) t := by
  obtain ⟨r,h⟩ := h
  apply Beta.trans (.app (.app (.app (.app (.app h .refl) .refl) .refl) .refl) .refl)
  exact (runFrame _ _ _ _ _ _).trans (select _ _ _ _).1

theorem Framed.selectS (h : Framed x) : Beta (x ·ₗ second ·ₗ Q) S := by
  obtain ⟨r,h⟩ := h
  apply Beta.trans (.app (.app h .refl) .refl)
  apply Beta.trans (.app Beta.root .refl)
  simp only [sub,up,plug]
  apply Beta.trans Beta.root
  simp only [sub,up,plug,shift,cancel]
  exact .lam (.lam (.lam (select _ _ _ _).2.1))

theorem Framed.ap (h : Framed x) (a b c : T A) :
    Beta (x ·ₗ third ·ₗ Q ·ₗ a ·ₗ b ·ₗ c) (a ·ₗ c) := by
  obtain ⟨r,h⟩ := h
  apply Beta.trans (.app (.app (.app (.app (.app h .refl) .refl) .refl) .refl) .refl)
  exact (runFrame _ _ _ _ _ _).trans (select _ _ _ _).2.2.1

def q (x c : T A) := x ·ₗ first ·ₗ Q ·ₗ c ·ₗ c ·ₗ c
def s (x c : T A) := x ·ₗ first ·ₗ (x ·ₗ second ·ₗ Q) ·ₗ c ·ₗ c ·ₗ c
def ap (x c l r : T A) := x ·ₗ third ·ₗ Q ·ₗ l ·ₗ c ·ₗ r
def k (x c : T A) := ap x c (q x c) (q x c)
def z (x c : T A) := x ·ₗ last ·ₗ Q ·ₗ q x c ·ₗ q x c ·ₗ q x c

def code (x c : T A) : Program → T A
  | .leaf v => nomatch v
  | .s => s x c
  | .k => k x c
  | .i => ap x c (ap x c (s x c) (k x c)) (k x c)
  | .node l r => ap x c (code x c l) (code x c r)

def body (e : Program) (x c : T A) := ap x c (code x c e) (z x c)
def machine (e : Program) : Closed := lam (frame (body e (lift (var none)) (var none)))

theorem Framed.qCorrect (h : Framed x) (c : T A) : Beta (q x c) Q :=
  h.data _ _ _ _

theorem Framed.sCorrect (h : Framed x) (c : T A) : Beta (s x c) S :=
  (h.data _ _ _ _).trans h.selectS

theorem Framed.kCorrect (h : Framed x) (c : T A) : Beta (k x c) K :=
  (h.ap _ _ _).trans ((Beta.app (h.qCorrect _) (h.qCorrect _)).trans Beta.root)

theorem Framed.zCorrect (h : Framed x) (c : T A) : Beta (z x c) (decodeAt x) :=
  .app (.app (.app .refl (h.qCorrect _)) (h.qCorrect _)) (h.qCorrect _)

theorem skk : Beta (S ·ₗ K ·ₗ K : T A) I := by
  apply (applyS _ _).trans
  apply Beta.lam
  apply Beta.trans (.app Beta.root .refl)
  exact Beta.root

theorem Framed.evalCode (h : Framed x) (c : T A) (e : Program) (ρ : Empty → A) :
    Beta (code x c e) (ren ρ (eval e)) := by
  induction e with
  | leaf v => nomatch v
  | s => exact h.sCorrect _
  | k => exact h.kCorrect _
  | i =>
    apply (h.ap _ _ _).trans
    apply Beta.trans (.app ((h.ap _ _ _).trans (.app (h.sCorrect _) (h.kCorrect _))) (h.kCorrect _))
    exact skk
  | node _ _ l r => exact (h.ap _ _ _).trans (.app l r)

theorem subCode (f : A → T B) (x c : T A) (e : Program) :
    sub f (code x c e) = code (sub f x) (sub f c) e := by
  induction e with
  | leaf v => nomatch v
  | node _ _ l r => simp only [code,ap,sub,l,r]; rfl
  | _ => rfl

theorem step (e : Program) (X : Closed) :
    Beta (machine e ·ₗ X) (frame (body e (lift X) (var none))) := by
  apply Beta.trans Beta.root
  simp only [frame,body,ap,sub,subCode]
  exact .refl

theorem output (e : Program) (X : Closed) : Framed (machine e ·ₗ X) :=
  ⟨_,step e X⟩

theorem frameCongr {m n : T (Five A)} (h : Beta m n) : Beta (frame m) (frame n) :=
  .lam (.lam (.lam (.lam (.lam (.app .refl h)))))

theorem liftRen (X : T A) : lift X = ren (fun a => some (some (some (some (some a))))) X := by
  simp only [lift,renRen]

theorem run (F : Closed) (h : Framed X) :
    Beta (machine (compile F) ·ₗ X) (box (F ·ₗ decodeAt X)) := by
  apply (step _ _).trans
  apply frameCongr
  apply (h.lifted.ap _ _ _).trans
  change Beta _ (lift F ·ₗ lift (decodeAt X))
  apply Beta.app
  · rw [liftRen F]
    exact (h.lifted.evalCode _ _ _).trans (weaken (compileSound F) _)
  · exact h.lifted.zCorrect _

theorem boxFixed (h : Fixed F X) : Fixed (machine (compile F)) (box X) :=
  (run _ (show Framed (box X) from ⟨_,.refl⟩)).trans
    (boxCongr ((Beta.app .refl (decBox _)).trans h))

theorem fixedImage (h : Fixed (machine e) X) : Framed X :=
  ⟨_,h.symm.trans (step _ _)⟩

theorem readFixed (h : Fixed (machine (compile F)) X) : Fixed F (decodeAt X) :=
  (decBox _).symm.trans (decCongr ((run _ (fixedImage h)).symm.trans h))

theorem recover (h : Fixed (machine (compile F)) X) : Beta (box (decodeAt X)) X :=
  (boxCongr (readFixed h)).symm.trans ((run _ (fixedImage h)).symm.trans h)

def fixedIso (F : Closed) : Iso (Classes F) (Classes (machine (compile F))) where
  toFun := classMap box boxFixed boxCongr
  fromFun := classMap decodeAt readFixed decCongr
  left := by
    intro x
    obtain ⟨⟨z,_⟩,rfl⟩ := Quotient.exists_rep x
    exact Quotient.sound (decBox z)
  right := by
    intro x
    obtain ⟨⟨z,h⟩,rfl⟩ := Quotient.exists_rep x
    exact Quotient.sound (recover h)

theorem normalAp (x c : A) {l r : T A} (hl : normal l = true) (hr : normal r = true) :
    normal (ap (var x) (var c) l r) = true := by
  simp only [ap,normal,absHead,hl,hr]; rfl

theorem normalCode (x c : A) (e : Program) : normal (code (var x) (var c) e) = true := by
  induction e with
  | leaf v => nomatch v
  | node _ _ l r => exact normalAp _ _ l r
  | _ => rfl

theorem normalMachine (e : Program) : normal (machine e) = true := by
  let x : Five (Option Empty) := some (some (some (some (some none))))
  change (true && normal (body e (var x) (var none))) = true
  rw [Bool.true_and]
  exact normalAp _ _ (normalCode _ _ _) rfl

def p3 := o ⇒ₜ o ⇒ₜ o ⇒ₜ o
def p4 := o ⇒ₜ p3
def inputTy := p4 ⇒ₜ p3 ⇒ₜ p3
def branchTy := o ⇒ₜ o ⇒ₜ iTy ⇒ₜ o ⇒ₜ o
def signature := inputTy ⇒ₜ branchTy ⇒ₜ o ⇒ₜ kTy ⇒ₜ iTy ⇒ₜ o ⇒ₜ o

variable {Γ : A → Ty} {c : T A}

theorem typedQ : Typed Γ Q p3 := .lam (.lam (.lam (.var _)))

theorem typedQCall (u : Typed Γ x inputTy) (v : Typed Γ c o) : Typed Γ (q x c) o :=
  .app (.app (.app (.app (.app u (.lam (.lam (.lam (.lam (.var _)))))) typedQ) v) v) v

theorem typedSCall (u : Typed Γ x inputTy) (v : Typed Γ c o) : Typed Γ (s x c) o :=
  .app (.app (.app (.app (.app u (.lam (.lam (.lam (.lam (.var _))))))
    (.app (.app u (.lam (.lam (.lam (.lam (.var _)))))) typedQ)) v) v) v

theorem typedAp (u : Typed Γ x inputTy) (v : Typed Γ c o)
    {l r : T A} (a : Typed Γ l o) (b : Typed Γ r o) : Typed Γ (ap x c l r) o :=
  .app (.app (.app (.app (.app u (.lam (.lam (.lam (.lam (.var _)))))) typedQ) a) v) b

theorem typedZ (u : Typed Γ x inputTy) (v : Typed Γ c o) : Typed Γ (z x c) o :=
  let w := typedQCall u v
  .app (.app (.app (.app (.app u (.lam (.lam (.lam (.lam (.var _)))))) typedQ) w) w) w

theorem typedCode (u : Typed Γ x inputTy) (v : Typed Γ c o) (e : Program) :
    Typed Γ (code x c e) o := by
  have hk : Typed Γ (k x c) o := typedAp u v (typedQCall u v) (typedQCall u v)
  induction e with
  | leaf t => nomatch t
  | s => exact typedSCall u v
  | k => exact hk
  | i => exact typedAp u v (typedAp u v (typedSCall u v) hk) hk
  | node _ _ l r => exact typedAp u v l r

theorem typedMachine (e : Program) : Typed Empty.elim (machine e) signature := by
  refine .lam (.lam (.lam (.lam (.lam (.lam ?_)))))
  let ctx := extend (extend (extend (extend (extend (extend Empty.elim inputTy) branchTy) o) kTy) iTy) o
  have hx : Typed ctx (lift (var none)) inputTy := .var _
  have hc : Typed ctx (var none) o := .var _
  exact .app (.app (.app (.app (.var _) (.var _))
    (.app (.app (.var _) hc) (.app (.var _) hc))) (.app (.var _) hc))
    (typedAp hx hc (typedCode hx hc e) (typedZ hx hc))

theorem representation (F : Closed) :
    order signature = 3 ∧ ∃ e : Program, normal (machine e) = true ∧
      Typed Empty.elim (machine e) signature ∧ Nonempty (Iso (Classes F) (Classes (machine e))) :=
  ⟨rfl,compile F,normalMachine _,typedMachine _,⟨fixedIso F⟩⟩

theorem uniqueBack (h : Unique (machine (compile F))) : Unique F := by
  obtain ⟨x,u,v⟩ := h
  exact ⟨_,readFixed u,fun y hy => (decBox _).symm.trans (decCongr (v _ (boxFixed hy)))⟩

theorem infiniteBack (h : Infinite (machine (compile F))) : Infinite F := by
  obtain ⟨u,v,w⟩ := h
  exact ⟨fun i => decodeAt (u i),fun i => readFixed (v i),fun i j eq =>
    w i j ((recover (v i)).symm.trans ((boxCongr eq).trans (recover (v j))))⟩

theorem dichotomyIff : Dichotomy ↔ ∀ e : Program, Unique (machine e) ∨ Infinite (machine e) := by
  constructor
  · exact fun h e => h (machine e)
  · exact fun h F => (h (compile F)).imp uniqueBack infiniteBack

theorem identityCase : Infinite (machine (compile ident)) :=
  ⟨fun i => box (witness i),fun _ => boxFixed (identFixed _),fun i j eq =>
    witnessDistinct i j ((decBox _).symm.trans ((decCongr eq).trans (decBox _)))⟩

theorem constantCase (M : Closed) : Unique (machine (compile (const M))) := by
  refine ⟨box M,boxFixed (constApply M M),fun y h => ?_⟩
  exact (recover h).symm.trans (boxCongr ((readFixed h).symm.trans (constApply M _)))

/-- The first selector need not work on arbitrary terms. -/
theorem outside :
    ¬ Framed (const (const (const (const (const ident))))) := by
  intro h
  have d := h.data (K : Closed) ident ident ident
  have e : Beta (const (const (const (const (const ident)))) ·ₗ first ·ₗ K ·ₗ ident ·ₗ ident ·ₗ ident)
      ident := by
    apply Beta.trans (.app (.app (.app (.app (constApply _ _) .refl) .refl) .refl) .refl)
    apply Beta.trans (.app (.app (.app (constApply _ _) .refl) .refl) .refl)
    apply Beta.trans (.app (.app (constApply _ _) .refl) .refl)
    exact (Beta.app (constApply _ _) .refl).trans (constApply _ _)
  have k := rigidBeta (normalRigid (m := ident) rfl) (normalRigid (m := (K : Closed)) rfl)
    (e.symm.trans d)
  cases k

end FrontierResearch.Dispatch
