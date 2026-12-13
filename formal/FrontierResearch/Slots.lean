import FrontierResearch.Probes
import FrontierResearch.Generator

/-! Two passive arguments hidden under a stream of binders.
    Carry the *current* arguments as indices, even in an open body.
    This separates literal recovery from confluence. -/
namespace FrontierResearch.Slots
open T Factor BohmSeed Bohm Recurrence Generator Probes
local infixl:70 " ·ₗ " => T.app
variable {A B D E : Type} {a b c d m t : T A}

def wrap (u : T A) : T A := lam (var none ·ₗ ren some u)
def L : T A := lam (wrap (var none))
def w : T A := lam (lam (lam (wrap
  (var (some (some none)) ·ₗ var (some (some none)) ·ₗ var none ·ₗ var (some none)))))
def enc (a b : T A) : T A := w ·ₗ w ·ₗ a ·ₗ b

theorem wrapSub (s : A → T B) (m : T A) :
    sub s (wrap m) = wrap (sub s m) := by
  rw [wrap,sub,sub,shift]; rfl

theorem encSub (s : A → T B) (a b : T A) :
    sub s (enc a b) = enc (sub s a) (sub s b) := rfl

theorem encCongr (p : Beta a c) (q : Beta b d) :
    Beta (enc a b) (enc c d) := .app (.app .refl p) q

theorem wrapStep (p : Par (wrap m) t) : ∃ n, Par m n ∧ t = wrap n := by
  cases p with
  | lam p =>
    cases p with
    | app l r =>
      cases l
      obtain ⟨n,h,rfl⟩ := unrenameStep m r
      exact ⟨n,h,rfl⟩

theorem wrapRed (p : Red m t) : Red (wrap m) (wrap t) :=
  (Red.app .refl (renameRed p some)).lam

theorem unroll (a b : T A) : Red (enc a b) (wrap (enc b a)) := by
  apply Red.trans (Red.app (Red.app fire .refl) .refl)
  apply Red.trans (Red.app fire .refl)
  apply Red.trans fire
  change Red (sub (plug b) (sub (up (plug a))
    (wrap (enc (var none) (var (some none)))))) _
  rw [wrapSub,encSub,wrapSub,encSub]
  change Red (wrap (enc b (sub (plug b) (ren some a)))) _
  rw [cancel]
  exact .refl

theorem swap (a b : T A) : Beta (L ·ₗ enc a b) (enc b a) := by
  apply Beta.trans Beta.root
  rw [wrapSub]
  exact (unroll b a).sound.symm

inductive Shape : {A : Type} → T A → T A → T A → Prop where
  | raw {A : Type} (a b : T A) : Shape a b (enc a b)
  | both {A : Type} (a b : T A) {u : T (Option (Option A))} :
      Shape (var none) (var (some none)) u → Shape a b (lam (lam (wrap u)) ·ₗ a ·ₗ b)
  | one {A : Type} {a : T A} (b : T A) {u : T (Option A)} :
      Shape (var none) (ren some a) u → Shape a b (lam (wrap u) ·ₗ b)
  | layer {A : Type} {a b u : T A} : Shape b a u → Shape a b (wrap u)

theorem Shape.subst (h : Shape a b m) (s : A → T B) :
    Shape (sub s a) (sub s b) (sub s m) := by
  induction h generalizing B with
  | raw => exact .raw _ _
  | both _ _ _ ih =>
    rw [sub,sub,sub,sub,wrapSub]
    exact .both _ _ (ih (up (up s)))
  | one _ _ ih =>
    rw [sub,sub,wrapSub]
    have d := ih (up s)
    rw [shift] at d
    exact .one _ d
  | layer _ ih =>
    rw [wrapSub]
    exact .layer (ih s)

theorem Shape.move (h : Shape a b m) (p : Par m t) :
    ∃ c d, Par a c ∧ Par b d ∧ Shape c d t := by
  induction h with
  | @raw A a b =>
    cases p with
    | app f y =>
      cases f with
      | app g x =>
        refine ⟨_,_,x,y,?_⟩
        cases g with
        | app j k =>
          have e : Rigid (w : T A) := normalRigid (by rfl)
          rw [e j,e k]
          exact .raw _ _
        | root j k =>
          rw [normalRigid (m := (w : T A)) (by rfl) k]
          have u := T.lam.inj (normalRigid (m := (w : T A)) (by rfl) (.lam j))
          rw [u]
          exact .both _ _ (.raw _ _)
  | both a b _ ih =>
    cases p with
    | app f y =>
      cases f with
      | app g x =>
        cases g with
        | lam e =>
          cases e with
          | lam j =>
            obtain ⟨_,k,rfl⟩ := wrapStep j
            obtain ⟨_,_,l,r,h⟩ := ih k
            cases l; cases r
            exact ⟨_,_,x,y,.both _ _ h⟩
      | root g x =>
        cases g with
        | lam j =>
          obtain ⟨_,k,rfl⟩ := wrapStep j
          obtain ⟨_,_,l,r,h⟩ := ih k
          cases l; cases r
          rw [sub,wrapSub]
          exact ⟨_,_,x,y,.one _ (h.subst (up (plug _)))⟩
  | @one A a b _ _ ih =>
    cases p with
    | app g y =>
      cases g with
      | lam j =>
        obtain ⟨_,k,rfl⟩ := wrapStep j
        obtain ⟨_,_,l,r,h⟩ := ih k
        cases l
        obtain ⟨_,x,rfl⟩ := unrenameStep a r
        exact ⟨_,_,x,y,.one _ h⟩
    | @root _ _ _ _ b' j y =>
      obtain ⟨_,k,rfl⟩ := wrapStep j
      obtain ⟨_,_,l,r,h⟩ := ih k
      cases l
      obtain ⟨_,x,rfl⟩ := unrenameStep a r
      rw [wrapSub]
      refine ⟨_,_,x,y,.layer ?_⟩
      have k' := h.subst (plug b')
      rw [cancel] at k'
      exact k'
  | layer _ ih =>
    obtain ⟨_,k,rfl⟩ := wrapStep p
    obtain ⟨_,_,l,r,h⟩ := ih k
    exact ⟨_,_,r,l,.layer h⟩

theorem Shape.follow (h : Shape a b m) (p : Red m t) :
    ∃ c d, Red a c ∧ Red b d ∧ Shape c d t := by
  induction p generalizing a b with
  | refl => exact ⟨_,_,.refl,.refl,h⟩
  | step p _ ih =>
    obtain ⟨_,_,l,r,h'⟩ := h.move p
    obtain ⟨_,_,s,u,k⟩ := ih h'
    exact ⟨_,_,.step l s,.step r u,k⟩

theorem wrapInj (e : wrap m = wrap t) : m = t :=
  renInj some (fun _ _ h => Option.some.inj h) (T.app.inj (T.lam.inj e)).2

theorem Shape.det (h : Shape a b m) (k : Shape c d t) (eq : m = t) :
    a = c ∧ b = d := by
  induction h with
  | raw =>
    cases k <;> cases eq
    exact ⟨rfl,rfl⟩
  | both =>
    cases k with
    | both =>
      obtain ⟨e,r⟩ := T.app.inj eq
      exact ⟨(T.app.inj e).2,r⟩
    | _ => cases eq
  | one _ _ ih =>
    cases k with
    | one _ g =>
      obtain ⟨e,rfl⟩ := T.app.inj eq
      have j := ih g (wrapInj (T.lam.inj e))
      exact ⟨renInj some (fun _ _ h => Option.some.inj h) j.2,rfl⟩
    | _ => cases eq
  | layer _ ih =>
    cases k with
    | layer g => exact (ih g (wrapInj eq)).symm
    | _ => cases eq

theorem recover (h : Beta (enc a b) (enc c d)) : Beta a c ∧ Beta b d := by
  obtain ⟨_,p,q⟩ := churchRosser.mp h
  obtain ⟨_,_,i,j,l⟩ := (Shape.raw a b).follow p
  obtain ⟨_,_,s,u,r⟩ := (Shape.raw c d).follow q
  obtain ⟨rfl,rfl⟩ := l.det r rfl
  exact ⟨i.sound.trans s.sound.symm,j.sound.trans u.sound.symm⟩

/-- Finishing pending applications produces a finite prefix around a raw pair. -/
inductive Ready : {A : Type} → T A → Prop where
  | raw {A : Type} (a b : T A) : Ready (enc a b)
  | layer {A : Type} {u : T A} : Ready u → Ready (wrap u)

theorem Ready.subst (h : Ready m) (s : A → T B) : Ready (sub s m) := by
  induction h generalizing B with
  | raw => exact .raw _ _
  | layer _ ih => rw [wrapSub]; exact .layer (ih _)

theorem Shape.finish (h : Shape a b m) : ∃ t, Red m t ∧ Ready t := by
  induction h with
  | raw => exact ⟨_,.refl,.raw _ _⟩
  | both a b _ ih =>
    obtain ⟨_,p,g⟩ := ih
    refine ⟨_,.trans (.app fire .refl) ?_,.layer ((g.subst (up (plug a))).subst (plug b))⟩
    rw [sub,wrapSub]
    apply Red.trans fire
    rw [wrapSub]
    exact wrapRed (subRed _ (subRed _ p))
  | one b _ ih =>
    obtain ⟨_,p,g⟩ := ih
    refine ⟨_,.trans fire ?_,.layer (g.subst (plug b))⟩
    rw [wrapSub]
    exact wrapRed (subRed _ p)
  | layer _ ih =>
    obtain ⟨_,p,g⟩ := ih
    exact ⟨_,wrapRed p,.layer g⟩

theorem Ready.convert (h : Ready m) : ∃ a b, Beta m (enc a b) := by
  induction h with
  | raw => exact ⟨_,_,.refl⟩
  | layer _ ih =>
    obtain ⟨a,b,p⟩ := ih
    exact ⟨b,a,(Beta.lam (.app .refl (weaken p some))).trans (unroll b a).sound.symm⟩

/-- Substitution cannot hide a free variable if this holds on each image.
    Under a binder, plug I to remove the newest variable on both sides. -/
theorem reflectRen {s : A → T B} {f : D → A} {g : E → B} {u : T E}
    (ok : ∀ x v, s x = ren g v → ∃ y, x = f y)
    (eq : sub s m = ren g u) : ∃ t, m = ren f t := by
  induction m generalizing B D E with
  | var x =>
    obtain ⟨y,rfl⟩ := ok x u eq
    exact ⟨var y,rfl⟩
  | app _ _ ih jh =>
    cases u with
    | app l r =>
      obtain ⟨x,y⟩ := T.app.inj eq
      obtain ⟨a,rfl⟩ := ih ok x
      obtain ⟨b,rfl⟩ := jh ok y
      exact ⟨a ·ₗ b,rfl⟩
    | _ => cases eq
  | lam l ih =>
    cases u with
    | lam r =>
      suffices h : ∀ x v, up s x = ren (Option.map g) v → ∃ y, x = Option.map f y by
        obtain ⟨a,rfl⟩ := ih h (T.lam.inj eq)
        exact ⟨lam a,rfl⟩
      intro x v e
      cases x with
      | none => exact ⟨none,rfl⟩
      | some x =>
        have d : s x = ren g (sub (plug I) v) := by
          rw [contractRen,← e,up,cancel]
        obtain ⟨y,rfl⟩ := ok x _ d
        exact ⟨some y,rfl⟩
    | _ => cases eq

def test (_ : A) : T A := loopZero

theorem liftWrap (e : sub test m = wrap t) : ∃ u, m = wrap u ∧ sub test u = t := by
  obtain ⟨l,rfl⟩ := inertOp (s := test) (fun _ => .inr rfl) e
  cases l with
  | var x => cases x <;> cases e
  | lam => cases e
  | app x y =>
    obtain ⟨h,k⟩ := T.app.inj (T.lam.inj e)
    have p : x = var none := by
      cases x with
      | var a => cases a <;> first | rfl | cases h
      | _ => cases h
    have d : ∀ a v, up (@test A) a = ren some v → ∃ b, a = some b := by
      intro a v f
      cases a with
      | some => exact ⟨_,rfl⟩
      | none => cases v <;> cases f
    obtain ⟨u,rfl⟩ := reflectRen d k
    rw [shift] at k
    exact ⟨u,by rw [p]; rfl,renInj some (fun _ _ q => Option.some.inj q) k⟩

theorem liftW (e : sub test m = w) : m = w := by
  have p := normalUnchanged (m := m) (s := test) (t := var)
    (by rw [e]; rfl) (by intro a h; cases h)
  rwa [subId,e] at p

theorem liftEnc (e : sub test m = enc a b) : ∃ u v, m = enc u v := by
  cases m with
  | app l v =>
    have p := (T.app.inj e).1
    cases l with
    | app l u =>
      have q := (T.app.inj p).1
      cases l with
      | app x y =>
        obtain ⟨h,k⟩ := T.app.inj q
        exact ⟨u,v,by rw [liftW h,liftW k]; rfl⟩
      | _ => cases q
    | _ => cases p
  | _ => cases e

theorem Ready.lift (h : Ready t) (eq : sub test m = t) : Ready m := by
  induction h generalizing m with
  | raw =>
    obtain ⟨u,v,rfl⟩ := liftEnc eq
    exact .raw u v
  | layer _ ih =>
    obtain ⟨u,rfl,k⟩ := liftWrap eq
    exact .layer (ih k)

/-- It suffices to know just the value at Ω. The conclusion is an open
    equation, with no restriction on later substitutions for the variable. -/
theorem openSlots (m : T A) (h : Beta (sub test m) (enc a b)) :
    ∃ u v, Beta m (enc u v) := by
  obtain ⟨_,p,q⟩ := churchRosser.mp h
  obtain ⟨_,_,_,_,g⟩ := (Shape.raw a b).follow q
  obtain ⟨_,r,k⟩ := g.finish
  obtain ⟨_,d,e⟩ := pullRed (s := test) (fun _ => .inr rfl) (p.trans r)
  obtain ⟨u,v,f⟩ := (k.lift e).convert
  exact ⟨u,v,d.sound.trans f⟩

theorem instantiate (h : Beta m t) (s : A → T B) : Beta (sub s m) (sub s t) := by
  obtain ⟨_,p,q⟩ := churchRosser.mp h
  exact (subRed s p).sound.trans (subRed s q).sound.symm

theorem uniform {R a b : Closed} (h : Beta (R ·ₗ omegaTerm) (enc a b)) :
    ∃ U V : Closed, ∀ X : Closed, Beta (R ·ₗ X) (enc (U ·ₗ X) (V ·ₗ X)) := by
  have h' := weaken h some
  have p : sub test (ren some R ·ₗ var none) = ren some (R ·ₗ omegaTerm) := by
    rw [sub,subRen,ren,renAsSub some R]
    have e : (fun x : Empty => test (some x)) = (fun x : Empty => var (some x)) :=
      by funext x; cases x
    rw [e]; rfl
  rw [← p] at h'
  obtain ⟨u,v,g⟩ := openSlots _ (a := ren some a) (b := ren some b) h'
  refine ⟨lam u,lam v,fun X => ?_⟩
  have j := instantiate g (plug X)
  rw [sub,cancel,encSub] at j
  exact j.trans (encCongr Beta.root.symm Beta.root.symm)

theorem properControl : ¬ Fixed L (enc omegaTerm ident) := by
  intro h
  exact omegaNotI (recover (h.symm.trans (swap _ _))).1

theorem fixedControl (a : Closed) : Fixed L (enc a a) := swap a a

end FrontierResearch.Slots
