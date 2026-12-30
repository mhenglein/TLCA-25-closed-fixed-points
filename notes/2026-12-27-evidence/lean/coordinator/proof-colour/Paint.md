# Paint.lean

Historical Lean input for coordinator/proof-colour. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Recurrence

/- S26-2040/C0. Ordinary untyped lambda terms and beta under binders.
   Test whether an extra unused argument per selected application
   can be hidden in the middle of a beta reduction. No eta rule. -/
namespace CallColour
open FrontierResearch FrontierResearch.T
set_option autoImplicit false
variable {A B C : Type} {n i j : Nat}

def tag (n : Nat) : T A := lam (spine none n)
theorem renSp (f : A → B) (x : A) (n : Nat) :
    ren f (spine x n) = spine (f x) n := by
  induction n <;> simp_all [spine,ren]
theorem renTag (f : A → B) (n : Nat) : ren f (tag n) = tag n := by
  simp [tag,ren,renSp]
theorem subSp {f : A → T B} {x : A} {y : B} (h : f x = var y) (n : Nat) :
    sub f (spine x n) = spine y n := by
  induction n <;> simp_all [spine,sub]
theorem subTag (f : A → T B) (n : Nat) : sub f (tag n) = tag n := by
  unfold tag
  rw [sub]
  exact congrArg lam (subSp (f:=up f) (y:=none) rfl _)

def wrap (x : T (Option A)) : T A := lam (ren some (lam x))
def call (n : Nat) (x y : T A) : T A := app (app x (tag n)) y
theorem wrapRen (x : T (Option A)) (f : A → B) :
    ren f (wrap x) = wrap (ren (Option.map f) x) := by
  unfold wrap
  rw [ren,renRen]
  change lam (ren (fun z => some (f z)) (lam x)) = _
  rw [← renRen]
  rfl
theorem wrapSub (x : T (Option A)) (f : A → T B) :
    sub f (wrap x) = wrap (sub (up f) x) := by
  unfold wrap
  rw [sub,subRen]
  change lam (sub (fun z => ren some (f z)) (lam x)) = _
  rw [← renSub]
  rfl

-- Colours on calls and lambdas, never on variables.
inductive Paint : Type → Type 1 where
  | var {V : Type} : V → Paint V
  | app {V : Type} : Bool → Paint V → Paint V → Paint V
  | lam {V : Type} : Bool → Paint (Option V) → Paint V

def shift {A B : Type} (r : A → B) : Paint A → Paint B
  | .var x => .var (r x)
  | .app k u v => .app k (shift r u) (shift r v)
  | .lam k b => .lam k (shift (Option.map r) b)
def upP (e : A → Paint B) : Option A → Paint (Option B)
  | none => .var none
  | some x => shift some (e x)
def substP {A B : Type} (e : A → Paint B) : Paint A → Paint B
  | .var x => e x
  | .app k u v => .app k (substP e u) (substP e v)
  | .lam k b => .lam k (substP (upP e) b)
def fill (y : Paint A) : Option A → Paint A
  | none => y
  | some x => .var x

def put {A : Type} (n : Nat) : Paint A → T A
  | .var x => var x
  | .app k u v => if k then call n (put n u) (put n v) else app (put n u) (put n v)
  | .lam k u => if k then wrap (put n u) else lam (put n u)
theorem putShift (n : Nat) (m : Paint A) (f : A → B) :
    put n (shift f m) = ren f (put n m) := by
  induction m generalizing B with
  | var => rfl
  | app k _ _ ih jh => cases k <;> simp [shift,put,call,ren,renTag,ih,jh]
  | lam k _ ih => cases k <;> simp [shift,put,ren,wrapRen,ih]
theorem putSub (n : Nat) (m : Paint A) (e : A → Paint B) :
    put n (substP e m) = sub (fun x => put n (e x)) (put n m) := by
  induction m generalizing B with
  | var => rfl
  | app k _ _ ih jh => cases k <;> simp [substP,put,call,sub,subTag,ih,jh]
  | lam k _ ih =>
    have u : (fun x => put n (upP e x)) = up (fun x => put n (e x)) := by
      funext y
      cases y with
      | none => rfl
      | some x => exact putShift n (e x) some
    cases k <;> simp [substP,put,sub,wrapSub,ih,u]

-- Allowed paths consume matching colours. Endpoint syntax and
-- colours agree. No constraint is imposed outside these two paths.
inductive Walk : {V : Type} → Paint V → Paint V → Prop where
  | same {V} (x : Paint V) : Walk x x
  | trans {V} {x y z : Paint V} : Walk x y → Walk y z → Walk x z
  | app {V} {x y f g : Paint V} (k : Bool) : Walk f g → Walk x y →
      Walk (.app k f x) (.app k g y)
  | abs {V} {x y : Paint (Option V)} (k : Bool) : Walk x y →
      Walk (.lam k x) (.lam k y)
  | fire {V} (k : Bool) (x : Paint (Option V)) (y : Paint V) :
      Walk (.app k (.lam k x) y) (substP (fill y) x)

theorem one {m n : T A} (h : Par m n) : Red m n := .step h .refl
theorem wrapped (t : T (Option A)) (x : T A) (n : Nat) :
    Red (call n (wrap t) x) (sub (plug x) t) := by
  have q : Red (app (wrap t) (tag n)) (lam t) := by
    have q : Red (app (wrap t) (tag n)) (sub (plug (tag n)) (ren some (lam t))) :=
      one (.root (.refl _) (.refl _))
    rwa [cancel] at q
  exact (q.app .refl).trans (one (.root (.refl _) (.refl _)))

theorem simulate (n : Nat) {x y : Paint A} (h : Walk x y) :
    Red (put n x) (put n y) := by
  induction h with
  | same => exact .refl
  | trans _ _ ih jh => exact ih.trans jh
  | app k _ _ ih jh =>
    cases k
    · exact ih.app jh
    · exact (ih.app .refl).app jh
  | abs k _ ih =>
    cases k
    · exact ih.lam
    · exact (ih.lam.map (fun p => p.rename some)).lam
  | fire k x y =>
    have hf : (fun z => put n (fill y z)) = plug (put n y) := by
      funext z; cases z <;> rfl
    rw [putSub,hf]
    cases k
    · exact one (.root (.refl _) (.refl _))
    · exact wrapped _ _ _

def tint {A : Type} (k : Bool) : T A → Paint A
  | var x => .var x
  | app x y => .app k (tint k x) (tint k y)
  | lam t => .lam k (tint k t)
theorem untinted (x : T A) (n : Nat) : put n (tint false x) = x := by
  induction x <;> simp_all [tint,put]
theorem fixed {x y : Paint Empty} {F : Closed}
    (l : Walk x y) (r : Walk (.app false (tint false F) x) y) (n : Nat) :
    Fixed F (put n x) := by
  have q := simulate n r
  change Red (app (put n (tint false F)) (put n x)) _ at q
  rw [untinted] at q
  exact churchRosser.mpr ⟨_,q,simulate n l⟩

-- Image modulo the single half-used dummy argument. This is used
-- only in the uniform colour calculation.
inductive Mirror (k : Nat) : {V : Type} → T V → T V → Prop where
  | var {V} (x : V) : Mirror k (.var x) (.var x)
  | abs {V} {s t : T (Option V)} : Mirror k s t → Mirror k (.lam s) (wrap t)
  | app {V} {s t x y : T V} : Mirror k s t → Mirror k x y →
      Mirror k (.app s x) (call k t y)
  | pause {V} {s t : T (Option V)} {x y : T V} : Mirror k s t → Mirror k x y →
      Mirror k (.app (.lam s) x) (.app (.lam t) y)

variable {m p q x y : T A}
def enc (i : Nat) (m : T A) := put i (tint true m)
theorem coded (m : T A) (i : Nat) : Mirror i m (enc i m) := by
  induction m with
  | var => exact .var _
  | app _ _ ih jh => exact .app ih jh
  | lam _ ih => exact .abs ih

theorem callRen (i : Nat) (r : A → B) (x y : T A) :
    ren r (call i x y) = call i (ren r x) (ren r y) := by
  simp only [call,ren,renTag]
theorem callSub (i : Nat) (r : A → T B) (x y : T A) :
    sub r (call i x y) = call i (sub r x) (sub r y) := by
  simp only [call,sub,subTag]

theorem Mirror.shift (e : Mirror i m x) (r : A → B) : Mirror i (ren r m) (ren r x) := by
  induction e generalizing B with
  | var => exact .var _
  | abs _ ih =>
    rw [ren,wrapRen]; exact .abs (ih _)
  | app _ _ ih jh =>
    rw [ren,callRen]; exact .app (ih _) (jh _)
  | pause _ _ ih jh => exact .pause (ih _) (jh _)
theorem mirrorUp {r s : A → T B} (e : ∀ a, Mirror i (r a) (s a)) (x : Option A) :
    Mirror i (up r x) (up s x) := by
  cases x with
  | none => exact .var _
  | some a => exact (e a).shift some
theorem Mirror.inst (p : Mirror i m x) {r s : A → T B} (e : ∀ a, Mirror i (r a) (s a)) :
    Mirror i (sub r m) (sub s x) := by
  induction p generalizing B with
  | var => exact e _
  | abs _ ih =>
    rw [sub,wrapSub]; exact .abs (ih (mirrorUp e))
  | app _ _ ih jh =>
    rw [sub,callSub]; exact .app (ih e) (jh e)
  | pause _ _ ih jh => exact .pause (ih (mirrorUp e)) (jh e)
theorem plugM (e : Mirror i x y) (a : Option A) : Mirror i (plug x a) (plug y a) := by
  cases a with
  | none => exact e
  | some => exact .var _

theorem readWrap {s : T (Option A)} (h : Par (wrap s) y) :
    ∃ t, Par s t ∧ y = wrap t := by
  cases h with
  | lam a =>
    obtain ⟨_,u,rfl⟩ := Recurrence.unrenameStep (lam s) a
    cases u with
    | lam v => exact ⟨_,v,rfl⟩

theorem readCall {i : Nat} {s y : T A} (h : Par (app s (tag i)) y) :
    (∃ t, Par s t ∧ y = app t (tag i)) ∨
    (∃ b c : T (Option A), s = lam b ∧ Par b c ∧ y = sub (plug (tag i)) c) := by
  cases h with
  | app h g =>
    have q := (rigidLam (rigidSpine none i)) g
    exact .inl ⟨_,h,by rw [q]; rfl⟩
  | root h g =>
    have q := (rigidLam (rigidSpine none i)) g
    exact .inr ⟨_,_,rfl,h,by rw [q]; rfl⟩

theorem bodyM {b c : T (Option A)} (e : Mirror i (lam b) (wrap c)) : Mirror i b c := by
  generalize he : wrap c = y at e
  cases e with
  | @abs _ _ t e =>
    unfold wrap at he
    have q := congrArg (sub (plug (tag 0))) (T.lam.inj he)
    rw [cancel,cancel] at q
    rw [T.lam.inj q]
    exact e

theorem Mirror.back (e : Mirror i m x) (h : Par x y) :
    ∃ n, Par m n ∧ Mirror i n y := by
  induction e with
  | var => cases h; exact ⟨_,.var _,.var _⟩
  | abs _ ih =>
    obtain ⟨_,p,rfl⟩ := readWrap h
    obtain ⟨_,q,e⟩ := ih p
    exact ⟨_,.lam q,.abs e⟩
  | pause _ _ ih jh =>
    cases h with
    | app a b =>
      cases a with
      | lam u =>
        obtain ⟨_,l,f⟩ := ih u
        obtain ⟨_,r,g⟩ := jh b
        exact ⟨_,.app (.lam l) r,.pause f g⟩
    | root a b =>
      obtain ⟨_,l,f⟩ := ih a
      obtain ⟨_,r,g⟩ := jh b
      exact ⟨_,.root l r,f.inst (plugM g)⟩
  | @app V s t u v a _ ih jh =>
    cases h with
    | app h b =>
      obtain ⟨_,r,g⟩ := jh b
      rcases readCall h with ⟨_,p,rfl⟩ | ⟨b,c,hz,pc,rfl⟩
      · obtain ⟨_,l,f⟩ := ih p
        exact ⟨_,.app l r,.app f g⟩
      · subst t
        cases a with
        | @abs _ l k a =>
          obtain ⟨m,hm,rfl⟩ := Recurrence.unrenameStep (lam k) pc
          rw [cancel]
          have z := ih (Par.lam pc)
          cases hm with
          | lam hu =>
            obtain ⟨_,hh,q⟩ := z
            cases hh with
            | lam h₁ =>
              exact ⟨_,.app (.lam h₁) r,.pause (bodyM q) g⟩

theorem Mirror.pull (e : Mirror i m x) (h : Red x y) :
    ∃ n, Red m n ∧ Mirror i n y := by
  induction h generalizing m with
  | refl => exact ⟨_,.refl,e⟩
  | step a _ ih =>
    obtain ⟨_,p,q⟩ := e.back a
    obtain ⟨_,h,g⟩ := ih q
    exact ⟨_,.step p h,g⟩

inductive Thin : {V : Type} → T V → Prop where
  | var {V} (x : V) : Thin (.var x)
  | abs {V} {m : T (Option V)} : Thin m → Thin (.lam m)
  | act {V} {m : T (Option V)} {n : T V} : Thin m → Thin n → Thin (.app (.lam m) n)

theorem callM {f t : T A} (h : Mirror j p (call i f t)) :
    i=j ∧ ∃ a b, p = app a b ∧ Mirror j a f ∧ Mirror j b t := by
  generalize he : call i f t = z at h
  cases h with
  | app e g =>
    simp only [call,tag,T.app.injEq,T.lam.injEq] at he
    obtain ⟨⟨rfl,hs⟩,rfl⟩ := he
    exact ⟨spineInj _ _ _ hs,_,_,rfl,e,g⟩
  | _ => cases he

theorem same (e : Mirror i m x) (g : Mirror j p x) :
    m = p ∧ (i ≠ j → Thin m) := by
  induction e with
  | var =>
    cases g
    exact ⟨rfl,fun _ => .var _⟩
  | abs _ ih =>
    generalize he : wrap _ = z at g
    cases g with
    | abs q =>
      have ee := congrArg (sub (plug (tag 0))) (T.lam.inj he)
      rw [cancel,cancel] at ee
      cases T.lam.inj ee
      obtain ⟨a,b⟩ := ih q
      exact ⟨congrArg lam a,fun ne => .abs (b ne)⟩
    | _ => cases he
  | app _ _ ih jh =>
    obtain ⟨rfl,_,_,rfl,q,r⟩ := callM g
    exact ⟨congr (congrArg app (ih q).1) (jh r).1,fun ne => False.elim (ne rfl)⟩
  | pause _ _ ih jh =>
    cases g with
    | pause a b =>
      obtain ⟨e,f⟩ := ih a
      obtain ⟨q,r⟩ := jh b
      exact ⟨congr (congrArg app (congrArg lam e)) q,fun ne => .act (f ne) (r ne)⟩

inductive Projection : {V : Type} → T V → Prop where
  | var {V} (x : V) : Projection (.var x)
  | lam {V} {m : T (Option V)} : Projection m → Projection (.lam m)

theorem Projection.shift (p : Projection m) (r : A → B) : Projection (ren r m) := by
  induction p generalizing B with
  | var => exact .var _
  | lam _ ih => exact .lam (ih _)
theorem Projection.subst (p : Projection m) (r : A → T B) (h : ∀ a, Projection (r a)) :
    Projection (sub r m) := by
  induction p generalizing B with
  | var => exact h _
  | lam _ ih =>
    refine .lam (ih (up r) ?_)
    intro z
    cases z with
    | none => exact .var _
    | some a => exact (h a).shift some

theorem Thin.normalize (e : Thin m) : ∃ q, Red m q ∧ Projection q := by
  induction e with
  | var => exact ⟨_,.refl,.var _⟩
  | abs _ ih =>
    obtain ⟨_,h,k⟩ := ih
    exact ⟨_,h.lam,.lam k⟩
  | act _ _ ih jh =>
    obtain ⟨_,h,k⟩ := ih
    obtain ⟨b,u,v⟩ := jh
    refine ⟨_,(h.lam.app u).trans (one (.root (.refl _) (.refl _))), k.subst (plug b) ?_⟩
    intro z
    cases z with
    | none => exact v
    | some => exact .var _

theorem decode (h : Beta (enc i m) (enc j p)) :
    Beta m p ∧ (i ≠ j → ∃ q, Red m q ∧ Red p q ∧ Projection q) := by
  obtain ⟨_,b,c⟩ := churchRosser.mp h
  obtain ⟨_,r,e⟩ := (coded m i).pull b
  obtain ⟨_,s,g⟩ := (coded p j).pull c
  obtain ⟨rfl,u⟩ := same e g
  refine ⟨churchRosser.mpr ⟨_,r,s⟩,fun h => ?_⟩
  obtain ⟨_,v,w⟩ := (u h).normalize
  exact ⟨_,r.trans v,s.trans v,w⟩

theorem encShift (i : Nat) (m : T A) (f : A → B) :
    enc i (ren f m) = ren f (enc i m) := by
  induction m generalizing B with
  | var => rfl
  | app a b ih jh =>
    change call i (enc i (ren f a)) (enc i (ren f b)) = ren f (call i (enc i a) (enc i b))
    rw [callRen,ih,jh]
  | lam a ih =>
    change wrap (enc i (ren _ a)) = ren f (wrap (enc i a))
    rw [wrapRen,ih]
theorem encSub (i : Nat) (m : T A) (e : A → T B) :
    enc i (sub e m) = sub (fun x => enc i (e x)) (enc i m) := by
  induction m generalizing B with
  | var => rfl
  | app a b ih jh =>
    change call i (enc i (sub e a)) (enc i (sub e b)) =
      sub (fun x => enc i (e x)) (call i (enc i a) (enc i b))
    rw [callSub,ih,jh]
  | lam a ih =>
    change wrap (enc i (sub (up e) a)) = sub (fun x => enc i (e x)) (wrap (enc i a))
    have h : (fun x => enc i (up e x)) = up (fun x => enc i (e x)) := by
      funext y
      cases y with
      | none => rfl
      | some x => exact encShift i (e x) some
    rw [wrapSub,ih,h]

theorem forward (i : Nat) (h : Par m x) : Red (enc i m) (enc i x) := by
  induction h with
  | var => exact .refl
  | app _ _ ih jh => exact (ih.app .refl).app jh
  | lam _ ih => exact (ih.lam.map (fun p => p.rename some)).lam
  | @root V a b u v _ _ ih jh =>
    have h : (fun z => enc i (plug v z)) = plug (enc i v) := by
      funext z; cases z <;> rfl
    rw [encSub,h]
    exact (((ih.lam.map (fun p => p.rename some)).lam.app .refl).app jh).trans
      (wrapped _ _ _)

theorem respects (i : Nat) (e : Red m x) : Red (enc i m) (enc i x) := by
  induction e with
  | refl => exact .refl
  | step h _ ih => exact (forward i h).trans ih

theorem Projection.coincide (a : Projection x) (i j : Nat) : enc i x = enc j x := by
  induction a with
  | var => rfl
  | lam _ ih => exact congrArg wrap ih

theorem kernel :
    Beta (enc i m) (enc j p) ↔
    Beta m p ∧ (i=j ∨ ∃ q, Red m q ∧ Red p q ∧ Projection q) := by
  constructor
  · intro h
    obtain ⟨eq,u⟩ := decode h
    by_cases h : i=j
    · exact ⟨eq,.inl h⟩
    exact ⟨eq,.inr (u h)⟩
  · rintro ⟨eq,(rfl|⟨q,r,s,g⟩)⟩
    · obtain ⟨_,u,v⟩ := churchRosser.mp eq
      exact churchRosser.mpr ⟨_,respects _ u,respects _ v⟩
    · exact churchRosser.mpr ⟨_,respects i r,(g.coincide i j).symm ▸ respects j s⟩

theorem transfer {F X : Closed} (e : Fixed F X) (i : Nat) :
    Fixed (app (enc i F) (tag i)) (enc i X) :=
  (kernel (m:=app F X) (p:=X) (i:=i) (j:=i)).mpr ⟨e,.inl rfl⟩

#print axioms fixed
#print axioms Mirror.back
#print axioms kernel
#print axioms transfer

end CallColour

```
