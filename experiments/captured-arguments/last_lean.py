"""Can two independent changes to marked calls force a well-founded last-argument test?"""
print(r"""import FrontierResearch.OpenLabels.Fill
open FrontierResearch FrontierResearch.T FrontierResearch.BohmView
open FrontierResearch.Bohm FrontierResearch.Factor
set_option autoImplicit false
namespace Expose
variable {A B C D : Type}

def lift (p : A → Prop) : Option A → Prop
  | none => False
  | some i => p i

-- Keep beta equality after filling in every covered region.
inductive Cover : {A B : Type} → (A → Prop) → (A → T B) → T A → T B → Prop where
  | head {A B : Type} {p : A → Prop} {f : A → T B} {x : A} {m : T A} {n : T B} :
      p x → Head x m → Beta (sub f m) n → Cover p f m n
  | plain {A B : Type} {p : A → Prop} {f : A → T B} {x : A} {y : B} :
      ¬ p x → f x = var y → Cover p f (var x) (var y)
  | pair {A B : Type} {p : A → Prop} {f : A → T B} {m n : T A} {r s : T B} :
      Cover p f m r → Cover p f n s → Cover p f (app m n) (app r s)
  | abs {A B : Type} {p : A → Prop} {f : A → T B}
      {m : T (Option A)} {r : T (Option B)} :
      Cover (lift p) (up f) m r → Cover p f (lam m) (lam r)

variable {p : A → Prop} {q : C → Prop} {f : A → T B} {g : C → T D}
  {m n : T A} {a b : T B}

theorem Cover.eqn (h : Cover p f m a) : Beta (sub f m) a := by
  induction h with
  | head _ _ e => exact e
  | plain _ e => rw [sub,e]; exact .refl
  | pair _ _ l r => exact .app l r
  | abs _ i => exact .lam i

theorem Cover.rename (h : Cover p f m a) (r : A → C) (s : B → D)
    (tags : ∀ x, q (r x) ↔ p x)
    (comm : ∀ x, g (r x) = ren s (f x)) : Cover q g (ren r m) (ren s a) := by
  induction h generalizing C D with
  | head w d e =>
    refine .head ((tags _).mpr w) (d.rename r) ?_
    have k := weaken e s
    rw [renSub] at k
    rw [subRen,funext comm]
    exact k
  | plain w e =>
    exact .plain (fun k => w ((tags _).mp k)) (by rw [comm,e]; rfl)
  | pair _ _ i j => exact .pair (i _ _ tags comm) (j _ _ tags comm)
  | abs _ i =>
    apply Cover.abs
    apply i
    · intro x
      cases x with
      | none => rfl
      | some x => exact tags x
    · intro x
      cases x with
      | none => rfl
      | some x =>
        simp only [Option.map,up,comm,renRen]

theorem Cover.replace (h : Cover p f m a) {r : A → T C} {s : B → T D}
    (plain : ∀ x y, ¬p x → f x = var y → Cover q g (r x) (s y))
    (keep : ∀ x, p x → ∃ y, q y ∧ r x = var y)
    (comm : ∀ x, Beta (sub g (r x)) (sub s (f x))) :
    Cover q g (sub r m) (sub s a) := by
  induction h generalizing C D with
  | head w d e =>
    obtain ⟨_,u,v⟩ := keep _ w
    refine .head u (d.subst r v) ?_
    have b := Slots.instantiate e s
    rw [subSub] at b
    rw [subSub]
    exact (betaSub comm _).trans b
  | plain w e => exact plain _ _ w e
  | pair _ _ i j => exact .pair (i plain keep comm) (j plain keep comm)
  | @abs A B p f m a _ i =>
    apply Cover.abs
    apply i
    · intro x y t e
      cases x with
      | none =>
        cases e
        exact .plain (by simp [lift]) rfl
      | some x =>
        cases y with
        | none =>
          rw [up] at e
          cases h : f x <;> rw [h] at e <;> cases e
        | some y =>
          rw [up] at e
          have eq : f x = var y := by
            cases h : f x <;> rw [h] at e <;> cases e
            rfl
          exact (plain x y t eq).rename some some (fun _ => Iff.rfl) (fun _ => rfl)
    · intro x e
      cases x with
      | none => cases e
      | some x =>
        obtain ⟨y,u,v⟩ := keep x e
        exact ⟨some y,u,by rw [up,v]; rfl⟩
    · intro x
      cases x with
      | none => exact .refl
      | some x =>
        have k := weaken (comm x) some
        rw [renSub,renSub] at k
        rw [up,up,subRen,subRen]
        exact k

theorem Cover.beta {l : T (Option A)} {r : T (Option B)}
    (h : Cover (lift p) (up f) l r) (k : Cover p f m a) :
    Cover p f (sub (plug m) l) (sub (plug a) r) := by
  apply h.replace
  · intro x y t e
    cases x with
    | none =>
      cases e
      exact k
    | some x =>
      rw [up] at e
      cases h : f x <;> rw [h] at e <;> cases e
      exact .plain t h
  · intro i t
    cases i with
    | none => cases t
    | some x => exact ⟨x,t,rfl⟩
  · intro i
    cases i with
    | none => exact k.eqn
    | some x =>
      rw [plug,up,sub,cancel]
      exact .refl

theorem Cover.pull (h : Cover p f m a) (r : Par a b) :
    ∃ n, Par m n ∧ Cover p f n b := by
  induction r generalizing A with
  | var => exact ⟨_,.refl _,h⟩
  | lam u i =>
    cases h with
    | head w d e => exact ⟨_,.refl _,.head w d (e.trans (.lam u.sound))⟩
    | abs t =>
      obtain ⟨_,a,b⟩ := i t
      exact ⟨_,.lam a,.abs b⟩
  | app u v i j =>
    cases h with
    | head w d e => exact ⟨_,.refl _,.head w d (e.trans (.app u.sound v.sound))⟩
    | pair l r =>
      obtain ⟨_,a,b⟩ := i l
      obtain ⟨_,c,d⟩ := j r
      exact ⟨_,.app a c,.pair b d⟩
  | root u v i j =>
    have step := (Par.root u v).sound
    cases h with
    | head w d e => exact ⟨_,.refl _,.head w d (e.trans step)⟩
    | pair l r =>
      cases l with
      | head w d e => exact ⟨_,.refl _,.head w (.app d) ((Beta.app e r.eqn).trans step)⟩
      | abs l =>
        obtain ⟨_,a,b⟩ := i l
        obtain ⟨_,c,d⟩ := j r
        exact ⟨_,.root a c,b.beta d⟩

theorem Cover.push (h : Cover p f m a) (r : Par m n) :
    ∃ b, Par a b ∧ Cover p f n b := by
  induction r generalizing B with
  | var => exact ⟨_,.refl _,h⟩
  | lam _ i =>
    cases h with
    | head _ d _ => cases d
    | abs t =>
      obtain ⟨_,a,b⟩ := i t
      exact ⟨_,.lam a,.abs b⟩
  | app u v i j =>
    cases h with
    | head w d e =>
      have r := Par.app u v
      exact ⟨_,.refl _,.head w (d.par r)
        ((Slots.instantiate r.sound _).symm.trans e)⟩
    | pair l r =>
      obtain ⟨_,a,b⟩ := i l
      obtain ⟨_,c,d⟩ := j r
      exact ⟨_,.app a c,.pair b d⟩
  | root u v i j =>
    cases h with
    | head _ d _ => cases d with | app d => cases d
    | pair l r =>
      cases l with
      | head _ d _ => cases d
      | abs l =>
        obtain ⟨_,a,b⟩ := i l
        obtain ⟨_,c,d⟩ := j r
        exact ⟨_,.root a c,b.beta d⟩


theorem Cover.pullRed (h : Cover p f m a) (r : Red a b) :
    ∃ n, Red m n ∧ Cover p f n b := by
  induction r generalizing m with
  | refl => exact ⟨_,.refl,h⟩
  | step u _ i =>
    obtain ⟨_,v,t⟩ := h.pull u
    obtain ⟨_,w,d⟩ := i t
    exact ⟨_,.step v w,d⟩

theorem Cover.pushRed (h : Cover p f m a) (r : Red m n) :
    ∃ b, Red a b ∧ Cover p f n b := by
  induction r generalizing a with
  | refl => exact ⟨_,.refl,h⟩
  | step u _ i =>
    obtain ⟨_,v,t⟩ := h.push u
    obtain ⟨_,w,d⟩ := i t
    exact ⟨_,.step v w,d⟩

theorem start (m : T A) (f : A → T B) (p : A → Prop)
    (ordinary : ∀ x, ¬p x → ∃ y, f x = var y) : Cover p f m (sub f m) := by
  induction m generalizing B with
  | var x =>
    by_cases w : p x
    · exact .head w .var .refl
    · obtain ⟨y,e⟩ := ordinary x w
      rw [sub,e]
      exact .plain w e
  | app _ _ i j => exact .pair (i _ _ ordinary) (j _ _ ordinary)
  | lam _ i =>
    apply Cover.abs
    apply i
    intro x t
    cases x with
    | none => exact ⟨none,rfl⟩
    | some x =>
      obtain ⟨y,e⟩ := ordinary x t
      exact ⟨some y,by rw [up,e]; rfl⟩

def freeRun (m : T A) : Prop :=
  (∀ n, Red m n → ∀ x, ¬Head x n) ∧ (∀ u, ¬Red m (lam u))

-- Both children can be read, even when the operator has a lambda reduct.
def Supports (m : T A) (l r : T A) (f : A → T B) (u : T B) : Prop :=
  Red m (app l r) ∧ ∃ a b, Red u (app a b) ∧ Beta (sub f l) a ∧ Beta (sub f r) b

def CoversCone (m t : T A) (f : A → T B) (u : T B) : Prop :=
  Red m t ∧ ∀ v, Red t v → ∃ w, Red u w ∧ Cover (fun _ => True) f v w

theorem arrange (f : A → T B) (h : Beta (sub f m) a) : ∃ t, CoversCone m t f a := by
  obtain ⟨b,k,w⟩ := churchRosser.mp h
  have base := start m f (fun _ => True) (fun _ u => (u trivial).elim)
  obtain ⟨t,j,z⟩ := base.pullRed k
  refine ⟨t,j,?_⟩
  intro v r
  obtain ⟨s,p,y⟩ := z.pushRed r
  exact ⟨s,w.trans p,y⟩

theorem recover {t : T A} (inf : freeRun m) (mk : Red m t)
    (cover : Cover (fun _ => True) f t b) (ab : Red a b) :
    ∃ l r, t = app l r ∧ Supports m l r f a := by
  cases cover with
  | head _ d _ => exact (inf.1 _ mk _ d).elim
  | plain w _ => exact (w trivial).elim
  | pair l r => exact ⟨_,_,rfl,mk,_,_,ab,l.eqn,r.eqn⟩
  | abs _ => exact (inf.2 _ mk).elim

theorem three {f g h : A → T B} {a b c : T B} (inf : freeRun m)
    (e : Beta (sub f m) a) (u : Beta (sub g m) b) (v : Beta (sub h m) c) :
    ∃ l r, Supports m l r f a ∧ Supports m l r g b ∧ Supports m l r h c := by
  obtain ⟨x,mx,tx⟩ := arrange _ e
  obtain ⟨y,my,ty⟩ := arrange _ u
  obtain ⟨z,mz,tz⟩ := arrange _ v
  obtain ⟨w,xw,yw⟩ := mx.confluent my
  obtain ⟨s,ws,zs⟩ := (mx.trans xw).confluent mz
  have ms := mz.trans zs
  obtain ⟨_,aa,fa⟩ := tx _ (xw.trans ws)
  obtain ⟨_,bb,gb⟩ := ty _ (yw.trans ws)
  obtain ⟨_,cc,hc⟩ := tz _ zs
  obtain ⟨l,r,e,d⟩ := recover inf ms fa aa
  obtain ⟨_,_,i,j⟩ := recover inf ms gb bb
  obtain ⟨_,_,k,p⟩ := recover inf ms hc cc
  rw [e] at i k
  cases i
  cases k
  exact ⟨l,r,d,j,p⟩

open FrontierResearch.OpenLabels.Wait (Zero finalArg slotZero)

-- A well-founded certificate, with a possibly infinite set of premises.
inductive Loss : Closed → Prop where
  | binder {X : Closed} : ¬Zero X → Loss X
  | next {X U : Closed} : Beta X U → (∀ l r, Red U (app l r) → Loss r) → Loss X

variable {X Y U V : Closed}

theorem lamOnly {w : T (Option Empty)} (r : Red (lam w) Y) : ∃ t, Y = lam t := by
  generalize e : lam w = x at r
  induction r generalizing w with
  | refl => exact ⟨_,e.symm⟩
  | step p _ i =>
    cases e
    cases p with
    | lam => exact i rfl

theorem zeroConv (z : Zero X) (e : Beta X Y) : Zero Y := by
  intro v h
  obtain ⟨_,a,b⟩ := churchRosser.mp (e.trans h.sound)
  obtain ⟨_,rfl⟩ := lamOnly b
  exact z _ a

theorem Loss.change (h : Loss X) (e : Beta X Y) : Loss Y := by
  cases h with
  | binder k => exact .binder (fun r => k (zeroConv r e.symm))
  | next f a => exact .next (e.symm.trans f) a

theorem quiet (h : ¬Loss X) : Zero X := fun _ t => h (.binder (fun z => z _ t))

theorem escape (h : ¬Loss X) (e : Beta X U) :
    ∃ l r, Red U (app l r) ∧ ¬Loss r := by
  apply Classical.byContradiction
  intro t
  apply h
  refine .next e ?_
  intro l r a
  apply Classical.byContradiction
  intro w
  exact t ⟨l,r,a,w⟩

theorem split (h : Loss X) (z : Zero X) :
    ∃ U, Beta X U ∧ ∀ l r, Red U (app l r) → Loss r := by
  cases h with
  | binder k => exact (k z).elim
  | next f a => exact ⟨_,f,a⟩

theorem release (z : Zero X) (e : Beta (app X Y) V) :
    ∃ l r, Red V (app l r) ∧ Beta Y r := by
  obtain ⟨_,p,q⟩ := churchRosser.mp e
  obtain ⟨_,_,rfl,_,b⟩ := finalArg z p
  exact ⟨_,_,q,b.sound⟩

theorem carried (z : Zero X) (h : Loss Y) : Loss (app X Y) := by
  refine .next .refl ?_
  intro l r a
  obtain ⟨_,_,e,_,b⟩ := finalArg z a
  cases e
  exact h.change b.sound

theorem noLossLam {v : T (Option Empty)} (h : ¬Loss X) (e : Beta X (lam v)) : False :=
  zeroConv (quiet h) e _ .refl

-- Escape from the original filling after the two cones are fixed.
theorem synchronized {f g h : A → Closed} (inf : freeRun m) (o : ¬Loss (sub f m))
    (u : Beta (sub g m) U) (v : Beta (sub h m) V) :
    ∃ r, ¬Loss (sub f r) ∧
      (∃ l y, Red U (app l y) ∧ Beta (sub g r) y) ∧
      (∃ l y, Red V (app l y) ∧ Beta (sub h r) y) := by
  obtain ⟨y,my,ty⟩ := arrange _ u
  obtain ⟨z,mz,tz⟩ := arrange _ v
  obtain ⟨w,yw,zw⟩ := my.confluent mz
  have mw := my.trans yw
  obtain ⟨l,r,x,nd⟩ := escape o (Slots.instantiate mw.sound f)
  have base := start w f (fun _ => True) (fun _ u => (u trivial).elim)
  obtain ⟨s,ws,fa⟩ := base.pullRed x
  have ms := mw.trans ws
  obtain ⟨_,bb,gb⟩ := ty _ (yw.trans ws)
  obtain ⟨_,cc,hc⟩ := tz _ (zw.trans ws)
  obtain ⟨i,j,eq,_,a,b,ab,_,e⟩ := recover (a := sub f w) inf ms fa x
  obtain ⟨_,_,i',_,k,t,kt,_,u'⟩ := recover inf ms gb bb
  obtain ⟨_,_,j',_,q,d,qd,_,v'⟩ := recover inf ms hc cc
  rw [eq] at i' j'
  cases i'
  cases j'
  refine ⟨j,?_,⟨k,t,kt,u'⟩,⟨q,d,qd,v'⟩⟩
  cases eq
  cases fa with
  | head _ h _ => exact (inf.1 _ ms _ h).elim
  | pair _ t => exact fun d => nd (d.change t.eqn)

theorem divergent {f : A → Closed} (inf : freeRun m) : Zero (sub f m) := by
  intro w h
  have k := start m f (fun _ => True) (fun _ u => (u trivial).elim)
  obtain ⟨_,p,c⟩ := k.pullRed h
  cases c with
  | head _ d _ => exact inf.1 _ p _ d
  | abs _ => exact inf.2 _ p

variable {f₀ g₀ h₀ : A → Closed}

def hit (f g h : A → Closed) : Prop :=
  ∀ {x t}, Head x t → ¬Loss (sub f t) → Loss (sub g t) → Loss (sub h t) →
    ∃ l r, t = app l r ∧ Zero (sub f l) ∧ Zero (sub g l) ∧ Zero (sub h l)

theorem classify (law : hit f₀ g₀ h₀) (o : ¬Loss (sub f₀ m))
    (b : Loss (sub g₀ m)) (c : Loss (sub h₀ m)) :
    freeRun m ∨ ∃ l r, Red m (app l r) ∧ Zero (sub f₀ l) ∧
      Zero (sub g₀ l) ∧ Zero (sub h₀ l) := by
  apply Classical.or_iff_not_imp_right.mpr
  intro bad
  constructor
  · intro n mn x d
    have o' : ¬Loss (sub f₀ n) := fun w => o (w.change (Slots.instantiate mn.sound _).symm)
    obtain ⟨_,_,rfl,t⟩ := law d o' (b.change (Slots.instantiate mn.sound _))
      (c.change (Slots.instantiate mn.sound _))
    exact bad ⟨_,_,mn,t⟩
  · intro w mw
    exact noLossLam o (Slots.instantiate mw.sound f₀)

theorem bothZero (law : hit f₀ g₀ h₀) (o : ¬Loss (sub f₀ m))
    (b : Loss (sub g₀ m)) (c : Loss (sub h₀ m)) :
    Zero (sub g₀ m) ∧ Zero (sub h₀ m) := by
  rcases classify law o b c with inf | ⟨l,r,j,_,gz,hz⟩
  · exact ⟨divergent inf,divergent inf⟩
  exact ⟨zeroConv (slotZero gz (sub g₀ r)) (Slots.instantiate j.sound _).symm,
         zeroConv (slotZero hz (sub h₀ r)) (Slots.instantiate j.sound _).symm⟩

theorem descend (law : hit f₀ g₀ h₀) (o : ¬Loss (sub f₀ m))
    (b : Loss (sub g₀ m)) (c : Loss (sub h₀ m))
    (u : Beta (sub g₀ m) U) (v : Beta (sub h₀ m) V) :
    ∃ r, ¬Loss (sub f₀ r) ∧
      (∃ l y, Red U (app l y) ∧ Beta (sub g₀ r) y) ∧
      (∃ l y, Red V (app l y) ∧ Beta (sub h₀ r) y) := by
  rcases classify law o b c with inf | ⟨l,r,j,fz,gz,hz⟩
  · exact synchronized inf o u v
  refine ⟨r,?_,release gz ((Slots.instantiate j.sound _).symm.trans u),
    release hz ((Slots.instantiate j.sound _).symm.trans v)⟩
  intro w
  exact o ((carried fz w).change (Slots.instantiate j.sound _).symm)

theorem force (law : hit f₀ g₀ h₀) (b : Loss X) (eq : Beta (sub g₀ m) X)
    (c : Loss (sub h₀ m)) : Loss (sub f₀ m) := by
  induction b generalizing m with
  | binder k =>
    apply Classical.byContradiction
    intro o
    have w := (Loss.binder k).change eq.symm
    exact k (zeroConv (bothZero law o w c).1 eq)
  | next u all ih =>
    apply Classical.byContradiction
    intro o
    have w := (Loss.next u all).change eq.symm
    obtain ⟨_,v,hv⟩ := split c (bothZero law o w c).2
    obtain ⟨r,t,⟨l,y,q,e⟩,⟨i,j,d,w⟩⟩ := descend law o w c (eq.trans u) v
    exact t (ih l y q e ((hv i j d).change w.symm))


inductive Stack {B : Type} (a : T B) : Nat → T B → Prop where
  | base : Stack a 0 a
  | add {n : Nat} {t : T B} (p : Stack a n t) (u : T B) : Stack a (n+1) (app t u)

def Arity (k : Nat) (X : Closed) : Prop := ∀ t, Stack X k t → Zero t
def Safe (k : Nat) (X : Closed) : Prop := ∀ t, Stack X k t → ¬Loss t

theorem count {x : A} (d : Head x m) : ∃ k, Stack (var x) k m := by
  induction d with
  | var => exact ⟨0,.base⟩
  | app _ ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,.add h _⟩

theorem supply {x : A} {k : Nat} (d : Stack (var x) k m) (f : A → Closed) :
    Stack (f x) k (sub f m) := by
  induction d with
  | base => exact .base
  | add _ _ ih => exact .add ih _

theorem long {i k : Nat} (a : Arity k X) (u : Stack X i Y) (e : k ≤ i) : Zero Y := by
  induction u with
  | base =>
    have h : k = 0 := by omega
    cases h
    exact a _ .base
  | @add n t d b ih =>
    by_cases r : k ≤ n
    · exact slotZero (ih r) _
    · have h : k = n+1 := by omega
      cases h
      exact a _ (.add d b)

theorem pad {i j : Nat} (u : Stack X i Y) (z : Zero Y) :
    ∃ U, Stack X (i+j) U ∧ Zero U := by
  induction j with
  | zero => exact ⟨_,u,z⟩
  | succ j ih =>
    obtain ⟨_,d,w⟩ := ih
    exact ⟨_,.add d ident,slotZero w _⟩

theorem short {i k : Nat} (a : Safe k X) (u : Stack X i Y) (e : i < k) :
    ¬Zero Y := by
  intro z
  obtain ⟨t,d,w⟩ := pad (j := k - i - 1) u z
  have h := d.add ident
  rw [show i + (k - i - 1) + 1 = k by omega] at h
  exact a _ h (carried w (.binder (fun j => j _ .refl)))

-- Saturating arity may even depend on the individual name.
theorem exactHit
    (data : ∀ x, ∃ d, Safe d (f₀ x) ∧ Arity d (g₀ x) ∧ Arity d (h₀ x) ∧
      (Safe d (g₀ x) ∨ Safe d (h₀ x))) : hit f₀ g₀ h₀ := by
  intro x t d o a b
  obtain ⟨k,u,v,w,c⟩ := data x
  obtain ⟨i,s⟩ := count d
  have z : Arity k (f₀ x) := fun t e => quiet (u t e)
  have e : k < i := by
    by_cases eq : i = k
    · subst i
      cases c with
      | inl g => exact (g _ (supply s g₀) a).elim
      | inr h => exact (h _ (supply s h₀) b).elim
    by_cases h : i < k
    · exact (short u (supply s f₀) h (quiet o)).elim
    omega
  cases s with
  | base => omega
  | add s r =>
    exact ⟨_,r,rfl,long z (supply s f₀) (by omega),long v (supply s g₀) (by omega),
      long w (supply s h₀) (by omega)⟩

theorem saturation
    (data : ∀ x, ∃ d, Safe d (f₀ x) ∧ Arity d (g₀ x) ∧ Arity d (h₀ x) ∧
      (Safe d (g₀ x) ∨ Safe d (h₀ x)))
    (left : Loss (sub g₀ m)) (right : Loss (sub h₀ m)) : Loss (sub f₀ m) :=
  force (exactHit data) left .refl right

theorem allStacks {x : A} {t : T A} (d : Head x t)
    (z : Zero (f₀ x)) : Zero (sub f₀ t) := by
  induction d with
  | var => exact z
  | app _ ih => exact slotZero ih _

theorem passive
    (data : ∀ x, Zero (f₀ x) ∧ Zero (g₀ x) ∧ Zero (h₀ x) ∧
      (Loss (g₀ x) → Loss (h₀ x) → Loss (f₀ x)))
    (left : Loss (sub g₀ m)) (right : Loss (sub h₀ m)) : Loss (sub f₀ m) := by
  refine force ?_ left .refl right
  intro x t d o a b
  obtain ⟨z,u,v,c⟩ := data x
  cases d with
  | var => exact (o (c a b)).elim
  | app d => exact ⟨_,_,rfl,allStacks d z,allStacks d u,allStacks d v⟩

theorem mono (zs : ∀ x, Zero (f₀ x)) (zt : ∀ x, Zero (g₀ x))
    (bit : ∀ x, Loss (g₀ x) → Loss (f₀ x))
    (w : Loss (sub g₀ m)) : Loss (sub f₀ m) :=
  passive (fun x => ⟨zs x,zt x,zt x,fun d _ => bit x d⟩) w w

def double : Closed := lam (app (var none) (var none))
def node : Closed := lam (app (app (var none) (var none)) (app (var none) (var none)))
def bottom := app node node

theorem omegaLoss : Loss (app double double) := by
  have same : ∀ Y, Par (app double double) Y → Y = app double double := by
    intro y p
    cases p with
    | app u v =>
      have d : ∀ t, Par double t → t = double := by
        intro t h
        cases h with | lam k =>
          cases k with | app a b => cases a; cases b; rfl
      rw [d _ u,d _ v]
    | root u v =>
      cases u with | app a b =>
        cases a
        cases b
        cases v with | lam k =>
          cases k with | app a b => cases a; cases b; rfl
  have fixed : ∀ Y, Red (app double double) Y → Y = app double double := by
    have aux : ∀ {x y}, Red x y → x = app double double → y = app double double := by
      intro x y p e
      induction p with
      | refl => exact e
      | step a _ ih => cases e; exact ih (same _ a)
    exact fun _ p => aux p rfl
  refine .next .refl ?_
  intro l r a
  cases fixed _ a
  exact .binder (fun z => z _ .refl)

inductive Tree : Closed → Prop where
  | leaf : Tree bottom
  | pair {a b : Closed} : Tree a → Tree b → Tree (app a b)

theorem nodeRigid {V : T (Option Empty)}
    (p : Par (app (app (var none) (var none)) (app (var none) (var none))) V) :
    V = app (app (var none) (var none)) (app (var none) (var none)) := by
  cases p with | app l r =>
    cases l with | app x y =>
      cases r with | app a b => cases x; cases y; cases a; cases b; rfl

theorem advance (t : Tree X) (p : Par X Y) : Tree Y := by
  induction t generalizing Y with
  | leaf =>
    cases p with
    | app l r =>
      cases l with | lam x =>
        cases r with | lam y =>
          cases nodeRigid x
          cases nodeRigid y
          exact .leaf
    | root l r =>
      cases nodeRigid l
      cases r with | lam h =>
        cases nodeRigid h
        exact .pair .leaf .leaf
  | pair hl _ i j =>
    cases p with
    | app a b => exact .pair (i a) (j b)
    | root => cases hl

theorem treeRed (t : Tree X) (r : Red X Y) : Tree Y := by
  induction r with
  | refl => exact t
  | step p _ ih => exact ih (advance t p)

theorem bottomZero : Zero bottom := by
  intro b r
  cases treeRed .leaf r

theorem treeClass (t : Tree X) : Beta X bottom := by
  induction t with
  | leaf => exact .refl
  | pair _ _ i j =>
    have u : Beta bottom (app bottom bottom) := .root
    exact (i.app j).trans u.symm

theorem outside (w : Loss X) (e : Beta X bottom) : False := by
  induction w with
  | binder t => exact t (zeroConv bottomZero e.symm)
  | next h _ ih =>
    obtain ⟨a,b,c⟩ := churchRosser.mp (h.symm.trans e)
    cases treeRed .leaf c with
    | leaf =>
      have step : Red bottom (app bottom bottom) :=
        .step (.root (.refl _) (.refl _)) .refl
      exact ih _ _ (b.trans step) .refl
    | pair _ d => exact ih _ _ b (treeClass d)

theorem bottomSafe : ¬ Loss bottom := fun h => outside h .refl

#print axioms Cover.pull
#print axioms Cover.push
#print axioms three
#print axioms synchronized
#print axioms force
#print axioms exactHit
#print axioms saturation
#print axioms passive
#print axioms mono
#print axioms omegaLoss
#print axioms bottomZero
#print axioms bottomSafe
end Expose""")
