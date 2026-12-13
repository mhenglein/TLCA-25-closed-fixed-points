import FrontierResearch.DuplicationGroups.Exclusion

/-! Lifting normalization through specialization. A use of f with two or
    more arguments cannot supply one of a sequence of unary f heads.
    Before specialization only those overapplied uses can be discarded.
    During specialization we additionally track zero and one argument. -/
namespace FrontierResearch.DuplicationGroups.Unary
open T Bohm BohmSeed BohmView
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {x : A} {m n p q : T A} {C : Closed} {d : Bool}

inductive Extra (x : A) : T A → Prop where
  | two {a b : T A} : Extra x (var x ·ₗ a ·ₗ b)
  | more {a b : T A} : Extra x a → Extra x (a ·ₗ b)

theorem extraSub {s : A → T B} {z : B} (a : Extra x m) (e : s x = var z) :
    Extra z (sub s m) := by
  induction a with
  | two => simp only [sub,e]; exact .two
  | more _ ih => exact .more ih

theorem extraStep (a : Extra x m) (p : Par m n) : Extra x n := by
  induction a generalizing n with
  | two =>
    cases p with
    | app l _ =>
      cases l with | app d _ => cases d; exact .two
  | more k ih =>
    cases p with
    | app l _ => exact .more (ih l)
    | root => cases k

inductive Mark (C : Closed) : Bool → {A : Type} → A → T A → T A → Prop where
  | bare {A : Type} {x : A} {u : T A} :
      Beta (closedIn C) u → Mark C true x (var x) u
  | single {A : Type} {x : A} {v u t : T A} :
      Beta (closedIn C ·ₗ v) t → Mark C true x (var x ·ₗ u) t
  | over {d : Bool} {A : Type} {x : A} {a t : T A} :
      Extra x a → Mark C d x a t
  | var {d : Bool} {A : Type} {x y : A} : Mark C d x (var y) (var y)
  | app {d : Bool} {A : Type} {x : A} {l r a b : T A} :
      Mark C d x l a → Mark C d x r b → Mark C d x (app l r) (app a b)
  | lam {d : Bool} {A : Type} {x : A} {l r : T (Option A)} :
      Mark C d (some x) l r → Mark C d x (lam l) (lam r)

theorem rename (h : Mark C d x m n) (f : A → B) :
    Mark C d (f x) (ren f m) (ren f n) := by
  induction h generalizing B with
  | bare a =>
    have z := Factor.weaken a f
    rw [renAsSub f (closedIn _),closedSub] at z
    exact .bare z
  | single a =>
    have z := Factor.weaken a f
    rw [ren,renAsSub f (closedIn _),closedSub] at z
    exact .single z
  | over a => rw [renAsSub]; exact .over (extraSub a rfl)
  | var => exact .var
  | app _ _ l r => exact .app (l f) (r f)
  | lam _ ih => exact .lam (ih (Option.map f))

theorem subst (h : Mark C d x m n) {s t : A → T B} {z : B} (e : s x = var z)
    (g : ∀ i, Mark C d z (s i) (t i)) : Mark C d z (sub s m) (sub t n) := by
  induction h generalizing B with
  | bare a =>
    have u := Context.applySub a t
    rw [closedSub] at u
    rw [sub,e]
    exact .bare u
  | single a =>
    have u := Context.applySub a t
    rw [sub,closedSub] at u
    rw [sub,sub,e]
    exact .single u
  | over a => exact .over (extraSub a e)
  | var => exact g _
  | app _ _ l r => exact .app (l e g) (r e g)
  | lam _ ih =>
    apply Mark.lam
    apply ih
    · rw [up,e]; rfl
    · rintro (_|j)
      · exact .var
      · exact rename (g j) some

theorem self (C : Closed) (d : Bool) (x : A) (m : T A) : Mark C d x m m := by
  induction m with
  | var => exact .var
  | app _ _ l r => exact .app (l x) (r x)
  | lam _ ih => exact .lam (ih (some x))

theorem pull (h : Mark C true x m n) (r : Par n p) :
    ∃ q, Par m q ∧ Mark C true x q p := by
  induction r with
  | var => exact ⟨_, .refl _, h⟩
  | lam z ih =>
    cases h with
    | bare e => exact ⟨_,.refl _,.bare (e.trans (Par.lam z).sound)⟩
    | single e => exact ⟨_,.refl _,.single (e.trans (Par.lam z).sound)⟩
    | over a => exact ⟨_,.refl _,.over a⟩
    | lam b =>
      obtain ⟨_,a,c⟩ := ih b
      exact ⟨_, .lam a, .lam c⟩
  | app g t l r =>
    cases h with
    | bare e => exact ⟨_,.refl _,.bare (e.trans (Par.app g t).sound)⟩
    | single e => exact ⟨_,.refl _,.single (e.trans (Par.app g t).sound)⟩
    | over a => exact ⟨_,.refl _,.over a⟩
    | app a b =>
      obtain ⟨_,u,v⟩ := l a
      obtain ⟨_,w,z⟩ := r b
      exact ⟨_, .app u w, .app v z⟩
  | root g t l r =>
    cases h with
    | bare e => exact ⟨_,.refl _,.bare (e.trans (Par.root g t).sound)⟩
    | single e => exact ⟨_,.refl _,.single (e.trans (Par.root g t).sound)⟩
    | over a => exact ⟨_,.refl _,.over a⟩
    | app a b =>
      cases a with
      | bare e =>
        exact ⟨_,.refl _,.single ((Beta.app e .refl).trans (Par.root g t).sound)⟩
      | single => exact ⟨_,.refl _,.over .two⟩
      | over e => exact ⟨_,.refl _,.over (.more e)⟩
      | lam a =>
        obtain ⟨_,u,v⟩ := l a
        obtain ⟨_,w,z⟩ := r b
        refine ⟨_, .root u w, subst v rfl ?_⟩
        rintro (_|j)
        · exact z
        · exact .var

theorem forward (h : Mark C false x m n) (r : Par m p) :
    ∃ q, Par n q ∧ Mark C false x p q := by
  induction r with
  | var => exact ⟨_,.refl _,h⟩
  | lam _ ih =>
    cases h with
    | over a => cases a
    | lam k =>
      obtain ⟨_,l,t⟩ := ih k
      exact ⟨_,.lam l,.lam t⟩
  | app a b l r =>
    cases h with
    | over g => exact ⟨_,.refl _,.over (extraStep g (.app a b))⟩
    | app u v =>
      obtain ⟨_,w,b⟩ := l u
      obtain ⟨_,t,c⟩ := r v
      exact ⟨_,.app w t,.app b c⟩
  | root a b l r =>
    cases h with
    | over g => exact ⟨_,.refl _,.over (extraStep g (.root a b))⟩
    | app u v =>
      cases u with
      | over e => cases e
      | lam z =>
        obtain ⟨_,w,b⟩ := l z
        obtain ⟨_,t,c⟩ := r v
        refine ⟨_,.root w t,subst b rfl ?_⟩
        rintro (_|j)
        · exact c
        · exact .var

structure NoNormal (C : Closed) : Prop where
  bare : ∀ {A : Type} {t : T A}, Factor.normal t = true → ¬ Beta (closedIn C) t
  single : ∀ {A : Type} {s t : T A}, Factor.normal t = true → ¬ Beta (closedIn C ·ₗ s) t

theorem remove (w : NoNormal C) (h : Mark C d x m n) (k : Factor.normal n = true) :
    Mark C false x m n := by
  induction h with
  | bare a => exact (w.bare k a).elim
  | single a => exact (w.single k a).elim
  | over a => exact .over a
  | var => exact .var
  | lam _ ih => exact .lam (ih k)
  | app _ _ l r =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp k
    exact .app (l (Bool.and_eq_true_iff.mp u).2) (r v)

open Stages (Body)
open Choices (fresh)

theorem liftRed (h : Mark C true x m n) (u : Red n p) :
    ∃ q, Red m q ∧ Mark C true x q p := by
  induction u generalizing m with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_,u,v⟩ := pull h a
    obtain ⟨_,w,z⟩ := ih v
    exact ⟨_, .step u w,z⟩

theorem liftNormal (w : NoNormal C) (t : Body) {N : Closed}
    (h : Red (sub (plug C) t) N) (k : Factor.normal N = true) :
    ∃ q, Red t q ∧ Mark C false none q (closedIn N) := by
  have incl (Y : Closed) : ren some Y = (closedIn Y : Body) := by
    rw [closedIn]; congr 1; funext y; cases y
  have a := subst (self C true none t) (s := var) (t := fun x => ren some (plug C x))
    (z := none) rfl (by
      rintro (_|x)
      · exact .bare (by rw [plug,incl]; exact .refl)
      · cases x)
  rw [subId,←renSub] at a
  obtain ⟨_,r,d⟩ := liftRed a (h.map (f := ren some) (fun p => p.rename some))
  rw [incl] at d
  exact ⟨_,r,remove w d (by rw [closedIn,normalRen]; exact k)⟩

def test (x : A) : Nat → View A
  | 0 => .hole
  | i+1 => .ap (.sym x) (test x i)

def Productive (t : Body) := ∀ i, Reads t (test none i)

theorem testPass {i : Nat} (h : Mark C false x m n) (k : See none id m (test x i)) :
    See none id n (test x i) := by
  induction i generalizing m n with
  | zero => exact .skip
  | succ i ih =>
    rw [test] at k
    cases k with
    | ap _ l v =>
      cases l
      cases h with
      | over e =>
        cases e with | more g => cases g
      | app g d =>
        cases g with
        | over a => cases a
        | var => exact .ap (.sym _) .sym (ih d v)

theorem preserved {u v : Body} (h : Mark C false none u v) (t : Productive u) :
    Productive v := by
  intro i
  obtain ⟨_,p,k⟩ := t i
  clear t
  induction p generalizing v with
  | refl => exact ⟨_,.refl,testPass h k⟩
  | step s _ ih =>
    obtain ⟨_,r,e⟩ := forward h s
    obtain ⟨_,g,a⟩ := ih e k
    exact ⟨_,.step r g,a⟩

theorem ofLaw {u : Body} (h : Beta u (fresh ·ₗ u)) : Productive u := by
  intro i
  induction i with
  | zero => exact ⟨_,.refl,.skip⟩
  | succ i ih =>
    obtain ⟨_,r,v⟩ := ih
    exact Observes.beta ⟨_,Red.app .refl r,.ap (.sym _) .sym v⟩ h.symm

theorem appears {u : Body} (h : Productive u) : ∃ v, Red u (fresh ·ₗ v) := by
  obtain ⟨_,p,k⟩ := h 1
  rw [test] at k
  cases k with | ap _ l _ => cases l; exact ⟨_,p⟩

theorem peel {u : Body} (h : Productive (fresh ·ₗ u)) : Productive u := by
  intro i
  obtain ⟨_,p,k⟩ := h (i+1)
  obtain ⟨_,w,d⟩ := WeakHead.factor p
  cases w with
  | step s => cases s with | left a => cases a
  | refl =>
    cases d with
    | app _ g =>
      rw [test] at k
      cases k with | ap _ _ e => exact ⟨_,g,e⟩

/-- A head edit before the exposed f keeps all unary tests, even when
    both operands had to reduce after specialization. -/
def Move (C : Closed) (a b : Body) :=
  ∃ s t, Red a s ∧ Mark C false none s t ∧ Views.Agree t b

theorem moved {a b : Body} (w : Move C a b) (h : Productive a) : Productive b := by
  obtain ⟨_,_,p,m,k⟩ := w
  have a' := preserved m (fun i => Observes.beta (h i) p.sound)
  exact fun i => (Views.same k _).mp (a' i)

theorem moveHead {a b v : Body} (w : Move C a b) : Move C (a ·ₗ v) (b ·ₗ v) := by
  obtain ⟨_,_,p,m,k⟩ := w
  exact ⟨_,_,p.app .refl,.app m (self _ _ _ _),Views.apply k (.beta .refl)⟩

theorem moveJump {a b : Body} {r : Jump.Rule} (w : NoNormal C)
    (l : Jump.Fits r (sub (plug C) a)) (d : Jump.Fits r (sub (plug C) b)) :
    Move C (a ·ₗ b) (closedIn r.value) := by
  have left := Jump.actual l
  have right := Jump.actual d
  rw [closedSelf] at left right
  obtain ⟨_,g,k⟩ := liftNormal w _ left r.nf
  obtain ⟨_,p,z⟩ := liftNormal w _ right r.nf
  exact ⟨_,_,g.app p,.app k z,Jump.stable (r := r) (.beta .refl) (.beta .refl)⟩

open FrontierResearch.Canonical (outer inner box)
variable {c : Stages.Data} {r : Jump.Rule} {a b : Body} {Z W : Closed}

theorem notExtra (h : Productive a) (e : Extra none a) : False := by
  obtain ⟨_,p⟩ := appears h
  have keep {m n : Body} (u : Extra none m) (w : Red m n) : Extra none n := by
    induction w with
    | refl => exact u
    | step l _ ih => exact ih (extraStep u l)
  cases keep e p with | more g => cases g

theorem step (w : NoNormal (outer c)) (e : sub (plug (outer c)) a = W) (d : Jump.Head r W Z) :
    Extra none a ∨
    (∃ b, a = fresh ·ₗ b ∧ Z = box (inner c (sub (plug (outer c)) b))) ∨
    ∃ b, Move (outer c) a b ∧ sub (plug (outer c)) b = Z := by
  induction d generalizing a with
  | @root b x =>
    cases a with
    | var y => cases y with
      | none => contradiction
      | some z => cases z
    | lam => contradiction
    | app f v =>
      obtain ⟨l,t⟩ := T.app.inj e
      cases t
      cases f with
      | var y =>
        cases y with
        | some z => cases z
        | none =>
          right; left
          refine ⟨v,rfl,?_⟩
          have j := FrontierResearch.Canonical.expose c (sub (plug (outer c)) v)
          change outer c = lam b at l
          have root {m n : Closed} {t : Body} (l : m = lam t) :
              WeakHead.Head (m ·ₗ n) (sub (plug n) t) := by rw [l]; exact .root
          exact WeakHead.Head.det (root l) j
      | app => contradiction
      | lam u =>
        cases T.lam.inj l
        exact .inr (.inr ⟨_,⟨_,_,.step (.root (.refl _) (.refl _)) .refl,
          self _ _ _ _,.beta .refl⟩,contractSub u v _⟩)
  | jump l d =>
    cases a with
    | var y => cases y with
      | none => contradiction
      | some z => cases z
    | lam => contradiction
    | app f v =>
      obtain ⟨u,t⟩ := T.app.inj e
      have g : Jump.Fits r (sub (plug (outer c)) f) := by rw [u]; exact l
      have k : Jump.Fits r (sub (plug (outer c)) v) := by rw [t]; exact d
      exact .inr (.inr ⟨_,moveJump w g k,closedSub _ _⟩)
  | left l ih =>
    cases a with
    | var y => cases y with
      | none => contradiction
      | some z => cases z
    | lam => contradiction
    | app f v =>
      obtain ⟨u,t⟩ := T.app.inj e
      rcases ih u with g | ⟨b,rfl,_⟩ | ⟨b,j,k⟩
      · exact .inl (.more g)
      · exact .inl .two
      · exact .inr (.inr ⟨_,moveHead j,by rw [sub,k,t]⟩)

def Call (C : Closed) (X : Closed) := ∃ p, Productive p ∧ X = sub (plug C) p

theorem exposePath (w : NoNormal (outer c)) (e : sub (plug (outer c)) a = W)
    (g : Productive a) (p : Jump.Path r W Z) (v : Jump.Below r Z (lam b)) :
    ∃ N, Call (outer c) N ∧ Jump.Many r (box (inner c N)) (lam b) := by
  induction p generalizing a with
  | refl =>
    cases v
    obtain ⟨_,z⟩ := appears g
    cases a with
    | var x =>
      obtain ⟨_,q,d⟩ := WeakHead.factor z
      cases q with
      | step s => cases s
      | refl => cases d
    | lam => obtain ⟨_,k,_⟩ := Shorten.binder z; cases k
    | app => contradiction
  | step l tail ih =>
    rcases step w e l with h | ⟨u,rfl,z⟩ | ⟨y,m,k⟩
    · exact (notExtra g h).elim
    · cases z
      cases tail with
      | refl => exact ⟨_,⟨_,peel g,rfl⟩,Mixed.below v⟩
      | step s => cases s
    · exact ih k (moved m g) v

theorem expose (w : NoNormal (outer c)) (h : Call (outer c) W)
    (d : Jump.Many r W (lam b)) :
    ∃ N, Call (outer c) N ∧ Jump.Many r (box (inner c N)) (lam b) := by
  obtain ⟨p,g,rfl⟩ := h
  obtain ⟨_,l,s⟩ := Jump.factor d
  exact exposePath w rfl g l s

end FrontierResearch.DuplicationGroups.Unary
