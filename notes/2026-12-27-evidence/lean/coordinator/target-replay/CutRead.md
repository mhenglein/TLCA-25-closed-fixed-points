# CutRead.lean

Historical Lean input for coordinator/target-replay. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.UniformViews.Expose

/- Does specializing both halves to the same normal form force the
   selector to demand a supplied input? Check the demand inference on
   finite terms and the normal-form lifting used for interrupted packets.
   This does not formalize the numeric installation or solve TLCA 25. -/
namespace Access
open FrontierResearch FrontierResearch.T FrontierResearch.Factor
open FrontierResearch.UniformViews FrontierResearch.WeakHead
open FrontierResearch.Probes
open FrontierResearch.UniformViews.Spine
set_option autoImplicit false
local infixl:70 " •ₐ " => T.app
variable {A C E : Type} {m n t u p k : T A} {x : A} {i j : Nat}
variable {X Y P B : Closed}

open FrontierResearch.BohmSeed

/-- No open substitution and finite stack can produce a free head. -/
structure Dark (m : T A) : Prop where
  run : ∀ {C : Type} (s : A → T C) {v w : T C} {j : Nat} {y : C},
    Stack (sub s m) j v → Red v w → BohmView.Head y w → False

theorem travel {v : T A} (a : Stack m i t) (e : Red v m) :
    ∃ p, Stack v i p ∧ Red p t := by
  induction a with
  | nil => exact ⟨_,.nil,e⟩
  | push _ ih =>
    obtain ⟨_,l,r⟩ := ih
    exact ⟨_,.push l,r.app .refl⟩

theorem Dark.after (d : Dark m) (e : Red m n) : Dark n := by
  constructor
  intro C s v w j y a r h
  obtain ⟨_,b,k⟩ := travel a (subRed s e)
  exact d.run s b (k.trans r) h

theorem Dark.fill (d : Dark m) (s : A → T C) : Dark (sub s m) := by
  constructor
  intro D t v w j y a r h
  rw [subSub] at a
  exact d.run _ a r h

theorem Dark.rename (d : Dark m) (s : A → C) : Dark (ren s m) := by
  rw [renAsSub]
  exact d.fill _

theorem extendStack (a : Stack (m •ₐ n) i t) : Stack m (i+1) t := by
  induction a with
  | nil => exact .push .nil
  | push _ ih => exact .push ih

theorem Dark.more (d : Dark m) (n : T A) : Dark (m •ₐ n) := by
  constructor
  intro C s v w j y a r h
  exact d.run s (extendStack a) r h

theorem Dark.openLam {b : T (Option A)} (d : Dark (lam b)) : Dark b := by
  have g : Dark (ren some (lam b) •ₐ var (none : Option A)) := (d.rename some).more _
  have f : Red (ren some (lam b) •ₐ var (none : Option A)) b := by
    have e : sub (plug (var (none : Option A))) (ren (Option.map some) b) = b := by
      rw [subRen]
      have h : (fun x : Option A => plug (var (none : Option A)) (Option.map some x)) = var := by
        funext x; cases x <;> rfl
      rw [h,subId]
    exact .step WeakHead.Head.root.par (by rw [e]; exact .refl)
  exact g.after f

theorem Dark.noHead (d : Dark m) (h : BohmView.Head x m) : False := by
  have f : Stack (sub var m) 0 m := by rw [subId]; exact .nil
  exact d.run var f .refl h

theorem nhead (h : normal m = true) (e : absHead m = false) :
    ∃ x, BohmView.Head x m := by
  induction m with
  | var => exact ⟨_,.var⟩
  | lam => contradiction
  | app _ _ ih _ =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
    obtain ⟨x,g⟩ := ih b (by simpa using a)
    exact ⟨x,.app g⟩

theorem Dark.noNormal (d : Dark m) (h : normal m = true) : False := by
  induction m with
  | var => exact d.noHead .var
  | lam _ ih => exact ih d.openLam h
  | app =>
    obtain ⟨_,b⟩ := nhead h rfl
    exact d.noHead b

inductive Shadow : {A : Type} → T A → T A → Prop where
  | hide {A : Type} {m n : T A} : Dark m → Shadow m n
  | atom {A : Type} (x : A) : Shadow (var x) (var x)
  | ap {A : Type} {m n a b : T A} : Shadow m n → Shadow a b → Shadow (m •ₐ a) (n •ₐ b)
  | abs {A : Type} {m n : T (Option A)} : Shadow m n → Shadow (lam m) (lam n)

theorem Shadow.rename (h : Shadow m n) (s : A → C) : Shadow (ren s m) (ren s n) := by
  induction h generalizing C with
  | hide d => exact .hide (d.rename _)
  | atom => exact .atom _
  | ap _ _ l r => exact .ap (l _) (r _)
  | abs _ ih => exact .abs (ih _)

theorem Shadow.fill (h : Shadow m n) {s t : A → T C} (w : ∀ i, Shadow (s i) (t i)) :
    Shadow (sub s m) (sub t n) := by
  induction h generalizing C with
  | hide d => exact .hide (d.fill _)
  | atom x => exact w x
  | ap _ _ l r => exact .ap (l w) (r w)
  | abs _ ih =>
    apply Shadow.abs
    apply ih
    rintro (_|a)
    · exact .atom _
    · exact (w a).rename _

theorem Shadow.same (t : T A) : Shadow t t := by
  induction t with
  | var => exact .atom _
  | app _ _ l r => exact .ap l r
  | lam _ ih => exact .abs ih

theorem Shadow.follow (r : Par m p) (e : Shadow m n) :
    ∃ q, Par n q ∧ Shadow p q := by
  induction r with
  | var x => exact ⟨_,.refl _,e⟩
  | lam r ih =>
    cases e with
    | hide d => exact ⟨_,.refl _,.hide (d.after (.step (.lam r) .refl))⟩
    | abs a =>
      obtain ⟨_,b,c⟩ := ih a
      exact ⟨_,.lam b,.abs c⟩
  | app l r il ir =>
    cases e with
    | hide d => exact ⟨_,.refl _,.hide (d.after (.step (.app l r) .refl))⟩
    | ap a b =>
      obtain ⟨_,s,t⟩ := il a
      obtain ⟨_,z,f⟩ := ir b
      exact ⟨_,.app s z,.ap t f⟩
  | root l r il ir =>
    cases e with
    | hide d => exact ⟨_,.refl _,.hide (d.after (.step (.root l r) .refl))⟩
    | ap g b =>
      cases g with
      | hide d => exact ⟨_,.refl _,.hide ((d.more _).after (.step (.root l r) .refl))⟩
      | abs u =>
        obtain ⟨_,s,t⟩ := il u
        obtain ⟨_,z,f⟩ := ir b
        refine ⟨_,.root s z, t.fill ?_⟩
        rintro (_|x)
        · exact f
        · exact .atom _

theorem Shadow.finish (e : Shadow m n) (h : normal m = true) : n = m := by
  induction e with
  | hide d => exact (d.noNormal h).elim
  | atom => rfl
  | ap _ _ l r =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    rw [l (Bool.and_eq_true_iff.mp a).2,r b]
  | abs _ ih => rw [ih h]

theorem Shadow.liftNF (e : Shadow m n) (r : Red m p) (h : normal p = true) : Red n p := by
  induction r generalizing n with
  | refl => rw [e.finish h]; exact .refl
  | step a _ ih =>
    obtain ⟨_,b,g⟩ := e.follow a
    exact .step b (ih g h)

theorem generic {b : T (Option A)} (d : Dark m)
    (r : Red (sub (plug m) b) p) (h : normal p = true) (t : T A) :
    Red (sub (plug t) b) p := by
  apply Shadow.liftNF _ r h
  apply (Shadow.same b).fill
  rintro (_|x)
  · exact .hide d
  · exact .atom _



/-- No reachable binder or variable head. The property is insensitive to
    arbitrarily inefficient reductions beneath a redex. -/
structure Still (m : T A) : Prop where
  bare : ∀ {w : T A} {x : A}, Red m w → BohmView.Head x w → False
  cold : ∀ {b : T (Option A)}, Red m (lam b) → False

theorem Still.next (h : Still m) (r : Red m n) : Still n :=
  ⟨fun g f => h.bare (r.trans g) f, fun g => h.cold (r.trans g)⟩

theorem Still.more (h : Still m) (u : T A) : Still (m •ₐ u) := by
  suffices z : ∀ {a w : T A}, Still a → Red (a •ₐ u) w →
      ∃ l r, w = l •ₐ r ∧ Still l by
    constructor
    · intro w x e d
      obtain ⟨_,_,rfl,l⟩ := z h e
      cases d with | app g => exact l.bare .refl g
    · intro b e
      obtain ⟨_,_,f,_⟩ := z h e
      cases f
  intro a w b e
  generalize eq : a •ₐ u = t at e
  induction e generalizing a u with
  | refl => exact ⟨_,_,eq.symm,b⟩
  | step q _ ih =>
    rw [← eq] at q
    cases q with
    | root => exact (b.cold .refl).elim
    | app j _ => exact ih _ (b.next (.step j .refl)) rfl

theorem headOfStack (a : Stack (var x) i m) : BohmView.Head x m := by
  induction a with
  | nil => exact .var
  | push _ ih => exact .app ih

theorem Still.path (h : Still m) {s : A → T C} {w : T C} (r : Path (sub s m) w) :
    ∃ t, Still t ∧ sub s t = w := by
  generalize e : sub s m = v at r
  induction r generalizing m with
  | refl => exact ⟨_,h,e⟩
  | step u _ ih =>
    rw [← e] at u
    rcases Expose.pull u with ⟨_,_,j⟩ | ⟨_,q,o⟩
    · exact (h.bare .refl (headOfStack j)).elim
    · exact ih (h.next (.step q.par .refl)) o

theorem belowBack (h : Below m n) (v : BohmView.Head x n) : BohmView.Head x m := by
  induction h with
  | var => exact v
  | lam => cases v
  | app _ _ ih => cases v with | app a => exact .app (ih a)

theorem subHead {s : A → T C} {y : C} (h : BohmView.Head y (sub s m)) :
    ∃ x, BohmView.Head x m := by
  induction m with
  | var => exact ⟨_,.var⟩
  | lam => cases h
  | app _ _ ih _ =>
    cases h with
    | app a =>
      obtain ⟨_,v⟩ := ih a
      exact ⟨_,.app v⟩

theorem Still.fill (h : Still m) (s : A → T C) : Still (sub s m) := by
  constructor
  · intro w x e d
    obtain ⟨_,a,f⟩ := factor e
    obtain ⟨_,g,rfl⟩ := h.path a
    obtain ⟨_,u⟩ := subHead (belowBack f d)
    exact g.bare .refl u
  · intro b e
    obtain ⟨_,a,f⟩ := factor e
    cases f
    rcases Expose.projection a ⟨_,rfl⟩ with ⟨_,_,_,j,d⟩ | ⟨_,v⟩
    · exact h.bare j (headOfStack d)
    · exact h.cold v

theorem Still.dark (h : Still m) : Dark m := by
  constructor
  intro C s v w j y a r e
  have g : Still v := by
    clear r e
    induction a with
    | nil => exact h.fill _
    | push _ ih => exact ih.more _
  exact g.bare r e

theorem unstack (a : Stack m (i+1) t) :
    ∃ x, Stack (m •ₐ x) i t := by
  induction i generalizing t with
  | zero =>
    cases a with | push u => cases u; exact ⟨_,.nil⟩
  | succ _ ih =>
    cases a with
    | push u =>
      obtain ⟨_,g⟩ := ih u
      exact ⟨_,.push g⟩

theorem Dark.dropFresh (d : Dark (ren some m •ₐ var (none : Option A))) : Dark m := by
  constructor
  intro C s v w j y a r h
  have z (x : T C) : Dark (sub s m •ₐ x) := by
    let l : Option A → T C := fun e => Option.casesOn e x s
    have g := d.fill l
    rw [sub,subRen,sub] at g
    exact g
  cases j with
  | zero =>
    cases a
    exact ((z w).after (r.app .refl)).noHead (.app h)
  | succ i =>
    obtain ⟨x,g⟩ := unstack a
    have l := z x
    rw [← subId (sub s m •ₐ x)] at g
    exact l.run var g r h

theorem rebase (a : Stack m i t) (e : Beta n m) :
    ∃ p, Stack n i p ∧ Beta p t := by
  induction a with
  | nil => exact ⟨_,.nil,e⟩
  | push _ ih =>
    obtain ⟨_,l,r⟩ := ih
    exact ⟨_,.push l,r.app .refl⟩

theorem betaSub (s : A → T C) (e : Beta m n) : Beta (sub s m) (sub s n) := by
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  exact churchRosser.mpr ⟨_,subRed s l,subRed s r⟩

theorem Dark.change (d : Dark m) (e : Beta m n) : Dark n := by
  constructor
  intro C s v w j y a r h
  obtain ⟨_,k,g⟩ := rebase a (betaSub s e)
  obtain ⟨_,u,f⟩ := churchRosser.mp (g.trans r.sound)
  exact d.run s k u (headRed h f)

def Gives (X P : Closed) := ∃ i t, Stack X i t ∧ Beta t P

theorem Gives.back (e : Gives Y P) (r : Beta X Y) : Gives X P := by
  obtain ⟨_,_,a,b⟩ := e
  obtain ⟨_,d,f⟩ := rebase a r
  exact ⟨_,_,d,f.trans b⟩

theorem Gives.cut (a : Stack X i Y) (e : Gives Y P) : Gives X P := by
  induction a with
  | nil => exact e
  | push _ ih =>
    obtain ⟨_,_,h,v⟩ := e
    exact ih ⟨_,_,extendStack h,v⟩

theorem toStack (h : BohmView.Head x m) (s : A → T C) :
    ∃ i, Stack (s x) i (sub s m) := by
  induction h with
  | var => exact ⟨_,.nil⟩
  | app _ ih =>
    obtain ⟨_,w⟩ := ih
    exact ⟨_,.push w⟩

theorem Dark.liftLam {b : T (Option A)} (d : Dark b) : Dark (lam b) := by
  constructor
  intro C s v w j y a r h
  cases j with
  | zero =>
    cases a
    obtain ⟨_,g,f⟩ := factor r
    cases g with
    | refl => cases f; cases h
    | step e _ => cases e
  | succ i =>
    obtain ⟨x,g⟩ := unstack a
    have q := (d.fill (up s)).fill (plug x)
    have l : Dark (sub s (lam b) •ₐ x) :=
      q.change (Red.step WeakHead.Head.root.par .refl).sound.symm
    rw [← subId (sub s (lam b) •ₐ x)] at g
    exact l.run var g r h

/-- Two fillings. At the second, leave every newly opened binder as a
    free name. Any demand for that name would contradict darkness.
    The first filling instead receives the actual remaining stack. -/
theorem demandAux {s : A → Closed} {z : A → T C}
    (cold : ¬ Shows P) (miss : ∀ x, (¬ Gives (s x) P) ∨ ∃ w, z x = var w)
    (shadow : Dark (sub z m)) (stk : Stack (sub s m) i X) (eq : Beta X P) :
    Dark m := by
  induction i generalizing A C m X with
  | zero =>
    cases stk
    apply Still.dark
    constructor
    · intro w x r h
      rcases miss x with l | ⟨_,e⟩
      · obtain ⟨_,a⟩ := toStack h s
        exact l ⟨_,_,a,(subRed s r).sound.symm.trans eq⟩
      · exact (shadow.after (subRed z r)).noHead (h.subst _ e)
    · intro b r
      exact cold (transfer eq ⟨_,subRed s r⟩)
  | succ i ih =>
    by_cases q : ∃ b, Red m (lam b)
    · obtain ⟨b,r⟩ := q
      obtain ⟨_,a,e⟩ := rebase stk (subRed s r).sound.symm
      obtain ⟨x,g⟩ := unstack a
      let f : Option A → Closed := fun w => Option.casesOn w x s
      have u : Beta (sub f b) (sub s (lam b) •ₐ x) := by
        have h : sub (plug x) (sub (up s) b) = sub f b := by
          rw [subSub]
          have k : (fun t => sub (plug x) (up s t)) = f := by
            funext t
            cases t with
            | none => rfl
            | some y =>
              rw [up,subRen]
              change sub var (s y) = s y
              rw [subId]
          rw [k]
        rw [← h]
        exact (Red.step WeakHead.Head.root.par .refl).sound.symm
      obtain ⟨_,k,p⟩ := rebase g u
      have new : ∀ t, (¬ Gives (f t) P) ∨ ∃ w, up z t = var w := by
        rintro (_|t)
        · exact .inr ⟨none,rfl⟩
        · rcases miss t with a | ⟨w,d⟩
          · exact .inl a
          · exact .inr ⟨some w,by rw [up,d]; rfl⟩
      have ans := ih new (shadow.after (subRed z r)).openLam k (p.trans (e.trans eq))
      exact ans.liftLam.change r.sound.symm
    · apply Still.dark
      constructor
      · intro w x r h
        rcases miss x with l | ⟨_,e⟩
        · obtain ⟨_,a⟩ := toStack h s
          exact l (Gives.cut a ((show Gives (sub s m) P from ⟨_,_,stk,eq⟩).back (subRed s r).sound.symm))
        · exact (shadow.after (subRed z r)).noHead (h.subst _ e)
      · exact fun g => q ⟨_,g⟩

theorem demand {s : A → Closed} (cold : ¬ Shows P)
    (miss : ∀ x, ¬ Gives (s x) P) (shadow : Dark (sub s m))
    (ok : Gives (sub s m) P) : Dark m := by
  obtain ⟨_,_,k,e⟩ := ok
  exact demandAux cold (s := s) (z := s) (fun x => .inl (miss x)) shadow k e

theorem single {S : Closed} (cold : ¬ Shows P) (d : Dark (S •ₐ X))
    (ok : Gives (S •ₐ X) P) (miss : ¬ Gives X P) : Dark S := by
  apply Dark.dropFresh
  let f : Option Empty → Closed := plug X
  have e : sub f (ren some S •ₐ var none) = S •ₐ X := by
    rw [sub,subRen]
    change sub var S •ₐ X = _
    rw [subId]
  apply demand (s := f) cold
  · rintro (_|t)
    · exact miss
    · cases t
  · rw [e]; exact d
  · rw [e]; exact ok

theorem both {S : Closed} (cold : ¬ Shows P) (d : Dark (S •ₐ X •ₐ Y))
    (ok : Gives (S •ₐ X •ₐ Y) P) (a : ¬ Gives X P) (b : ¬ Gives Y P) :
    Dark S :=
  single cold (single cold d ok b) (Gives.cut (.push .nil) ok) a






abbrev Body := T (Option Empty)

theorem betaNF (e : Beta n p) (h : normal p = true) : Red n p := by
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  rwa [Rigid.eq (normalRigid h) r] at l

theorem genericOpen {b : Body} {S : Closed} (d : Dark S)
    (e : Beta (sub (plug S) b) B) (h : normal B = true) :
    Red b (ren some B) := by
  have g : Shadow (ren some (sub (plug S) b)) b := by
    rw [renSub]
    suffices Shadow (sub (fun x => ren some (plug S x)) b) (sub var b) by
      rwa [subId] at this
    apply (Shadow.same b).fill
    rintro (_|x)
    · exact .hide (d.rename _)
    · cases x
  have f : Red (ren some (sub (plug S) b)) (ren some B) :=
    (betaNF e h).map (fun h => h.rename some)
  exact g.liftNF f (by rwa [normalRen])

theorem zeroDark (cold : ¬ Shows P) : Dark P :=
  Still.dark ⟨(by intro w x; cases x), fun r => cold ⟨_,r⟩⟩

/-- After closing the other exterior names, the two halves cannot have
    normal form B at a dark value of the remaining head variable. -/
theorem halves {L N v : Body} {S : Closed} (h : normal B = true)
    (cold : ¬ Shows (B •ₐ B)) (a : Beta (sub (plug S) L) B)
    (b : Beta (sub (plug S) N) B) (see : Red (L •ₐ N) v)
    (z : BohmView.Head none v) : ¬ Dark S := by
  intro d
  have w : Dark (L •ₐ N) :=
    ((zeroDark cold).rename some).change
      ((genericOpen d a h).app (genericOpen d b h)).sound.symm
  exact (w.after see).noHead z

/-- S applied to the exposed arguments of any charged prefix equals P.
    The ordinary application to the open packet has zero, one or two such
    arguments. The selector itself may be any closed term. -/
theorem terminal {L N v : Body} {S : Closed} (h : normal B = true)
    (cold : ¬ Shows (B •ₐ B)) (a : Beta (sub (plug S) L) B)
    (b : Beta (sub (plug S) N) B) (see : Red (L •ₐ N) v)
    (z : BohmView.Head none v)
    (args : (Beta S (B •ₐ B)) ∨
      (∃ X, Beta (S •ₐ X) (B •ₐ B) ∧ ¬ Gives X (B •ₐ B)) ∨
      (∃ X Y, Beta (S •ₐ X •ₐ Y) (B •ₐ B) ∧ ¬ Gives X (B •ₐ B) ∧ ¬ Gives Y (B •ₐ B))) :
    False := by
  apply halves h cold a b see z
  rcases args with e | ⟨X,e,m⟩ | ⟨X,Y,e,m,n⟩
  · exact (zeroDark cold).change e.symm
  · exact single cold ((zeroDark cold).change e.symm) ⟨_,_,.nil,e⟩ m
  · exact both cold ((zeroDark cold).change e.symm) ⟨_,_,.nil,e⟩ m n

/-- A nonempty proper partial application of B to its standard arguments
    has a dark result at the special selector but a free head at the
    open selector. This cannot happen by using only normal arguments
    at the special selector when neither visible field supplies P. -/
inductive NormalArgs (S : Closed) : Body → Prop where
  | start (x : Closed) : NormalArgs S (ren some x)
  | more {r t : Body} {p : Closed} : NormalArgs S r →
      Beta (sub (plug S) t) p → normal p = true → NormalArgs S (r •ₐ t)

theorem NormalArgs.lift {S : Closed} {t : Body} (a : NormalArgs S t) (d : Dark S) :
    Beta t (ren some (sub (plug S) t)) := by
  induction a with
  | start x =>
    rw [subRen]
    change Beta (ren some x) (ren some (sub var x))
    rw [subId]
    exact .refl
  | more _ e h ih =>
    have u := genericOpen d e h
    have v := betaNF e h
    exact .app ih (u.sound.trans (v.map (fun h => h.rename some)).sound.symm)

theorem interrupted {S : Closed} {t v : Body}
    (cold : ¬ Shows P) (a : ¬ Gives X P) (b : ¬ Gives Y P)
    (reach : Gives (S •ₐ X •ₐ Y) P) (r : NormalArgs S t)
    (seen : Red t v) (f : BohmView.Head none v)
    (silent : Dark (sub (plug S) t)) (e : Beta (S •ₐ X •ₐ Y) (sub (plug S) t)) :
    False := by
  have d := both cold (silent.change e.symm) reach a b
  have g : Dark t := (silent.rename some).change (r.lift d).symm
  exact (g.after seen).noHead f

end Access

namespace PaidMarker
open FrontierResearch FrontierResearch.T
set_option autoImplicit false

structure Mark where
  op : Closed
  arg : Closed

variable {A B : Type} {k : Mark} {m n p q : T A} {i j : Nat}

def Safe (k : Mark) (m n : T A) : Prop :=
  ∀ s : A → Closed, Beta (sub s m) k.op → Beta (sub s n) k.arg → False

theorem Safe.renaming (e : Safe k m n) (r : A → B) :
    Safe k (ren r m) (ren r n) := by
  intro s l a
  rw [subRen] at l a
  exact e _ l a

theorem Safe.inst (e : Safe k m n) (r : A → T B) :
    Safe k (sub r m) (sub r n) := by
  intro s l a
  rw [subSub] at l a
  exact e _ l a

theorem Safe.advance (e : Safe k m n) (u : Par m p) (v : Par n q) :
    Safe k p q := by
  intro s l a
  exact e s ((u.subst (fun x => Par.refl (s x))).sound.trans l)
    ((v.subst (fun x => Par.refl (s x))).sound.trans a)

inductive Free (k : Mark) : {A : Type} → T A → T A → Prop where
  | var {A : Type} (x : A) : Free k (var x) (var x)
  | lam {A : Type} {m p : T (Option A)} : Free k m p → Free k (lam m) (lam p)
  | app {A : Type} {m p n q : T A} : Free k m p → Free k n q → Free k (app m n) (app p q)
  | root {A : Type} {m p : T (Option A)} {n q : T A} :
      Safe k (lam m) n → Free k m p → Free k n q →
      Free k (app (lam m) n) (sub (plug q) p)

theorem Free.plain (h : Free k m n) : Par m n := by
  induction h with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ b => exact .lam b
  | root _ _ _ l r => exact .root l r

theorem Free.rename (h : Free k m n) (r : A → B) : Free k (ren r m) (ren r n) := by
  induction h generalizing B with
  | var => exact .var _
  | app _ _ l t => exact .app (l _) (t _)
  | lam _ b => exact .lam (b _)
  | root e _ _ l t =>
    rw [contractRen]
    exact .root (e.renaming r) (l _) (t _)

theorem upFree {s t : A → T B} (h : ∀ x, Free k (s x) (t x)) :
    ∀ x, Free k (up s x) (up t x)
  | none => .var _
  | some x => (h x).rename some

theorem Free.subst (h : Free k m n) {s t : A → T B} (hs : ∀ x, Free k (s x) (t x)) :
    Free k (sub s m) (sub t n) := by
  induction h generalizing B with
  | var => exact hs _
  | app _ _ l r => exact .app (l hs) (r hs)
  | lam _ b => exact .lam (b (upFree hs))
  | root e _ _ l r =>
    rw [contractSub]
    exact .root (e.inst _) (l (upFree hs)) (r hs)

theorem Free.contract {a b : T (Option A)} (h : Free k a b) (l : Free k m n) :
    Free k (sub (plug m) a) (sub (plug n) b) := by
  apply h.subst
  intro x
  cases x with
  | none => exact l
  | some => exact .var _

theorem Free.join (h : Free k m n) (a : Par m p) : ∃ q, Par n q ∧ Free k p q := by
  induction h with
  | var => cases a; exact ⟨_, .var _, .var _⟩
  | lam _ ih =>
    cases a with
    | lam b =>
      obtain ⟨_, l, r⟩ := ih b
      exact ⟨_, .lam l, .lam r⟩
  | app hleft _ il ir =>
    cases a with
    | app a b =>
      obtain ⟨_, l, l'⟩ := il a
      obtain ⟨_, r, r'⟩ := ir b
      exact ⟨_, .app l r, .app l' r'⟩
    | root a b =>
      cases hleft
      obtain ⟨_, l, l'⟩ := il (.lam a)
      obtain ⟨_, r, r'⟩ := ir b
      cases l' with
      | lam u =>
        cases l with
        | lam v => exact ⟨_, .root v r, u.contract r'⟩
  | root e _ _ il ir =>
    cases a with
    | app a b =>
      cases a with
      | lam u =>
        obtain ⟨_, l, l'⟩ := il u
        obtain ⟨_, r, r'⟩ := ir b
        exact ⟨_, l.contract r, .root (e.advance (.lam u) b) l' r'⟩
    | root a b =>
      obtain ⟨_, l, l'⟩ := il a
      obtain ⟨_, r, r'⟩ := ir b
      exact ⟨_, l.contract r, l'.contract r'⟩

theorem Free.strip (h : Free k m n) (a : Red m p) : ∃ q, Red n q ∧ Free k p q := by
  induction a generalizing n with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_, b, c⟩ := h.join a
    obtain ⟨_, u, v⟩ := ih c
    exact ⟨_,.step b u,v⟩

inductive Path (k : Mark) : Nat → T A → T A → Prop where
  | done {m : T A} : Path k 0 m m
  | zero {i : Nat} {m n p : T A} : Free k m n → Path k i n p → Path k i m p
  | pay {i : Nat} {m n p : T A} : Par m n → Path k i n p → Path k (i+1) m p

theorem Path.red (h : Path k i m n) : Red m n := by
  induction h with
  | done => exact .refl
  | zero a _ b => exact .step a.plain b
  | pay a _ b => exact .step a b

theorem Path.add (h : Path k i m n) (w : Path k j n p) : Path k (i+j) m p := by
  induction h with
  | done => simpa using w
  | zero a _ ih => exact .zero a (ih w)
  | pay a _ ih => rw [Nat.succ_add]; exact .pay a (ih w)

theorem Path.rectangle (h : Path k i m n) (w : Red m p) :
    ∃ q, Path k i p q ∧ Red n q := by
  induction h generalizing p with
  | done => exact ⟨_,.done,w⟩
  | zero a _ ih =>
    obtain ⟨_, u, v⟩ := a.strip w
    obtain ⟨_, s, t⟩ := ih u
    exact ⟨_,.zero v s,t⟩
  | pay a _ ih =>
    obtain ⟨_, u, v⟩ := w.strip a
    obtain ⟨_, s, t⟩ := ih v
    exact ⟨_,.pay u s,t⟩

def Meet (k : Mark) (i : Nat) (m n : T A) := ∃ q, Path k i m q ∧ Red n q

theorem Meet.sound (h : Meet k i m n) : Beta m n := by
  obtain ⟨_,a,b⟩ := h
  exact a.red.sound.trans b.sound.symm

theorem complete (h : Beta m n) : ∃ i, Meet k i m n := by
  obtain ⟨t,a,b⟩ := churchRosser.mp h
  suffices ∃ i, Path k i m t by
    obtain ⟨_, s⟩ := this
    exact ⟨_,t,s,b⟩
  clear b h
  induction a with
  | refl => exact ⟨_,.done⟩
  | step r _ ih =>
    obtain ⟨_,p⟩ := ih
    exact ⟨_,.pay r p⟩

theorem Meet.left (h : Meet k i m n) (e : Red m p) : Meet k i p n := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,s,t⟩ := a.rectangle e
  exact ⟨_,s,b.trans t⟩

theorem Meet.triangle (h : Meet k i m n) (w : Meet k j n p) :
    Meet k (i+j) m p := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,u,v⟩ := w
  obtain ⟨_,s,t⟩ := u.rectangle b
  exact ⟨_,a.add s,v.trans t⟩

theorem Meet.right (h : Meet k i m n) (w : Path k 0 n p) :
    Meet k i m p := by
  simpa only [Nat.add_zero] using h.triangle (show Meet k 0 n p from ⟨_,w,.refl⟩)

theorem priced (e : Red m n) : ∃ i, Path k i m n := by
  induction e with
  | refl => exact ⟨_,.done⟩
  | step r _ ih =>
    obtain ⟨_,w⟩ := ih
    exact ⟨_,.pay r w⟩

theorem Free.self (k : Mark) (m : T A) : Free k m m := by
  induction m with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ b => exact .lam b

theorem Path.inst (h : Path k i m n) (s : A → T B) :
    Path k i (sub s m) (sub s n) := by
  induction h with
  | done => exact .done
  | zero a _ w => exact .zero (a.subst (fun x => Free.self k (s x))) w
  | pay a _ w => exact .pay (a.subst (fun x => Par.refl (s x))) w

theorem unscope (h : Meet k i (ren some m) (ren some n)) : Meet k i m n := by
  obtain ⟨_,a,b⟩ := h
  have x := a.inst (plug n)
  obtain ⟨_,j⟩ := priced (k:=k) b
  have y := j.inst (plug n)
  rw [cancel] at x y
  exact ⟨_,x,y.red⟩

abbrev O := T (Option Empty)
def z : O := var none
def out (x : O) := app z x

local infixl:70 " ⬝ " => T.app
def pk (m n : T A) := lam (var none ⬝ ren some m ⬝ ren some n)
theorem binder {t : T (Option A)} (g : Path k i (lam t) q) :
    ∃ a, q = lam a ∧ Path k i t a := by
  generalize e : lam t = z at g
  induction g generalizing t with
  | done => exact ⟨_,e.symm,.done⟩
  | zero a _ ih =>
    cases e
    cases a with
    | lam j =>
      obtain ⟨_,l,b⟩ := ih rfl
      exact ⟨_,l,.zero j b⟩
  | pay a _ ih =>
    cases e
    cases a with
    | lam j =>
      obtain ⟨_,l,b⟩ := ih rfl
      exact ⟨_,l,.pay j b⟩

theorem two {x u z : O} (h : Path k i (out x ⬝ u) z) :
    ∃ y w, z = out y ⬝ w ∧ Path k i x y ∧ Path k i u w := by
  generalize e : out x ⬝ u = t at h
  induction h generalizing x u with
  | done => exact ⟨_,_,e.symm,.done,.done⟩
  | zero a _ ih =>
    subst_vars
    cases a with
    | app f g =>
      cases f with
      | app d j =>
        cases d
        obtain ⟨_,_,w,q,r⟩ := ih rfl
        exact ⟨_,_,w,.zero j q,.zero g r⟩
  | pay a _ ih =>
    subst_vars
    cases a with
    | app f g =>
      cases f with
      | app d j =>
        cases d
        obtain ⟨_,_,w,q,r⟩ := ih rfl
        exact ⟨_,_,w,.pay j q,.pay g r⟩

variable {b c d x y t u : Closed}

theorem packet (h : Meet k i (pk c x) (pk d y)) : Meet k i c d ∧ Meet k i x y := by
  obtain ⟨_,a,r⟩ := h
  obtain ⟨_,q⟩ := priced (k := k) r
  obtain ⟨_,rfl,l⟩ := binder a
  obtain ⟨_,e,r⟩ := binder q
  cases e
  obtain ⟨_,_,rfl,m,v⟩ := two l
  obtain ⟨_,_,f,n,w⟩ := two r
  obtain ⟨g,i⟩ := T.app.inj f
  cases i
  cases (T.app.inj g).2
  exact ⟨(unscope (show Meet k _ _ _ from ⟨_,m,n.red⟩)),unscope ⟨_,v,w.red⟩⟩

theorem notI (h : Beta (pk c x) ident) : False := by
  obtain ⟨_,a,r⟩ := churchRosser.mp h
  rw [Rigid.eq (rigidLam (rigidSpine none 0)) r] at a
  obtain ⟨_,l⟩ := priced (k := ⟨c,c⟩) a
  obtain ⟨_,e,s⟩ := binder l
  cases e
  obtain ⟨_,_,e,_⟩ := two s
  cases e



end PaidMarker

namespace PaidMarker.Alias
open FrontierResearch FrontierResearch.T FrontierResearch.Factor
open FrontierResearch.UniformViews.Spine
local infixl:70 " ⬝ " => T.app
set_option autoImplicit false
variable {A : Type} {m n t u : T A} {B : Closed} {i : Nat} {k : Mark}

def Atom (t : T A) := ∀ a b, t ≠ a ⬝ b

theorem appTo (h : Red (m ⬝ n) t) (e : Atom t) : ∃ b, Red m (lam b) := by
  generalize eq : m ⬝ n = p at h
  induction h generalizing m n with
  | refl => exact (e _ _ eq.symm).elim
  | step a _ ih =>
    cases eq
    cases a with
    | root => exact ⟨_,.refl⟩
    | app f g =>
      obtain ⟨_,r⟩ := ih e rfl
      exact ⟨_,.step f r⟩

theorem must (a : Stack m (i+1) u) (h : Red u t) (e : Atom t) :
    ∃ b, Red m (lam b) := by
  induction i generalizing u t with
  | zero =>
    cases a with
    | push p => cases p; exact appTo h e
  | succ i ih =>
    cases a with
    | push p =>
      obtain ⟨_,r⟩ := appTo h e
      exact ih p r (by intro _ _ f; cases f)

theorem charge (cold : ¬ Shows (B ⬝ B))
    (a : Stack m (i+1) u) (h : Red u t) (e : Atom t)
    (s : A → Closed) (bill : Beta (sub s m) (B ⬝ B)) : False := by
  obtain ⟨_,r⟩ := must a h e
  apply cold
  exact transfer ((Access.betaSub s r.sound).symm.trans bill) ⟨_,.refl⟩

def SafeSpine (k : Mark) (m : T A) :=
  ∀ L N i, Stack (L ⬝ N) i m → Safe k L N

theorem headOK (h : WeakHead.Head m n) (e : SafeSpine k m) : Free k m n := by
  induction h with
  | root => exact .root (e _ _ _ .nil) (.self _ _) (.self _ _)
  | left _ ih => exact .app (ih (fun l a i s => e l a (i+1) (.push s))) (.self _ _)

theorem stripHead (p : WeakHead.Path m t)
    (s : ∀ u, Red u t → SafeSpine k u) : Path k 0 m t := by
  induction p with
  | refl => exact .done
  | step g r ih =>
    exact .zero (headOK g (s _ (.step g.par r.red))) (ih s)

theorem closed (cold : ¬ Shows (B ⬝ B)) {X : Closed} {b : T (Option Empty)}
    (p : WeakHead.Path X (lam b)) : Path ⟨B,B⟩ 0 X (lam b) := by
  apply stripHead p
  intro u r L N i a s l w
  cases i with
  | succ => exact charge cold a r (by intro _ _ f; cases f) s (.app l w)
  | zero =>
    cases a
    exact cold (transfer ((Access.betaSub s r.sound).symm.trans (.app l w)) ⟨_,.refl⟩)

theorem body (h : normal B = true) (cold : ¬ Shows (B ⬝ B))
    {X : T (Option Empty)} (r : Red X (var none)) :
    Path ⟨B,B⟩ 0 X (var none) := by
  obtain ⟨_,p,z⟩ := WeakHead.factor r
  cases z
  apply stripHead p
  intro u f L N i a s l w
  cases i with
  | succ => exact charge cold a f (by intro _ _ e; cases e) s (.app l w)
  | zero =>
    cases a
    have q : s = plug (s none) := by
      funext x
      cases x with
      | none => rfl
      | some x => cases x
    have bill : Beta (s none) (B ⬝ B) :=
      (Access.betaSub s f.sound).symm.trans (.app l w)
    exact Access.terminal (S := s none) h cold (q ▸ l) (q ▸ w) f .var (.inl bill)

theorem close {p q : T (Option A)} (a : Path k 0 p q) :
    Path k 0 (lam p) (lam q) := by
  generalize e : 0 = i at a
  induction a with
  | done => exact .done
  | pay => cases e
  | zero a _ ih => exact .zero (.lam a) (ih e)

theorem aliasZero (h : normal B = true) (cold : ¬ Shows (B ⬝ B))
    {X : Closed} (e : Beta X ident) : Path ⟨B,B⟩ 0 X ident := by
  obtain ⟨_,r,a⟩ := churchRosser.mp e
  rw [Rigid.eq (rigidLam (rigidSpine none 0)) a] at r
  obtain ⟨_,p,z⟩ := WeakHead.factor r
  cases z with
  | lam k => exact (closed cold p).add (close (body h cold k))


end PaidMarker.Alias
namespace PaidMarker
open FrontierResearch FrontierResearch.T
set_option autoImplicit false
local infixl:70 " ⬝ " => T.app
variable {A B : Type} {k : Mark} {m n p q : T A} {i j : Nat} {b c d x y t u : Closed}
structure Clock where
  body : O
  head : Closed
  rigid : Rigid body
  unroll : sub (plug (lam body)) body = head ⬝ (lam body ⬝ lam body)
  zero : ∀ b, ¬ Red head (lam b)

namespace Clock
variable (s : Clock)

def Bc := lam s.body
def P := s.Bc ⬝ s.Bc
def bill : Mark := ⟨s.Bc,s.Bc⟩

inductive Depth : Nat → Closed → Prop where
  | start : Depth 0 s.P
  | next {h z : Closed} {i : Nat} : Red s.head h → Depth i z → Depth (i+1) (h ⬝ z)

def spine (s : Clock) : Nat → Closed
  | 0 => s.P
  | n+1 => s.head ⬝ spine s n

theorem actual (j : Nat) : s.Depth j (s.spine j) := by
  induction j with
  | zero => exact .start
  | succ _ ih => exact .next .refl ih

variable {s : Clock}

theorem unique (l : s.Depth i x) (r : s.Depth j x) : i = j := by
  induction l generalizing j with
  | start =>
    cases r with
    | start => rfl
    | next h => exact (s.zero _ h).elim
  | next h _ ih =>
    cases r with
    | start => exact (s.zero _ h).elim
    | next _ q => exact congrArg Nat.succ (ih q)

theorem stay (l : s.Depth i x) (a : Free s.bill x y) : s.Depth i y := by
  induction l generalizing y with
  | start =>
    cases a with
    | app f g =>
      rw [Rigid.eq (rigidLam s.rigid) (Red.step f.plain .refl),
          Rigid.eq (rigidLam s.rigid) (Red.step g.plain .refl)]
      exact .start
    | root e _ _ =>
      apply False.elim
      apply e var <;> rw [subId] <;> exact .refl
  | next u _ ih =>
    cases a with
    | app l r => exact .next (u.trans (.step l.plain .refl)) (ih r)
    | root => exact (s.zero _ u).elim

theorem tick (l : s.Depth i x) (a : Par x y) :
    ∃ j, s.Depth j y ∧ i ≤ j ∧ j ≤ i+1 := by
  induction l generalizing y with
  | start =>
    cases a with
    | app f g =>
      rw [Rigid.eq (rigidLam s.rigid) (Red.step f .refl),
          Rigid.eq (rigidLam s.rigid) (Red.step g .refl)]
      exact ⟨_,.start,by decide,by decide⟩
    | root l r =>
      rw [Rigid.eq s.rigid (Red.step l .refl),
          Rigid.eq (rigidLam s.rigid) (Red.step r .refl),s.unroll]
      exact ⟨_,.next .refl .start,by decide,by decide⟩
  | next u _ ih =>
    cases a with
    | app l r =>
      obtain ⟨_,q,e,f⟩ := ih r
      exact ⟨_,.next (u.trans (.step l .refl)) q,by omega,by omega⟩
    | root => exact (s.zero _ u).elim

theorem times (l : s.Depth i x) (a : Path s.bill j x y) :
    ∃ w, s.Depth w y ∧ i ≤ w ∧ w ≤ i+j := by
  induction a generalizing i with
  | done => exact ⟨_,l,by omega,by omega⟩
  | zero e _ ih => exact ih (stay l e)
  | pay e _ ih =>
    obtain ⟨_,k,r,f⟩ := tick l e
    obtain ⟨_,m,w,q⟩ := ih k
    exact ⟨_,m,by omega,by omega⟩

theorem rate (a : Meet s.bill i s.P (s.spine j)) : j ≤ i := by
  obtain ⟨_,l,r⟩ := a
  obtain ⟨_,q⟩ := priced (k := s.bill) r
  obtain ⟨_,w,_,v⟩ := times .start l
  obtain ⟨_,m,e,_⟩ := times (s.actual _) q
  have t := unique w m
  omega

/-- Left and right can expose the requested coordinate for comparison.
    The price of reaching a coordinate on the right must be zero. -/
def cell (s : Clock) : Nat → Closed → Closed → Prop
  | 0, m, n => ∃ a b, Path s.bill 0 m (pk a b) ∧ a = n
  | j+1, m, n => ∃ a b, Path s.bill 0 m (pk a b) ∧ cell s j b n

theorem coordinate {A B : Closed} (e : Meet s.bill i x y) (l : s.cell j x A)
    (r : s.cell j y B) : Meet s.bill i A B := by
  induction j generalizing x y with
  | zero =>
    obtain ⟨_,_,a,rfl⟩ := l
    obtain ⟨_,_,b,rfl⟩ := r
    exact (packet ((e.left a.red).right b)).1
  | succ _ ih =>
    obtain ⟨_,_,a,g⟩ := l
    obtain ⟨_,_,b,h⟩ := r
    exact ih (packet ((e.left a.red).right b)).2 g h

theorem shifted {S : Nat → Closed}
    (l : ∀ n, s.cell n (S n) s.P) (r : ∀ n, s.cell n (S 0) (s.spine n))
    (e : Meet s.bill i (S j) (S 0)) : j ≤ i :=
  rate (coordinate e (l j) (r j))



end Clock

theorem pkSub (s : A → T B) (m n : T A) :
    sub s (pk m n) = pk (sub s m) (sub s n) := by
  simp only [pk,sub,up,subRen,renSub]

theorem Path.template (h : Path k i m n) (w : T (Option A)) :
    Path k i (sub (plug m) w) (sub (plug n) w) := by
  induction h with
  | done => exact .done
  | zero a _ ih =>
    refine .zero ((Free.self k w).subst ?_) ih
    rintro (_|x)
    · exact a
    · exact .var _
  | pay a _ ih =>
    refine .pay ((Par.refl w).subst ?_) ih
    rintro (_|x)
    · exact a
    · exact .var _

theorem Meet.template (h : Meet k i m n) (w : T (Option A)) :
    Meet k i (sub (plug m) w) (sub (plug n) w) := by
  obtain ⟨_,l,r⟩ := h
  obtain ⟨_,a⟩ := priced (k := k) r
  exact ⟨_,l.template w,(a.template w).red⟩

namespace Clock
variable (s : Clock)

def G : Closed := lam (lam (pk (var none)
  (var (some none) ⬝ var (some none) ⬝ (ren some (ren some s.head) ⬝ var none))))

def W (x : Closed) := s.G ⬝ s.G ⬝ x
def next : Closed := lam (pk (var none)
  (ren some (s.G ⬝ s.G) ⬝ (ren some s.head ⬝ var none)))

def S (s : Clock) : Nat → Closed
  | 0 => s.W s.P
  | n+1 => pk s.P (S s n)

def Short := ∀ w, s.body ≠ lam w
variable {s : Clock}
theorem safe2 (d : s.Short) {m : T (Option (Option Empty))} (x : Closed) :
    Safe s.bill (lam (lam m)) x := by
  intro t a _
  obtain ⟨_,u,f⟩ := churchRosser.mp a
  rw [Rigid.eq (rigidLam s.rigid) f] at u
  obtain ⟨_,l⟩ := priced (k := s.bill) u
  obtain ⟨_,p,g⟩ := binder l
  obtain ⟨_,y,_⟩ := binder g
  exact d _ ((T.lam.inj p).trans y)

theorem loadG (d : s.Short) : Free s.bill (s.G ⬝ s.G) s.next := by
  have g : Free s.bill (s.G ⬝ s.G)
      (sub (plug s.G) (lam (pk (var none)
        (var (some none) ⬝ var (some none) ⬝ (ren some (ren some s.head) ⬝ var none))))) :=
    .root (safe2 d _) (.self _ _) (.self _ _)
  have f : sub (up (plug s.G)) (ren some (ren some s.head)) = ren some s.head := by
    rw [subRen]
    change sub (fun x => ren some (plug s.G x)) (ren some s.head) = _
    rw [← renSub,cancel]
  simp only [sub,pkSub,up,plug,f] at g
  exact g

theorem openW (d : s.Short) (x : Closed) :
    Path s.bill 0 (s.W x) (pk x (s.W (s.head ⬝ x))) := by
  have r : Free s.bill (s.next ⬝ x)
      (sub (plug x) (pk (var none)
        (ren some (s.G ⬝ s.G) ⬝ (ren some s.head ⬝ var none)))) :=
    .root (safe2 d _) (.self _ _) (.self _ _)
  rw [pkSub,sub,sub,sub,cancel,sub,cancel] at r
  exact .zero (.app (loadG d) (.self _ _)) (.zero r .done)

theorem front (d : s.Short) (n : Nat) : s.cell n (s.S n) s.P := by
  induction n with
  | zero => exact ⟨_,_,openW d _,rfl⟩
  | succ n ih => exact ⟨_,_,.done,ih⟩

theorem back (d : s.Short) (n : Nat) (i : Nat) :
    s.cell n (s.W (s.spine i)) (s.spine (n+i)) := by
  induction n generalizing i with
  | zero => rw [Nat.zero_add]; exact ⟨_,_,openW d _,rfl⟩
  | succ n ih =>
    rw [Nat.succ_add, ← Nat.add_succ]
    exact ⟨_,_,openW d _,ih (i+1)⟩

theorem far (d : s.Short) (n : Nat) : s.cell n (s.S 0) (s.spine n) := by
  simpa only [Nat.add_zero,S,spine] using back d n 0

theorem lower (d : s.Short) (a : Meet s.bill i (s.S j) (s.S 0)) : j ≤ i :=
  shifted (front d) (far d) a

theorem one (d : s.Short) : Meet s.bill 1 (s.S 1) (s.S 0) := by
  have p : Path s.bill 1 s.P (s.head ⬝ s.P) :=
    .pay (.root (.refl _) (.refl _)) (by rw [Bc,s.unroll];exact .done)
  have q := p.template (pk (ren some s.P) (ren some (s.G ⬝ s.G) ⬝ var none))
  simp only [pkSub,sub,plug,cancel] at q
  exact ⟨_,q,(openW d _).red⟩

theorem upper (d : s.Short) (n : Nat) : Meet s.bill n (s.S n) (s.S 0) := by
  induction n with
  | zero => exact ⟨_,.done,.refl⟩
  | succ n ih =>
    have u := ih.template (pk (ren some s.P) (var none))
    simp only [pkSub,sub,plug,cancel] at u
    exact u.triangle (one d)



end Clock

def Zero (x : Closed) := ∀ b, ¬ Red x (lam b)

theorem splitCost (z : Zero x) (h : Path k i (x ⬝ y) u) :
    ∃ a b, u = a ⬝ b ∧ Path k i x a ∧ Path k i y b := by
  generalize e : x ⬝ y = t at h
  induction h generalizing x y with
  | done => exact ⟨_,_,e.symm,.done,.done⟩
  | zero a _ ih =>
    cases e
    cases a with
    | app f g =>
      obtain ⟨_,_,w,q,r⟩ := ih (fun _ t => z _ (.step f.plain t)) rfl
      exact ⟨_,_,w,.zero f q,.zero g r⟩
    | root => exact (z _ .refl).elim
  | pay a _ ih =>
    cases e
    cases a with
    | app f g =>
      obtain ⟨_,_,w,q,r⟩ := ih (fun _ t => z _ (.step f t)) rfl
      exact ⟨_,_,w,.pay f q,.pay g r⟩
    | root => exact (z _ .refl).elim

theorem Zero.next (z : Zero x) (y : Closed) : Zero (x ⬝ y) := by
  intro b r
  obtain ⟨_,p⟩ := priced (k := ⟨x,x⟩) r
  obtain ⟨_,_,w,_⟩ := splitCost z p
  cases w

theorem Meet.cancel (h : Meet k i (x ⬝ y) (t ⬝ u)) (z : Zero x) (w : Zero t) :
    Meet k i x t ∧ Meet k i y u := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,l⟩ := priced (k:=k) b
  obtain ⟨_,_,rfl,r,g⟩ := splitCost z a
  obtain ⟨_,_,e,j,q⟩ := splitCost w l
  cases e
  exact ⟨⟨_,r,j.red⟩,⟨_,g,q.red⟩⟩

theorem Clock.first {s : Clock} (e : Red s.P x) : x = s.P ∨ Red (s.head ⬝ s.P) x := by
  suffices z : ∀ {v w}, Red v w → s.P = v → w = s.P ∨ Red (s.head ⬝ s.P) w from z e rfl
  clear e
  intro v w k eq
  induction k with
  | refl => exact .inl eq.symm
  | step a r ih =>
    cases eq
    cases a with
    | app f g =>
      exact ih (by rw [Rigid.eq (rigidLam s.rigid) (Red.step f .refl),
        Rigid.eq (rigidLam s.rigid) (Red.step g .refl)]; rfl)
    | root f g =>
      rw [Rigid.eq s.rigid (Red.step f .refl),Rigid.eq (rigidLam s.rigid)
          (Red.step g .refl),s.unroll] at r
      exact .inr r

theorem Clock.openRight {s : Clock} (z : Zero x) (h : Meet s.bill i (x ⬝ y) s.P) :
    Meet s.bill i (x ⬝ y) (s.head ⬝ s.P) := by
  obtain ⟨a,r,u⟩ := h
  rcases s.first u with rfl|e
  · obtain ⟨_,_,w,g,_⟩ := splitCost z r
    rw [← (T.app.inj w).1] at g
    exact (z _ g.red).elim
  exact ⟨a,r,e⟩

/- K now prints links from every packet [t, stream(t)] to I inside
   its first component. Only the J and L list readings and one direct
   link need to be supplied by the actual programs. -/
theorem Clock.cold {s : Clock} :
    ¬ FrontierResearch.UniformViews.Spine.Shows s.P := by
  rintro ⟨_,r⟩
  rcases s.first r with eq|u
  · cases eq
  · exact Zero.next s.zero _ _ u


end PaidMarker

namespace PaidMarker.Last
open FrontierResearch FrontierResearch.T FrontierResearch.Probes
open FrontierResearch.UniformViews FrontierResearch.UniformViews.Spine
local infixl:70 " ⬝ " => T.app
set_option autoImplicit false
variable {A C : Type} {m n p q u v t x y : T A} {a b : T (Option A)}
  {k : Mark} {s : Clock} {i j : Nat}

/- A head segment ending just after a whole contraction. -/
inductive Clip : Nat → T A → T A → Prop where
  | endAt {a : T (Option A)} {x : T A} : Clip 1 (lam a ⬝ x) (sub (plug x) a)
  | before {i : Nat} {m n p : T A} : WeakHead.Head m n → Clip i n p →
      Clip (i+1) m p

theorem Clip.red (c : Clip i m n) : Red m n := by
  induction c with
  | endAt => exact .step (.root (.refl _) (.refl _)) .refl
  | before h _ ih => exact .step h.par ih

inductive Can : T A → Prop where
  | go {m n : T A} {b : T (Option A)} : Red m (lam b) → Can (m ⬝ n)

theorem Clip.can (c : Clip i m n) : Can m := by
  induction c with
  | endAt => exact .go .refl
  | before h _ ih =>
    cases h with
    | root => exact .go .refl
    | left u => cases ih with | go r => exact .go (.step u.par r)

theorem blocked {l : A} (h : BohmView.Head l m) (q : Can m) : False := by
  cases q with
  | go r =>
    cases h with
    | app k => cases headRed k r

theorem spineSplit {l : A} (h : BohmView.Head l m) (r : Red (m ⬝ n) p) :
    ∃ x y, p = x ⬝ y ∧ Red m x := by
  generalize e : m ⬝ n = z at r
  induction r generalizing m n with
  | refl => exact ⟨_,_,e.symm,.refl⟩
  | step a _ ih =>
    cases e
    cases a with
    | root => cases h
    | app f g =>
      obtain ⟨_,_,eq,l⟩ := ih (h.par f) rfl
      exact ⟨_,_,eq,.step f l⟩

theorem fromPaid {σ : A → Closed} {w : T (Option A)}
    (op : Beta (sub σ (lam a)) s.Bc) (r : Red a w) :
    Red (sub (up σ) w) s.body := by
  obtain ⟨_,l,z⟩ := churchRosser.mp op
  rw [Rigid.eq (rigidLam s.rigid) z] at l
  obtain ⟨_,e,g⟩ := Shorten.binder l
  cases e
  obtain ⟨_,f,k⟩ := g.confluent (subRed (up σ) r)
  rwa [Rigid.eq s.rigid f] at k

theorem onePlug {a b : T (Option A)} (e : Beta m n) (h : Red a b) :
    Beta (sub (plug m) a) (sub (plug n) b) :=
  (show Beta (lam a ⬝ m) (sub (plug m) a) from .root).symm.trans
    ((Beta.app (.lam h.sound) e).trans .root)

/- If a paid root has been opened, an open visit to its formal
   argument with a pending stack cannot have a later whole step.
   B's variable body is used before the argument is supplied. -/
theorem forbid {σ : A → Closed} {w : T (Option A)}
    (op : Beta (sub σ (lam a)) s.Bc) (arg : Beta (sub σ v) s.Bc)
    (r : Red a w) {l : Option A} (c : Stack (var l) j w)
    (use : Can (sub (plug v) w)) : False := by
  cases l with
  | some z => exact blocked ((Access.headOfStack c).subst (plug v) (z := z) rfl) use
  | none =>
    have d := fromPaid op r
    have e := s.unroll
    cases c with
    | nil =>
      have eq := Rigid.eq (rigidSpine none 0) d
      rw [eq] at e
      cases e
    | @push j u y prev =>
      obtain ⟨_,_,he,rr⟩ := spineSplit
        ((Access.headOfStack prev).subst (up σ) (z := none) rfl) d
      change sub (plug s.Bc) s.body = s.head ⬝ s.P at e
      rw [he,sub] at e
      have t := onePlug arg rr
      rw [← contractSub,(T.app.inj e).1] at t
      cases use with
      | go z =>
        have a := transfer t ⟨_,subRed σ z⟩
        exact s.zero _ a.choose_spec

#print axioms forbid

theorem pullClip {θ : A → T C} {z : T C} (c : Clip i (sub θ m) z)
    (no : ∀ u, Red m u → ∀ l j, Stack (var l) j u → Can (sub θ u) → False) :
    ∃ p, Clip i m p ∧ sub θ p = z := by
  generalize e : sub θ m = w at c
  induction c generalizing m with
  | @endAt a x =>
    cases m with
    | var l => exact (no _ .refl l 0 .nil (by rw [e];exact .go .refl)).elim
    | lam => cases e
    | app f g =>
      cases f with
      | var l => exact (no _ .refl l 1 (.push .nil) (by rw [e];exact .go .refl)).elim
      | app => cases e
      | lam b =>
        rw [sub,sub] at e
        cases e
        exact ⟨_,.endAt,contractSub _ _ _⟩
  | before h t ih =>
    rw [← e] at h
    rcases Expose.pull h with ⟨l,k,d⟩|⟨p,g,r⟩
    · exact (no _ .refl l k d (Clip.before h t).can).elim
    obtain ⟨q,a,u⟩ := ih (fun y m => no y (.step g.par m)) r
    exact ⟨_,.before g a,u⟩

theorem beforeWhole {σ : A → Closed}
    (op : Beta (sub σ (lam a)) s.Bc) (arg : Beta (sub σ v) s.Bc)
    (c : Clip i (sub (plug v) a) x) :
    ∃ p, Clip i a p ∧ sub (plug v) p = x :=
  pullClip c (fun _ r _ _ e g => forbid op arg r e g)


/- An interior charged cut before an enclosing root would need
   to expose a binder after being closed to P. -/
theorem insideFree (clock : Clock) (g : WeakHead.Head m n) {body : T (Option A)}
    (r : Red n (lam body)) : Free clock.bill m n := by
  induction g generalizing body with
  | @root a x =>
    refine .root ?_ (.self _ _) (.self _ _)
    intro σ u w
    have e : Beta (sub σ (lam a ⬝ x)) clock.P := .app u w
    have l : Red (lam a ⬝ x) (lam body) := .step (.root (.refl _) (.refl _)) r
    exact clock.cold (transfer e ⟨_,subRed σ l⟩)
  | left h ih =>
    obtain ⟨_,q⟩ := Alias.appTo r (by intro _ _ e; cases e)
    exact .app (ih q) (.self _ _)

theorem waitOp {k : Mark} (r : Path k 0 a b) (x : T A) :
    Path k 0 (lam a ⬝ x) (lam b ⬝ x) := by
  generalize e : 0 = i at r
  induction r with
  | done => exact .done
  | zero f _ ih => exact .zero (.app (.lam f) (.self _ _)) (ih e)
  | pay => cases e

def Finish (k : Mark) (m n : T A) :=
  ∃ x, Path k 0 m x ∧ Par x n

theorem finish (s : Clock) (c : Clip i m n) : Finish s.bill m n := by
  induction i generalizing A m n with
  | zero => cases c
  | succ i ih =>
    cases c with
    | endAt => exact ⟨_,.done,.root (.refl _) (.refl _)⟩
    | before h rest =>
      cases h with
      | @left m p x u =>
        cases rest.can with
        | go g =>
          obtain ⟨_,a,b⟩ := ih rest
          exact ⟨_,.zero (.app (insideFree s u g) (.self _ _)) a,b⟩
      | @root a x =>
        by_cases f : Safe s.bill (lam a) x
        · obtain ⟨_,p,q⟩ := ih rest
          exact ⟨_,.zero (.root f (.self _ _) (.self _ _)) p,q⟩
        · unfold Safe at f
          have neg : ∃ σ, Beta (sub σ (lam a)) s.Bc ∧ Beta (sub σ x) s.Bc := by
            apply Classical.byContradiction
            intro no
            exact f (fun w h l => no ⟨w,h,l⟩)
          obtain ⟨σ,l,r⟩ := neg
          obtain ⟨_,d,rfl⟩ := beforeWhole l r rest
          obtain ⟨_,p,q⟩ := ih d
          exact ⟨_,waitOp p x,.root q (.refl _)⟩

#print axioms finish

/- No whole price at an application that cannot become P.
   The same substitution witnesses any suffix up to beta. -/
def Far (s : Clock) (m : T A) := ∀ σ : A → Closed, ¬ Beta (sub σ m) s.P

theorem cheap (c : Clip i m n) (far : Far s n) : Path s.bill 0 m n := by
  induction c with
  | @endAt a x =>
    refine .zero (.root ?_ (.self _ _) (.self _ _)) .done
    intro σ l r
    have e : Beta (lam a ⬝ x) (sub (plug x) a) := .root
    exact far σ ((Access.betaSub σ e).symm.trans (.app l r))
  | before h t ih =>
    cases h with
    | left u =>
      cases t.can with
      | go g => exact .zero (.app (insideFree s u g) (.self _ _)) (ih far)
    | @root a x =>
      refine .zero (.root ?_ (.self _ _) (.self _ _)) (ih far)
      intro σ l r
      have e : Beta (lam a ⬝ x) _ := Beta.root.trans t.red.sound
      exact far σ ((Access.betaSub σ e).symm.trans (.app l r))

inductive Tail : T A → T A → Prop where
  | refl {m : T A} : Tail m m
  | left {m n p : T A} : WeakHead.Path m n → Tail (m ⬝ p) (n ⬝ p)

theorem Tail.red (e : Tail m n) : Red m n := by
  cases e with
  | refl => exact .refl
  | left h => exact h.red.app .refl

theorem lastWhole (h : WeakHead.Path m n) :
    Tail m n ∨ ∃ i z, Clip i m z ∧ Tail z n := by
  induction h with
  | refl => exact .inl .refl
  | step a r ih =>
    rcases ih with g|⟨d,p,c,l⟩
    · cases a with
      | root => exact .inr ⟨_,_,.endAt,g⟩
      | left b =>
        cases g with
        | refl => exact .inl (.left (.step b .refl))
        | left u => exact .inl (.left (.step b u))
    exact .inr ⟨_,_,.before a c,l⟩

theorem splitApp (h : Red m (x ⬝ y)) :
    ∃ a b, (m = a ⬝ b ∨ ∃ i, Clip i m (a ⬝ b)) ∧ Red a x ∧ Red b y := by
  obtain ⟨_,u,f⟩ := WeakHead.factor h
  cases f with
  | app e r =>
    rcases lastWhole u with g|⟨i,p,c,l⟩
    · cases g with
      | refl => exact ⟨_,_,.inl rfl,e.red,r⟩
      | left d => exact ⟨_,_,.inl rfl,d.red.trans e.red,r⟩
    · cases l with
      | refl => exact ⟨_,_,.inr ⟨_,c⟩,e.red,r⟩
      | left d => exact ⟨_,_,.inr ⟨_,c⟩,d.red.trans e.red,r⟩

theorem varEnd (nf : Factor.normal s.Bc = true) {l : A}
    (r : Red m (var l)) : Path s.bill 0 m (var l) := by
  classical
  obtain ⟨_,p,z⟩ := WeakHead.factor r
  cases z
  apply Alias.stripHead p
  intro u f L N i a σ e h
  cases i with
  | succ => exact Alias.charge s.cold a f (by intro _ _ g; cases g) σ (.app e h)
  | zero =>
    cases a
    let ψ : A → T (Option Empty) := fun j =>
      if j = l then var none else ren some (σ j)
    have one : ∀ t : T A, sub (plug (σ l)) (sub ψ t) = sub σ t := by
      intro t
      rw [subSub]
      congr 1
      funext j
      by_cases eq : j = l
      · subst j; simp only [ψ, if_true, plug, sub]
      · simp only [ψ,if_neg eq,cancel]
    have w : Red (sub ψ L ⬝ sub ψ N) (var none) := by
      have v := subRed ψ f
      simpa only [sub,ψ,if_true] using v
    have b : Beta (σ l) s.P := (Access.betaSub σ f.sound).symm.trans (.app e h)
    exact Access.terminal (B := s.Bc) (S := σ l) nf s.cold (by rw [one];exact e)
      (by rw [one];exact h) w .var (.inl b)

theorem lambdaEnd (s : Clock) (r : Red m (lam a)) :
    ∃ b, Path s.bill 0 m (lam b) ∧ Red b a := by
  obtain ⟨_,p,z⟩ := WeakHead.factor r
  cases z with
  | lam d =>
    refine ⟨_,?_,d⟩
    suffices go : ∀ {w : T A} {b : T (Option A)},
        WeakHead.Path w (lam b) → Path s.bill 0 w (lam b) from go p
    intro w b q
    generalize e : lam b = z at q
    induction q with
    | refl => exact .done
    | step h r ih =>
      cases e
      exact .zero (insideFree _ h r.red) (ih rfl)
#print axioms varEnd
#print axioms lambdaEnd

theorem unused (e : i ≤ j) (r : Path k i m n) : Path k j m n := by
  induction e with
  | refl => exact r
  | step _ ih => exact .pay (.refl _) ih

theorem twoZero (l : Path k 0 m n) (r : Path k 0 x y) :
    Path k 0 (m ⬝ x) (n ⬝ y) := by
  have a := l.template (var none ⬝ ren some x)
  have b := r.template (ren some n ⬝ var none)
  simp only [sub,plug,cancel] at a b
  exact a.add b

theorem front (a : Path k (i+1) m n) :
    ∃ x y, Path k 0 m x ∧ Par x y ∧ Path k i y n := by
  generalize e : i+1 = j at a
  induction a with
  | done => cases e
  | zero f _ ih =>
    obtain ⟨_,_,p,r,q⟩ := ih e
    exact ⟨_,_,.zero f p,r,q⟩
  | pay h g _ => cases e; exact ⟨_,_,.done,h,g⟩

theorem sync (l : Path k i m n) (r : Path k i x y) :
    Path k i (m ⬝ x) (n ⬝ y) := by
  induction i generalizing m x with
  | zero => exact twoZero l r
  | succ i ih =>
    obtain ⟨_,_,a,b,c⟩ := front l
    obtain ⟨_,_,f,g,h⟩ := front r
    have d := (twoZero a f).add (.pay (.app b g) (ih c h))
    rwa [Nat.zero_add] at d

theorem wrap (w : Path k i a b) : Path k i (lam a) (lam b) := by
  induction w with
  | done => exact .done
  | zero f _ ih => exact .zero (.lam f) ih
  | pay h _ ih => exact .pay (.lam h) ih

open Classical in
noncomputable def fee (s : Clock) (m : T A) : Nat := if Far s m then 0 else 1

noncomputable def cap (s : Clock) {A : Type} : T A → Nat
  | var _ => 0
  | lam a => cap s a
  | m ⬝ n => fee s (m ⬝ n) + max (cap s m) (cap s n)

theorem atApp (r : Red m (x ⬝ y)) (s : Clock) :
    ∃ a b, Path s.bill (fee s (x ⬝ y)) m (a ⬝ b) ∧ Red a x ∧ Red b y := by
  obtain ⟨u,v,c,l,h⟩ := splitApp r
  refine ⟨u,v,?_,l,h⟩
  rcases c with e|⟨d,a⟩
  · rw [e];exact unused (Nat.zero_le _) .done
  unfold fee
  split
  next b =>
    apply cheap a
    intro σ eq
    exact b σ ((Access.betaSub σ (l.app h).sound).symm.trans eq)
  next =>
    obtain ⟨_,p,q⟩ := finish s a
    exact p.add (.pay q .done)

/-- Cost of reaching the literal endpoint, including nonnormal
    endpoints with arbitrary free variables. No bound on unpaid work. -/
theorem replay (nf : Factor.normal s.Bc = true) (r : Red m n) :
    Path s.bill (cap s n) m n := by
  induction n with
  | var => exact varEnd nf r
  | lam b ih =>
    obtain ⟨_,p,k⟩ := lambdaEnd s r
    have u := p.add (wrap (ih k))
    rwa [Nat.zero_add] at u
  | app a b ih jh =>
    obtain ⟨_,_,p,l,g⟩ := atApp r s
    exact p.add (sync (unused (Nat.le_max_left _ _) (ih l))
      (unused (Nat.le_max_right _ _) (jh g)))

def appDepth {A : Type} : T A → Nat
  | var _ => 0
  | lam a => appDepth a
  | m ⬝ n => 1 + max (appDepth m) (appDepth n)

theorem capBound (s : Clock) (n : T A) : cap s n ≤ appDepth n := by
  induction n with
  | var => exact Nat.le_refl _
  | lam _ ih => exact ih
  | app a b ih jh =>
    rw [cap,appDepth]
    apply Nat.add_le_add _ (by omega)
    unfold fee
    split <;> decide

theorem computed (nf : Factor.normal s.Bc = true) (r : Red m n) :
    Path s.bill (appDepth n) m n :=
  unused (capBound _ _) (replay nf r)

#print axioms replay
#print axioms computed

/- t is the literal target, w marks one subtree in t by opening it
   to other names. Price only that route and the chosen subtree.
   All other work may be performed in the open after the cut. -/
inductive Route (s : Clock) :
    {A C : Type} → (A → C) → T A → T C → Nat → Prop where
  | here {A C : Type} (ρ : A → C) (t : T A) (w : T C) :
      Route s ρ t w (cap s t)
  | left {A C : Type} {ρ : A → C} {x y : T A} {w : T C} {i} :
      Route s ρ x w i → Route s ρ (x ⬝ y) (w ⬝ ren ρ y) (fee s (x ⬝ y) + i)
  | right {A C : Type} {ρ : A → C} {x y : T A} {w : T C} {i} :
      Route s ρ y w i → Route s ρ (x ⬝ y) (ren ρ x ⬝ w) (fee s (x ⬝ y) + i)
  | lam {A C : Type} {ρ : A → C} {b : T (Option A)} {w : T (Option C)} {i} :
      Route s (Option.map ρ) b w i → Route s ρ (T.lam b) (T.lam w) i

theorem wk {ρ : A → C} {θ : C → T A} (h : ∀ i, θ (ρ i) = var i) (x : T A) :
    sub θ (ren ρ x) = x := by
  rw [subRen,show (fun i => θ (ρ i)) = var from funext h,subId]

theorem focus {ρ : A → C} {θ : C → T A} {w : T C}
    (nf : Factor.normal s.Bc = true)
    (g : Route s ρ t w i) (holds : ∀ j, θ (ρ j) = var j)
    (e : sub θ w = t) (r : Red m t) :
    ∃ z, Path s.bill i m (sub θ z) ∧ Red z w := by
  induction g with
  | here =>
    exact ⟨_,by rw [e];exact replay nf r,.refl⟩
  | @left A C ρ x y w i _ ih =>
    obtain ⟨u,v,p,l,h⟩ := atApp r s
    obtain ⟨z,a,b⟩ := ih holds (T.app.inj e).1 l
    refine ⟨z ⬝ ren ρ v,?_,b.app (h.map (fun q => q.rename ρ))⟩
    rw [sub,wk holds]
    exact p.add (sync a (unused (Nat.zero_le _) .done))
  | @right A C ρ x y w i _ ih =>
    obtain ⟨u,v,p,l,h⟩ := atApp r s
    obtain ⟨z,a,b⟩ := ih holds (T.app.inj e).2 h
    refine ⟨ren ρ u ⬝ z,?_,(l.map (fun q => q.rename ρ)).app b⟩
    rw [sub,wk holds]
    exact p.add (sync (unused (Nat.zero_le _) .done) a)
  | @lam A C ρ b w i _ ih =>
    obtain ⟨_,p,k⟩ := lambdaEnd s r
    have t : ∀ j, up θ (Option.map ρ j) = var j := by
      rintro (_|j)
      · rfl
      · change ren some (θ (ρ j)) = _
        rw [holds];rfl
    obtain ⟨z,u,h⟩ := ih t (T.lam.inj e) k
    refine ⟨lam z,?_,h.lam⟩
    have l := p.add (wrap u)
    rw [Nat.zero_add] at l
    exact l

theorem stored {w : T (Option Empty)} {X Tgt : Closed} (nf : Factor.normal s.Bc = true)
    (g : Route s some Tgt w i) (e : sub (plug s.P) w = Tgt) (r : Red X Tgt) :
    ∃ z, Path s.bill i X (sub (plug s.P) z) ∧ Red z w ∧
      ∀ a : Closed, Red (sub (plug a) z) (sub (plug a) w) := by
  obtain ⟨z,p,h⟩ := focus nf g (fun _ => rfl) e r
  exact ⟨z,p,h,fun a => subRed (plug a) h⟩

#print axioms stored
end PaidMarker.Last
#eval Lean.versionString
open FrontierResearch FrontierResearch.T PaidMarker PaidMarker.Last
#print PaidMarker.Clock
#print PaidMarker.Safe
#print PaidMarker.Path
#print PaidMarker.Last.Clip
#print PaidMarker.Last.Finish
#print PaidMarker.Last.Far
#print PaidMarker.Last.cap
#print PaidMarker.Last.Route
#check @WeakHead.factor
#check @UniformViews.Expose.pull
#check @PaidMarker.Last.forbid
#check @PaidMarker.Last.beforeWhole
#check @PaidMarker.Last.finish
#check @PaidMarker.Last.varEnd
#check @PaidMarker.Last.atApp
#check @PaidMarker.Last.sync
#check @PaidMarker.Last.replay
#check @PaidMarker.Last.computed
#check @PaidMarker.Last.focus
#check @PaidMarker.Last.stored
#print axioms PaidMarker.Last.focus
namespace PaidMarker.Last
theorem siblingCheck (s : Clock) (n : Nat) :
    Red (pk s.P s.P) (pk s.P (s.spine n)) ∧
    ∀ i, Path s.bill i (pk s.P s.P) (pk s.P (s.spine n)) → n ≤ i := by
  have r : Red s.P (s.spine n) := by
    induction n with
    | zero => exact .refl
    | succ n ih =>
      refine .step (.root (.refl _) (.refl _)) ?_
      rw [Clock.Bc,s.unroll]
      exact Red.refl.app ih
  constructor
  · have d := r.map (fun h => h.rename (some : Empty → Option Empty))
    exact (Red.refl.app d).lam
  · intro i p
    exact Clock.rate (packet (show Meet s.bill i _ _ from ⟨_,p,.refl⟩)).2
#check @siblingCheck
#print axioms siblingCheck
end PaidMarker.Last

```
