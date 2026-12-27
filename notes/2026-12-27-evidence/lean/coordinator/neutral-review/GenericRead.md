# GenericRead.lean

Historical Lean input for coordinator/neutral-review. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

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

#print axioms generic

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

#print axioms Dark.dropFresh
#print axioms Still.dark
#print axioms demandAux
#print axioms both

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

#print axioms terminal
#print axioms interrupted
end Access
#eval Lean.versionString
open Access FrontierResearch
#print Access.Dark
#print Access.Gives
#print Access.NormalArgs
#check @Access.genericOpen
#check @Access.demandAux
#check @Access.both
#check @Access.halves
#check @Access.terminal
#check @Access.interrupted
#print axioms Access.genericOpen
#print axioms Access.halves

```
