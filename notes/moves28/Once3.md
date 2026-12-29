# Does a single exceptional print suffice? · Lean input

29 December 2026 · [Reproduction](once-replay.md)

[Proof](once.md). This is the appended fragment. First reconstruct the [Twin21](Twin21.md) input. Inspect Last.read1, lastItem, readView, listLess, Line.Table, shrink, many, Once.link, sync, injection and all. Full input SHA-256 `f380557b9ac2860e7169f618a296106636f9abe7a81540590c66af27cbd69ac3`.

SHA-256 `f4476797c7416ddf5b49b5df09b2df56f73aac7392ba0566824f465e7bba5e43`

```lean
namespace FrontierResearch.Last
open T Factor Recurrence FixedTraces Shorten WeakHead Bohm FreshLink
open FixedTraces.Stage
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
abbrev Cell := T (Option Empty)
variable {c e : Stages.Data} {U V R S Z P Q : Cell} {x y m n z b a : Closed}

def nextData (e : Stages.Data) : Stages.Data := {e with t := Stages.index e 1}

theorem shift (e : Stages.Data) (k : Nat) :
    index (A := Empty) (nextData e) k = index e (k+1) := by
  induction k with
  | zero =>
    rw [Select.indexLift,Select.indexLift]
    rfl
  | succ k ih => rw [index,index,ih]; rfl

theorem shiftItem (e : Stages.Data) (y : Closed) :
    item (nextData e) 0 y = item e 1 y := by
  unfold item stage op fAt gAt
  rw [shift]
  rfl

def Away (e : Stages.Data) (x : Closed) :=
  (¬ Beta (entry e 0) x) ∧ ∀ k, ¬ Beta (entry e (k+1)) x ∧ ¬ Beta (twice e (k+1)) x

def Less (x y : Closed) (r : Cell) :=
  ∃ t, Red x t ∧ Red y t ∧ bsize t < bsize r

theorem Less.symm (d : Less x y Z) : Less y x Z :=
  let ⟨_,u,v,t⟩ := d
  ⟨_,v,u,t⟩

theorem Less.up (d : Less x y U) (t : bsize U < bsize V) : Less x y V :=
  let ⟨_,u,v,e⟩ := d
  ⟨_,u,v,Nat.lt_trans e t⟩

theorem read1 (a : Away e x) (l : Red (item c 1 x) Z) (r : Red (item e 1 y) Z) :
    Less x y Z := by
  rw [←shiftItem] at r
  let D := fun v : Closed => v = y ∨ ¬ Beta v x
  have g : Track.Ends (nextData e) D := by
    intro k
    unfold entry twice
    rw [shift]
    exact ⟨.inr (a.2 k).1,.inr (a.2 k).2⟩
  rw [←shiftItem] at l
  obtain ⟨_,_,u,v,w,t⟩ :=
    (compare2 (c := nextData c) g x Z).1 (.inl rfl) (.inl rfl) .nil l r
  rcases u with rfl|u
  · exact ⟨_,v,w,t⟩
  exact (u (w.sound.trans v.sound.symm)).elim

#print axioms read1


inductive Train (c : Stages.Data) (x : Closed) (R : Cell) : Cell → Prop where
  | endAt : Train c x R (item c 1 x ·ₗ R)
  | push {U : Cell} : Train c x R U → Train c x R (item c 1 (entry c 0) ·ₗ U)

theorem travelMore (t : Travel c 0 (entry c 0) U m V) (w : Train c x R U) :
    m = entry c 0 ∧ Train c x R V := by
  generalize e : entry (A := Empty) c 0 = y at t
  induction t with
  | refl => exact ⟨rfl,w⟩
  | more _ ih =>
    cases e
    exact ih (.push w) rfl

theorem travel (t : Travel c 0 x R m U) :
    (m = x ∧ U = R) ∨ (m = entry c 0 ∧ Train c x R U) := by
  cases t with
  | refl => exact .inl ⟨rfl,rfl⟩
  | more q => exact .inr (travelMore q .endAt)

theorem car (l : Red (item c 1 x ·ₗ U) Z) (r : Red (item e 1 y ·ₗ V) Z) :
    ∃ p q, Z = p ·ₗ q ∧ Red (item c 1 x) p ∧ Red (item e 1 y) p ∧ Red U q ∧ Red V q := by
  obtain ⟨p,q,rfl,a,b⟩ := Track.parts l
  obtain ⟨_,_,h,f,g⟩ := Track.parts r
  obtain ⟨rfl,rfl⟩ := app.inj h
  exact ⟨_,_,rfl,a,f,b,g⟩

theorem stops (u : Train c x R U) (l : Red U Z) (r : Red free Z) : False := by
  have g : Rigid (free : Cell) := by intro _ i; cases i; rfl
  cases u <;> obtain ⟨_,_,rfl,_⟩ := Track.parts l <;> cases g.eq r

theorem lastItem (u : Train c x free U) (v : Train e y free V)
    (l : Red U Z) (r : Red V Z) :
    ∃ p, Red (item c 1 x) p ∧ Red (item e 1 y) p ∧ bsize p < bsize Z := by
  induction u generalizing V Z with
  | endAt =>
    cases v with
    | endAt =>
      obtain ⟨p,q,rfl,d,h,_,_⟩ := car l r
      exact ⟨_,d,h,by rw [bsize]; omega⟩
    | push t =>
      obtain ⟨_,_,_,_,_,i,j⟩ := car l r
      exact (stops t j i).elim
  | push t ih =>
    cases v with
    | endAt =>
      obtain ⟨_,_,_,_,_,i,j⟩ := car l r
      exact (stops t i j).elim
    | push w =>
      obtain ⟨_,_,rfl,_,_,i,j⟩ := car l r
      obtain ⟨_,d,h,k⟩ := ih w i j
      exact ⟨_,d,h,by rw [bsize]; omega⟩

#print axioms lastItem


theorem starts (t : Travel c 0 (entry c 0) U m V) (w : Train c x R U) :
    Train c x R V := (travelMore t w).2

theorem pendingTail (l : Red (stage c 0 (entry c 0) (item c 1 x ·ₗ free)) Z)
    (r : Red (stage e 0 (entry e 0) (item e 1 y ·ₗ free)) Z) :
    ∃ p, Red (item c 1 x) p ∧ Red (item e 1 y) p ∧ bsize p < bsize Z := by
  obtain ⟨_,_,_,_,u,rfl,_,a⟩ := stageCases l
  obtain ⟨_,_,_,_,v,q,_,b⟩ := stageCases r
  obtain ⟨rfl,rfl⟩ := app.inj q
  obtain ⟨_,s,t,w⟩ := lastItem (starts u .endAt) (starts v .endAt) a b
  exact ⟨_,s,t,by rw [bsize]; omega⟩

theorem readView (a : Away e x) (l : View c 0 x V) (r : View e 0 y V) :
    Less x y V := by
  generalize eq : V = v at r
  cases l with
  | @visible f m p =>
    cases r with
    | @visible g n q =>
      have a1 := (app.inj (app.inj eq).2).2
      have a2 := congrArg (sub (plug x)) a1
      unfold wA at a2
      rw [cancel,cancel] at a2
      cases a2
      exact ⟨_,p,q,by simp only [bsize,wA,bsizeRen]; omega⟩
    | pending => cases eq
  | @pending b p =>
    cases r with
    | visible => cases eq
    | pending q =>
      cases lam.inj eq
      obtain ⟨_,u,v,t⟩ := pendingTail p q
      exact (read1 a u v).up (by rw [bsizeRen] at t; exact t)

theorem oppose (a : Away e x) (l : Less x (entry e 0) Z) : False :=
  let ⟨_,u,v,_⟩ := l
  a.1 (v.sound.trans u.sound.symm)

theorem trainLess (a : Away e x) (b : Away c y) (u : Train c x R U) (v : Train e y S V)
    (l : Red U Z) (r : Red V Z) : Less x y Z := by
  induction u generalizing V Z with
  | endAt =>
    cases v with
    | endAt =>
      obtain ⟨_,_,rfl,i,j,_,_⟩ := car l r
      exact (read1 a i j).up (by rw [bsize]; omega)
    | push _ =>
      obtain ⟨_,_,_,i,j,_,_⟩ := car l r
      exact (oppose a (read1 a i j)).elim
  | push _ ih =>
    cases v with
    | endAt =>
      obtain ⟨_,_,_,i,j,_,_⟩ := car l r
      exact (oppose b (read1 b j i)).elim
    | push w =>
      obtain ⟨_,_,rfl,_,_,i,j⟩ := car l r
      exact (ih w i j).up (by rw [bsize]; omega)

theorem stageLess (a : Away e x) (b : Away c y)
    (l : Red (stage c 0 x R) Z) (r : Red (stage e 0 y S) Z) : Less x y Z := by
  obtain ⟨_,_,_,_,u,rfl,i,f⟩ := stageCases l
  obtain ⟨_,_,_,_,v,q,j,g⟩ := stageCases r
  obtain ⟨rfl,rfl⟩ := app.inj q
  rcases travel u with ⟨rfl,_⟩ | ⟨rfl,s⟩ <;> rcases travel v with ⟨rfl,_⟩ | ⟨rfl,t⟩
  · exact (readView a i j).up (by rw [bsize]; omega)
  · exact (oppose a (readView a i j)).elim
  · exact (oppose b (readView b j i)).elim
  · exact (trainLess a b s t f g).up (by rw [bsize]; omega)

theorem listLess (a : Away e x) (b : Away c y) {r : Closed}
    (l : Red (Shell.L c x) r) (j : Red (Shell.L e y) r) : Drop x y r := by
  obtain ⟨_,rfl,p⟩ := Shorten.binder l
  obtain ⟨_,eq',q⟩ := Shorten.binder j
  cases lam.inj eq'
  obtain ⟨_,g,h,d⟩ := stageLess a b p q
  exact ⟨_,g,h,d⟩

#print axioms readView
#print axioms listLess

end FrontierResearch.Last

namespace FrontierResearch.Line
open T Factor Recurrence FixedTraces Shorten WeakHead Bohm
open FreshLink (o d rigO bsize bsizeSub bsizeRen Drop beforeRoot)
open Cloak (Stream streamStep Body beginStream)
open CurryRow (Chooses)
open Twin (Live Possible Clash disjoint closedRen betaSub Spine Local nextCall Every Always
  notLocal Bound eta shade shadeLive firstShape)
open Injective (box project fst)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

structure Table where
  row : {A : Type} → T A → T A → T A
  subst : ∀ {A B : Type} (b x : T A) (s : A → T B),
    sub s (row b x) = row (sub s b) (sub s x)

variable {A B : Type} {m n p q l t : T A} {f i : A} {u v : T B} {z : Table} {x y : Closed}

def layer (z : Table) (a x : T A) := o ·ₗ a ·ₗ z.row a x
def wrap (z : Table) (x : T A) := lam (layer z (var none) (ren some x))
def sel (h : Closed) (z : Table) : Closed := lam (wrap z (ren some h ·ₗ var none))
def word (h : T A) (z : Table) (x : T A) := h ·ₗ wrap z x

theorem layerSub (z : Table) (a x : T A) (s : A → T B) :
    sub s (layer z a x) = layer z (sub s a) (sub s x) := by
  simp only [layer,o,d,sub,up,z.subst]

theorem wrapSub (z : Table) (x : T A) (s : A → T B) :
    sub s (wrap z x) = wrap z (sub s x) := by
  simp only [wrap,sub,layerSub,BohmSeed.shift,up]

theorem wrapAt (z : Table) (x a : T A) : Beta (wrap z x ·ₗ a) (layer z a x) := by
  apply Beta.trans Beta.root
  rw [layerSub,cancel]
  exact .refl

theorem selAt (h : Closed) (z : Table) (x : Closed) :
    Beta (sel h z ·ₗ x) (wrap z (h ·ₗ x)) := by
  apply Beta.trans Beta.root
  rw [wrapSub,sub,cancel]
  exact .refl

theorem wrapCongr (z : Table) (d : Beta m n) : Beta (wrap z m) (wrap z n) := by
  let k := lam (wrap z (var none)) (A := A)
  have f (x : T A) : Beta (k ·ₗ x) (wrap z x) := by
    apply Beta.trans Beta.root
    rw [wrapSub]
    exact .refl
  exact (f m).symm.trans ((Beta.app .refl d).trans (f n))

#print axioms wrapCongr

def Rung (z : Table) (x : Closed) (a l : T A) :=
  ∃ b, Beta b a ∧ Red (z.row b (closedIn x)) l

inductive Paint (z : Table) (x : Closed) : {A : Type} → A → T A → T A → Prop where
  | free {A : Type} {f i : A} : i ≠ f → Paint z x f (var i) (var i)
  | lam {A : Type} {f : A} {a b : T (Option A)} :
      Paint z x (some f) a b → Paint z x f (lam a) (lam b)
  | app {A : Type} {f : A} {a b c d : T A} :
      Paint z x f a b → Paint z x f c d → Paint z x f (a ·ₗ c) (b ·ₗ d)
  | see {A : Type} {f : A} {p a l : T A} :
      Paint z x f p a → Rung z x a l → Paint z x f (var f ·ₗ p) (o ·ₗ a ·ₗ l)


theorem Rung.subst (a : Rung z x m l) (s : A → T B) :
    Rung z x (sub s m) (sub s l) := by
  obtain ⟨_,e,q⟩ := a
  refine ⟨_,betaSub s e,?_⟩
  have t := Probes.subRed s q
  rwa [z.subst,closedSub] at t

theorem Rung.rename (a : Rung z x m l) (s : A → B) :
    Rung z x (ren s m) (ren s l) := by
  rw [BohmSeed.renAsSub,BohmSeed.renAsSub]
  exact a.subst _

theorem Paint.rename (d : Paint z x f m n) {g : B} (s : A → B)
    (e : s f = g) (k : ∀ i, i ≠ f → s i ≠ g) : Paint z x g (ren s m) (ren s n) := by
  induction d generalizing B with
  | free u => exact .free (k _ u)
  | app _ _ a b => exact .app (a _ e k) (b _ e k)
  | lam _ ih =>
    refine .lam (ih (Option.map s) (by simp [e]) ?_)
    rintro (_|i) u
    · simp
    simpa using k i (by simpa using u)
  | see _ h ih =>
    cases e
    exact .see (ih _ rfl k) (h.rename _)

theorem Paint.subst (d : Paint z x f m n) {g : B} {s t : A → T B}
    (e : s f = var g) (k : ∀ i, i ≠ f → Paint z x g (s i) (t i)) :
    Paint z x g (sub s m) (sub t n) := by
  induction d generalizing B with
  | free u => exact k _ u
  | app _ _ a b => exact .app (a e k) (b e k)
  | lam _ ih =>
    refine .lam (ih (s := up s) (t := up t) (by simp [up,e,ren]) ?_)
    rintro (_|i) u
    · exact .free (by simp)
    exact (k i (by simpa using u)).rename some rfl fun _ h => by simpa using h
  | see _ h ih =>
    rw [sub,sub,e]
    exact .see (ih e k) (h.subst _)

#print axioms Paint.subst


theorem Paint.root {a b : T (Option A)} (l : Paint z x (some f) a b)
    (j : Paint z x f m n) : Paint z x f (sub (plug m) a) (sub (plug n) b) := by
  apply l.subst (s := plug m) (t := plug n) (g := f) rfl
  rintro (_|i) d
  · exact j
  exact .free (by simpa using d)

theorem Paint.pull (a : Paint z x f m n) (u : Par n t) :
    ∃ b, Par m b ∧ Paint z x f b t := by
  induction a with
  | free e =>
    cases u
    exact ⟨_,.var _,.free e⟩
  | lam _ ih =>
    cases u with
    | lam j =>
      obtain ⟨_,k,d⟩ := ih j
      exact ⟨_,.lam k,.lam d⟩
  | app a _ ih jh =>
    cases u with
    | app p q =>
      obtain ⟨_,h,e⟩ := ih p
      obtain ⟨_,k,d⟩ := jh q
      exact ⟨_,.app h k,.app e d⟩
    | root p q =>
      obtain ⟨_,h,e⟩ := ih (.lam p)
      obtain ⟨_,k,d⟩ := jh q
      cases a with
      | lam =>
        cases h with
        | lam v =>
          cases e with
          | lam w => exact ⟨_,.root v k,.root w d⟩
  | see j h ih =>
    cases u with
    | app r s =>
      cases r with
      | app o0 u =>
        cases rigO o0
        obtain ⟨_,p,q⟩ := ih u
        obtain ⟨_,e,t⟩ := h
        exact ⟨_,.app (.refl _) p,.see q ⟨_,e.trans u.sound,t.trans (.step s .refl)⟩⟩

theorem Paint.lift (a : Paint z x f m n) (u : Red n t) :
    ∃ b, Red m b ∧ Paint z x f b t := by
  induction u generalizing m with
  | refl => exact ⟨_,.refl,a⟩
  | step k _ ih =>
    obtain ⟨_,p,q⟩ := a.pull k
    obtain ⟨_,l,h⟩ := ih q
    exact ⟨_,.step p l,h⟩

theorem unD (a : Paint z x f m d) : m = d := by
  cases a with
  | lam g =>
    cases g with
    | app k j =>
      cases k
      cases j
      rfl

theorem unO (a : Paint z x f m o) : m = o := by
  cases a with
  | app k j => rw [unD k,unD j,o]

theorem unOne (a : Paint z x f m (o ·ₗ n)) : ∃ t, m = o ·ₗ t := by
  cases a with
  | app k _ => rw [unO k]; exact ⟨_,rfl⟩

#print axioms Paint.lift
#print axioms unOne



theorem Paint.local (a : Paint z x f m n) (l : Local f m) : Local f n := by
  obtain ⟨i,u,l⟩ := l
  induction l generalizing n with
  | start =>
    cases a
    exact ⟨_,u,.start⟩
  | next g ih =>
    cases a with
    | app j _ => exact (ih j).app _
    | see =>
      cases g
      exact (u rfl).elim

theorem Paint.head (a : Paint z x f m n) (h : Head m p) :
    ∃ t, Red n t ∧ Paint z x f p t := by
  induction a with
  | free | lam => cases h
  | see => cases h with | left k => cases k
  | app a j ih _ =>
    cases h with
    | left k =>
      obtain ⟨_,l,q⟩ := ih k
      exact ⟨_,Red.app l .refl,.app q j⟩
    | root =>
      cases a with
      | lam u => exact ⟨_,.step (.root (.refl _) (.refl _)) .refl,.root u j⟩

theorem Paint.trace (a : Paint z x f m n) (h : WeakHead.Path m p) :
    ∃ t, Red n t ∧ Paint z x f p t := by
  induction h generalizing n with
  | refl => exact ⟨_,.refl,a⟩
  | step k _ ih =>
    obtain ⟨_,l,g⟩ := a.head k
    obtain ⟨_,u,v⟩ := ih g
    exact ⟨_,l.trans u,v⟩


theorem fromStream {a : Body} (d : Stream a) (z : Table) (x : Closed) :
    Always (Cloak.fill (wrap z x) a) := by
  intro k
  induction k generalizing a with
  | zero => trivial
  | succ k ih =>
    obtain ⟨_,p,h⟩ := streamStep d
    exact ⟨_,_,(Probes.subRed (plug (wrap z x)) p.red).sound.trans
      (wrapAt _ _ _),ih h⟩

theorem fully (a : Paint z x f m n) (g : Every n) (b : Possible f m) : Live f m := by
  intro k
  induction k generalizing m n with
  | zero => exact .zero
  | succ k ih =>
    rcases nextCall b with ⟨_,l,j⟩|⟨_,l,j⟩
    · obtain ⟨_,u,v⟩ := a.trace l
      cases v with
      | app q _ => cases q with | free e => exact (e rfl).elim
      | see v' _ => exact .step l (ih v' (g.post u).tail j)
    obtain ⟨_,u,v⟩ := a.trace l
    exact (notLocal (g.post u) (v.local j)).elim

#print axioms fully


def Sync (z : Table) (x y : Closed) :=
  ∀ {b c l : Closed}, (¬ Beta b y) → (¬ Beta c x) →
    Red (z.row b x) l → Red (z.row c y) l → Drop x y l


theorem locked (h : Sync z x y) (a : Always x) (b : Always y)
    {k : Nat} (e : Bound x y k)
    (u : Rung z x m l) (v : Rung z y m l) (lt : bsize l ≤ k) : Every m := by
  intro d i
  let s : A → Closed := fun _ => d
  obtain ⟨_,p,t⟩ := u.subst s
  obtain ⟨_,q,g⟩ := v.subst s
  rw [closedSelf] at t g
  apply Classical.byContradiction
  intro miss
  obtain ⟨_,j,r,f⟩ := h (fun u' => miss (b.move (u'.symm.trans p)))
    (fun v' => miss (a.move (v'.symm.trans q))) t g
  rw [bsizeSub _ _ (fun _ => i)] at f
  exact Nat.not_lt_of_ge ((Nat.le_trans lt (e j r))) f

theorem meet (h : Sync z x y) (a : Always x) (b : Always y)
    {k : Nat} (e : Bound x y k) (u : Paint z x f m t) (v : Paint z y f n t)
    (lt : bsize t ≤ k) : Clash f m n := by
  induction u with
  | free j =>
    cases v
    exact .free j
  | lam _ ih =>
    cases v with
    | lam j => exact .lam (ih j lt)
  | app j _ ih jh =>
    cases v with
    | app v w =>
      rw [bsize] at lt
      exact .app (ih v (by omega)) (jh w (by omega))
    | see =>
      obtain ⟨_,rfl⟩ := unOne j
      exact .onlyR
  | see j w ih =>
    cases v with
    | app v _ =>
      obtain ⟨_,rfl⟩ := unOne v
      exact .onlyL
    | see v q =>
      simp only [bsize] at lt
      have z := locked h a b e w q (by omega)
      exact .both fun j' v' => disjoint (ih v (by omega)) (fully j z j') (fully v z v')

theorem subjoin (h : Sync z x y) (a : Always x) (b : Always y)
    (u : Paint z x f m t) (v : Paint z y f n t) (l : Live f m) (r : Live f n) :
    ∃ w, Red x w ∧ Red y w ∧ bsize w < bsize t := by
  apply Classical.byContradiction
  intro c
  have e : Bound x y (bsize t) := fun j q => Nat.le_of_not_gt fun lt => c ⟨_,j,q,lt⟩
  exact disjoint (meet h a b e u v (Nat.le_refl _)) l r

#print axioms locked
#print axioms meet
#print axioms subjoin


theorem blank (z : Table) (x : Closed) (f : B) (m : T A) (r : A → B) (u : ∀ i, r i ≠ f) :
    Paint z x f (ren r m) (ren r m) := by
  induction m generalizing B with
  | var i => exact .free (u _)
  | app _ _ a b => exact .app (a _ _ u) (b _ _ u)
  | lam _ ih =>
    refine .lam (ih _ (Option.map r) ?_)
    rintro (_|i)
    · simp
    simpa using u i

theorem closedBlank (z : Table) (x y : Closed) (f : A) : Paint z x f (closedIn y) (closedIn y) :=
  blank z x f y _ (fun i => nomatch i)

theorem atWrap (z : Table) (x : Closed) (f : A) : Paint z x f (eta f) (closedIn (wrap z x)) := by
  have e : (closedIn (wrap z x) : T A) = wrap z (closedIn x) := by
    unfold closedIn
    rw [BohmSeed.renAsSub,wrapSub,BohmSeed.renAsSub]
  rw [e,wrap,layer,closedRen]
  exact .lam (.see (.free (by simp)) ⟨_,.refl,.refl⟩)


theorem shadePaint (z : Table) (x h : Closed) : Paint z x none (shade h) (closedIn (word h z x)) :=
  .app (closedBlank _ _ _ _) (atWrap _ _ _)

theorem shadeRed {h r : Closed} (d : Chooses h) (g : Red (word h z x) r) :
    ∃ b, Live none b ∧ Paint z x none b (closedIn r : Body) := by
  obtain ⟨_,u,k⟩ := (shadePaint z x h).lift (g.map (fun v => v.rename Empty.elim))
  exact ⟨_,(shadeLive d).move u.sound,k⟩

theorem shrink {h r : Closed} (d : Chooses h) (j : Sync z x y) (a : Always x) (b : Always y)
    (l : Red (word h z x) r) (g : Red (word h z y) r) : Drop x y r := by
  obtain ⟨_,p,q⟩ := shadeRed d l
  obtain ⟨_,u,v⟩ := shadeRed d g
  obtain ⟨_,m,n,e⟩ := subjoin j a b q v p u
  rw [closedIn,bsizeRen] at e
  exact ⟨_,m,n,e⟩

#print axioms shadeLive
#print axioms shadePaint
#print axioms shrink


def ready (z : Table) (h y w : T A) :=
  fst w ·ₗ word h z y ·ₗ z.row (word h z y) y

def job (z : Table) (h l w : T A) := ready z h (l ·ₗ l ·ₗ w) w
def wait (z : Table) (h l : T A) := lam (job z (ren some h) (ren some l) (var none))
def go (z : Table) (h : T A) := lam (wait z (ren some h) (var none))
def run (z : Table) (h : T A) := go z h ·ₗ go z h

theorem readySub (z : Table) (h y w : T A) (s : A → T B) :
    sub s (ready z h y w) = ready z (sub s h) (sub s y) (sub s w) := by
  simp only [ready,fst,sub,word,wrapSub,z.subst,K,up,ren]

theorem jobSub (z : Table) (h l w : T A) (s : A → T B) :
    sub s (job z h l w) = job z (sub s h) (sub s l) (sub s w) := by
  simp only [job,readySub,sub]

theorem waitSub (z : Table) (h l : T A) (s : A → T B) :
    sub s (wait z h l) = wait z (sub s h) (sub s l) := by
  simp only [wait,sub,jobSub,BohmSeed.shift,up]

theorem goStep (z : Table) (h : T A) :
    Head (run z h) (wait z h (go z h)) := by
  have t : Head (run z h)
    (sub (plug (go z h)) (wait z (ren some h) (var none))) := .root
  rw [waitSub,cancel] at t
  exact t

theorem jobStep (z : Table) (h w : T A) :
    Head (wait z h (go z h) ·ₗ w) (ready z h (run z h ·ₗ w) w) := by
  have t : Head (wait z h (go z h) ·ₗ w)
    (sub (plug w) (job z (ren some h) (ren some (go z h)) (var none))) := .root
  rw [jobSub,cancel,cancel] at t
  exact t

theorem goPath (z : Table) (h w : T A) :
    WeakHead.Path (run z h ·ₗ w) (ready z h (run z h ·ₗ w) w) :=
  .step (.left (goStep _ _)) (.step (jobStep _ _ _) .refl)

theorem checkRun (z : Table) (h : Closed) : Cloak.Checks (run z h) := by
  intro w
  apply (goPath _ _ _).red.sound.trans
  apply (Beta.app (Beta.app (Cloak.readPacket _ _) .refl) .refl).trans
  exact (Beta.app (constApply _ _) .refl).trans (constApply _ _)

variable {h r s w : Closed}

theorem goCases (z : Table) (h s : Closed) (v : Red (run z h ·ₗ box o s) r) :
    Cloak.Early s r ∨ Red (ready z h (run z h ·ₗ box o s) (box o s)) r := by
  rcases beforeRoot (.step (goStep z h) .refl)
      (jobStep z h (box o s)) v with ⟨_,_,u,k,d⟩|u
  · exact .inl ⟨_,_,u,Cloak.switchCheck k (checkRun _ _),d.sound.symm⟩
  exact .inr u

def raw (h : Closed) (z : Table) (x : Closed) := run z h ·ₗ box o x

theorem rawHit (d : Chooses h) (z : Table) (x : Closed) :
    Beta (word h z (raw h z x)) (raw h z x) := by
  apply ((d _).symm.trans (wrapAt _ _ _)).trans
  apply Beta.symm
  exact (goPath _ _ _).red.sound.trans
    (.app (.app (Injective.fstBox _ _) .refl) .refl)

theorem deepWord (d : Chooses h) (z : Table) (x : Closed) : Always (word h z x) := by
  have v := fromStream (beginStream d) z x
  rwa [Cloak.beginFill] at v

theorem deepRaw (d : Chooses h) (z : Table) (x : Closed) : Always (raw h z x) :=
  (deepWord d _ _).move (rawHit d z x)

theorem rawFixed (d : Chooses h) (z : Table) (x : Closed) :
    Fixed (sel h z) (wrap z (raw h z x)) :=
  (selAt _ _ _).trans (wrapCongr z (rawHit d _ _))

def Exposed (h : Closed) (z : Table) (x r : Closed) :=
  ∃ u a p, r = u ·ₗ a ·ₗ p ∧ Beta u o ∧ Red (word h z (raw h z x)) a

theorem cuts (l : Red (raw h z x) r) :
    Cloak.Early x r ∨ Exposed h z x r := by
  rcases goCases z h x l with p|p
  · exact .inl p
  exact .inr (firstShape (Injective.fstBox _ _) p)

theorem mixed (d : Cloak.Early s r) (g : Exposed h z x r) : False := by
  obtain ⟨_,_,rfl,a,_⟩ := d
  obtain ⟨_,_,_,e,p,_⟩ := g
  cases (app.inj e).1
  exact Cloak.stopId a (.app p .refl)

#print axioms goCases
#print axioms rawFixed
#print axioms cuts


theorem compare (d : Chooses h) (j : Sync z (raw h z x) (raw h z y))
    (l : Red (raw h z x) r) (g : Red (raw h z y) r) :
    Beta x y ∨ Drop (raw h z x) (raw h z y) r := by
  rcases cuts l with u|u <;> rcases cuts g with v|v
  · exact .inl (Cloak.earlyOnly u v)
  · exact (mixed u v).elim
  · exact (mixed v u).elim
  obtain ⟨_,_,_,rfl,_,a⟩ := u
  obtain ⟨_,_,_,e,_,b⟩ := v
  cases (app.inj (app.inj e).1).2
  obtain ⟨_,s,t,lt⟩ := shrink d j (deepRaw d _ _) (deepRaw d _ _) a b
  exact .inr ⟨_,s,t,by simp only [bsize]; omega⟩

theorem sameLabel (d : Chooses h) (j : Sync z (raw h z x) (raw h z y)) {r : Closed}
    (l : Red (raw h z x) r) (g : Red (raw h z y) r) : Beta x y := by
  rcases compare d j l g with u|⟨_,s,t,lt⟩
  · exact u
  exact sameLabel d j s t
termination_by bsize r
decreasing_by exact lt


def supplier (h : Closed) (z : Table) : Closed :=
  lam (wrap z (ren some (run z h) ·ₗ box o (var none)))

theorem atSupplier (h : Closed) (z : Table) (x : Closed) :
    Beta (supplier h z ·ₗ x) (wrap z (raw h z x)) := by
  apply Beta.trans Beta.root
  rw [wrapSub,sub,cancel,Injective.subBox]
  exact .refl

theorem fixedAt (d : Chooses h) (z : Table) (x : Closed) :
    Fixed (sel h z) (supplier h z ·ₗ x) :=
  have q := atSupplier h z x
  (Beta.app .refl q).trans ((rawFixed d z x).trans q.symm)

theorem kernel (d : Chooses h) (j : Sync z (raw h z x) (raw h z y)) :
    Beta (supplier h z ·ₗ x) (supplier h z ·ₗ y) ↔ Beta x y := by
  refine ⟨?_,Beta.app .refl⟩
  intro v
  have e := ((atSupplier h z x).symm.trans v).trans (atSupplier h z y)
  have f := (rawHit d z x).symm.trans ((Beta.app .refl e).trans (rawHit d z y))
  obtain ⟨_,u,w⟩ := churchRosser.mp f
  exact sameLabel d j u w

theorem many (d : Chooses h) (s : ∀ x y, Sync z (raw h z x) (raw h z y)) :
    Infinite (sel h z) :=
  ⟨fun i => supplier h z ·ₗ witness i,
    fun _ => fixedAt d z _,
    fun i j l => witnessDistinct i j ((kernel d (s _ _)).mp l)⟩

#print axioms sameLabel
#print axioms fixedAt
#print axioms kernel
#print axioms many

end FrontierResearch.Line

namespace FrontierResearch.Once
open T Factor Recurrence FixedTraces Shorten WeakHead Bohm
open FreshLink (o d rigO bsize bsizeSub bsizeRen Drop hold holdSub)
open CurryRow (Chooses)
open Injective (box project fst snd)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {h z x y a b r : Closed}

def E : T A := lam (var none ·ₗ K)
def S0 : T A := lam (hold (var none ·ₗ K))
def D : T A := lam (hold (var none ·ₗ const I))

def row (z a x : T A) := FreshLink.Loom.row E S0 D (box a z) x
def paper (z a : Closed) : Stages.Data := ⟨E,S0,D,box a z⟩

theorem rowSub (z a x : T A) (s : A → T B) :
    sub s (row z a x) = row (sub s z) (sub s a) (sub s x) := by
  simp only [row,E,S0,D,FreshLink.Loom.subRow,K,I,sub,up,holdSub,Injective.subBox,const,ren,Option.map]

def table (z : Closed) : Line.Table where
  row := fun a x => row (closedIn z) a x
  subst := by
    intro A B b x s
    rw [rowSub,closedSub]

theorem literal (z a x : Closed) : (table z).row a x = Shell.L (paper z a) x := by
  change row (closedIn z) a x = _
  rw [closedSelf]
  exact FreshLink.Loom.closedRow (paper z a) x

theorem front (a z : T A) : Beta (E ·ₗ box a z) a := by
  apply Beta.trans Beta.root
  change Beta (box a z ·ₗ K) a
  apply Beta.trans Beta.root
  rw [sub,sub,cancel,cancel]
  exact (Beta.app Beta.root .refl).trans (constApply _ _)

theorem rear (p : T A) : Beta (E ·ₗ (D ·ₗ p)) (p ·ₗ const I) := by
  apply Beta.trans Beta.root
  change Beta (D ·ₗ p ·ₗ K) _
  apply (Beta.app Beta.root .refl).trans
  rw [holdSub,sub]
  exact constApply _ _

theorem reuse (p t : T A) : Beta (S0 ·ₗ p ·ₗ t) (p ·ₗ K) := by
  apply (Beta.app Beta.root .refl).trans
  rw [holdSub,sub]
  exact constApply _ _

theorem back (a z : T A) : Beta (E ·ₗ (D ·ₗ box a z)) z := by
  apply (rear _).trans
  apply Beta.trans Beta.root
  rw [sub,sub,cancel,cancel]
  exact (Beta.app (constApply _ _) .refl).trans Beta.root

theorem link (z a : T A) : Beta (row z a a) (row z a z) := by
  have p := FreshLink.Loom.pairPrint E S0 D (box a z) 0
  exact (FreshLink.Loom.rowCongr _ _ _ _ (front a z).symm).trans
    (p.trans (FreshLink.Loom.rowCongr _ _ _ _ (back a z)))

theorem first (z a : Closed) (k : Nat) :
    Beta (Stages.index (paper z a) k ·ₗ K) a := by
  induction k with
  | zero => exact Injective.fstBox _ _
  | succ k ih => exact (reuse _ _).trans ih

theorem allEntry (z a : Closed) (k : Nat) :
    Beta (Stage.entry (paper z a) k) a := by
  rw [Stage.entry,Select.indexLift,closedSelf]
  change Beta (closedIn E ·ₗ _) _
  rw [closedSelf]
  exact Beta.trans Beta.root (first z a k)

theorem later (z a : Closed) (k : Nat) :
    Beta (Stage.twice (paper z a) (k+1)) a := by
  rw [Stage.twice,Select.indexLift,closedSelf]
  change Beta (closedIn E ·ₗ (closedIn D ·ₗ _)) _
  rw [closedSelf,closedSelf]
  exact (rear _).trans ((reuse _ _).trans (first z a k))

#print axioms link
#print axioms allEntry
#print axioms later


theorem away (z : Closed) (d : ¬ Beta b x) : Last.Away (paper z b) x :=
  ⟨fun a => d ((allEntry _ _ _).symm.trans a),
    fun _ => ⟨fun a => d ((allEntry _ _ _).symm.trans a),
      fun a => d ((later _ _ _).symm.trans a)⟩⟩

theorem sync (z x y : Closed) : Line.Sync (table z) x y := by
  intro b c l h g u v
  rw [literal] at u v
  exact Last.listLess (away _ g) (away _ h) u v

theorem injection (k : Chooses h) (z x y : Closed) :
    Fixed (Line.sel h (table z)) (Line.supplier h (table z) ·ₗ x) ∧
    (Beta (Line.supplier h (table z) ·ₗ x) (Line.supplier h (table z) ·ₗ y) ↔ Beta x y) :=
  ⟨Line.fixedAt k _ _,Line.kernel k (sync _ _ _)⟩

theorem all (k : Chooses h) (z : Closed) : Infinite (Line.sel h (table z)) :=
  Line.many k (fun _ _ => sync _ _ _)

#print axioms sync
#print axioms injection
#print axioms all

end FrontierResearch.Once
```
