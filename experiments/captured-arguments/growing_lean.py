"""Check marked histories, leaf substitution, independent choices and both growth rates."""
print(r"""
import FrontierResearch.JoinCost.Expose
import FrontierResearch.Recurrence
import FrontierResearch.Relevant
open FrontierResearch FrontierResearch.T FrontierResearch.FastestPoint.Development
set_option autoImplicit false
namespace Families

variable {A B C D : Type}

abbrev Address := List Bool
abbrev Term := T Address

-- Free occurrences only. A binder uses its false branch.
def spot : {A : Type} → T A → Address → Option A
  | _, var x, [] => some x
  | _, app l _, false::p => spot l p
  | _, app _ r, true::p => spot r p
  | _, lam b, false::p => (spot b p).join
  | _, _, _ => none

def mark : {A B : Type} → T A → (A → Address → B) → T B
  | _, _, var x, r => var (r x [])
  | _, _, app l t, r =>
    app (mark l (fun x p => r x (false::p))) (mark t (fun x p => r x (true::p)))
  | _, _, lam b, r =>
    lam (mark b (fun x p => x.map fun y => r y (false::p)))

theorem findMark (m : T A) (f : A → Address → B) (p : Address) :
    spot (mark m f) p = (spot m p).map (fun x => f x p) := by
  induction m generalizing B p with
  | var => cases p <;> rfl
  | app _ _ l r =>
    cases p with
    | nil => rfl
    | cons b p => cases b <;> simp only [mark,spot,l,r]
  | lam m h =>
    cases p with
    | nil => rfl
    | cons b p =>
      cases b with
      | true => rfl
      | false =>
        rw [mark,spot,spot,h]
        cases h : spot m p with
        | none => rfl
        | some v => cases v <;> rfl

theorem restore (m : T A) (f : A → Address → B) (g : B → A)
    (h : ∀ p x, spot m p = some x → g (f x p) = x) :
    ren g (mark m f) = m := by
  induction m generalizing B with
  | var x => rw [mark,ren,h [] x rfl]
  | app m n l r =>
    rw [mark,ren,l _ _ (fun p x k => h (false::p) x k),
        r _ _ (fun p x k => h (true::p) x k)]
  | lam m l =>
    rw [mark,ren]
    apply congrArg lam
    apply l
    intro p x k
    cases x with
    | none => rfl
    | some y =>
      have u : spot (lam m) (false::p) = some y := by rw [spot,k]; rfl
      exact congrArg some (h _ _ u)

def tag (m : T A) : Term := mark m (fun _ p => p)
def origin (m : Term) (p : Address) := (spot m p).getD []
def Linear (m : Term) := ∀ p x, spot m p = some x → x = p

theorem linear (m : T A) : Linear (tag m) := by
  intro p x h
  rw [tag,findMark] at h
  cases e : spot m p <;> rw [e] at h
  · cases h
  · exact (Option.some.inj h).symm

theorem forget (m : Term) : ren (origin m) (tag m) = m := by
  apply restore
  intro p x h
  rw [origin,h]
  rfl

theorem readRen (m : T A) (f : A → B) (p : Address) :
    spot (ren f m) p = (spot m p).map f := by
  induction m generalizing B p with
  | var => cases p <;> rfl
  | app _ _ l r =>
    cases p with
    | nil => rfl
    | cons b p => cases b <;> simp only [ren,spot,l,r]
  | lam m h =>
    cases p with
    | nil => rfl
    | cons b p =>
      cases b with
      | true => rfl
      | false =>
        rw [ren,spot,spot,h]
        cases e : spot m p with
        | none => rfl
        | some v => cases v <;> rfl

def Edge (m n : Term) (f : Address → Address) := Par m (ren f n)

theorem triangle {m n : Term} {f : Address → Address} (h : Edge m n f) :
    ∃ l g, Linear l ∧ Edge n l g ∧ ren (f ∘ g) l = dev m := by
  obtain ⟨w,a,b⟩ := Recurrence.unrenameStep n (finish h)
  refine ⟨tag w,origin w,linear _,?_,?_⟩
  · rwa [Edge,forget]
  · change ren (fun x => f (origin w x)) (tag w) = _
    rw [←renRen,forget,←b]

theorem repaint {m n : Term} {f : Address → Address} (h : Edge m n f)
    (s : Address → T A) : Par (sub s m) (sub (s ∘ f) n) := by
  have a : Par (sub s m) (sub s (ren f n)) :=
    Par.subst h (fun _ => .refl _)
  rwa [subRen] at a

#print axioms linear
#print axioms forget
#print axioms triangle
#print axioms repaint

open FrontierResearch.Relevant (Uses)

theorem srcRen {t : T A} {f : A → B} {b : B} (h : Uses b (ren f t)) :
    ∃ a, Uses a t ∧ b = f a := by
  induction t generalizing B with
  | var a => exact ⟨_,rfl,h⟩
  | app x y l r =>
    rcases h with h|h
    · obtain ⟨a,u,v⟩ := l h
      exact ⟨a,.inl u,v⟩
    · obtain ⟨a,u,v⟩ := r h
      exact ⟨a,.inr u,v⟩
  | lam x l =>
    obtain ⟨_|a,u,v⟩ := l (b:=some b) (f:=Option.map f) h
    · cases v
    · exact ⟨a,u,Option.some.inj v⟩

theorem srcSub {t : T A} {s : A → T B} {b : B} (h : Uses b (sub s t)) :
    ∃ a, Uses a t ∧ Uses b (s a) := by
  induction t generalizing B with
  | var a => exact ⟨_,rfl,h⟩
  | app x y l r =>
    rcases h with h|h
    · obtain ⟨a,u,v⟩ := l h
      exact ⟨a,.inl u,v⟩
    · obtain ⟨a,u,v⟩ := r h
      exact ⟨a,.inr u,v⟩
  | lam x l =>
    obtain ⟨_|a,u,v⟩ := l (b:=some b) (s:=up s) h
    · cases (show some b = none from v)
    · obtain ⟨y,t,e⟩ := srcRen (f:=some) (t:=s a) v
      cases Option.some.inj e
      exact ⟨a,u,t⟩

theorem source {m n : T A} (h : Par m n) (x : A) (a : Uses x n) : Uses x m := by
  induction h with
  | var => exact a
  | app _ _ l r => exact Or.imp (l _) (r _) a
  | lam _ l => exact l _ a
  | root _ _ l r =>
    obtain ⟨_|y,t,v⟩ := srcSub a
    · exact .inr (r _ v)
    · cases (show x = y from v)
      exact .inl (l _ t)

theorem above {m n : Term} {f : Address → Address}
    (h : Edge m n f) {i : Address} (v : Uses i n) : Uses (f i) m :=
  source h _ (v.rename f)

structure Link where
  m : Term
  n : Term
  f : Address → Address
  first : Linear m
  last : Linear n
  edge : Edge m n f

theorem next (e : Link) :
    ∃ d : Link, d.m = e.n ∧ ren (e.f ∘ d.f) d.n = dev e.m := by
  obtain ⟨l,g,a,b,c⟩ := triangle e.edge
  exact ⟨⟨_,_,_,e.last,a,b⟩,rfl,c⟩

noncomputable def nxt (e : Link) := Classical.choose (next e)
theorem spec (e : Link) :
    (nxt e).m = e.n ∧ ren (e.f ∘ (nxt e).f) (nxt e).n = dev e.m :=
  Classical.choose_spec (next e)

noncomputable def rows (e : Link) : Nat → Link
  | 0 => e
  | i+1 => nxt (nxt (rows e i))

-- The label of an occupied variable is its address at each row.
structure Row (A : Type) where
  atLevel : Nat → T A
  back : Nat → A → A
  erase : ∀ i, ren (back i) (atLevel (i+1)) = dev (atLevel i)

structure Ladder where
  l : Row Address
  r : Row Address
  f : Nat → Address → Address
  g : Nat → Address → Address
  right : ∀ i, Edge (l.atLevel i) (r.atLevel i) (f i)
  left : ∀ i, Edge (r.atLevel i) (l.atLevel (i+1)) (g i)
  even : ∀ i, l.back i = f i ∘ g i
  odd : ∀ i, r.back i = g i ∘ f (i+1)

noncomputable def zig (e : Link) : Ladder where
  l := ⟨fun i => (rows e i).m,
        fun i => (rows e i).f ∘ (nxt (rows e i)).f,
        fun i => by rw [rows, (spec (nxt _)).1, (spec _).2]⟩
  r := ⟨fun i => (rows e i).n,
        fun i => (nxt (rows e i)).f ∘ (rows e (i+1)).f,
        fun i => by rw [rows,(spec (nxt _)).2,(spec _).1]⟩
  f := fun i => (rows e i).f
  g := fun i => (nxt (rows e i)).f
  right := fun i => (rows e i).edge
  left := fun i => by
    change Edge (rows e i).n (nxt (nxt (rows e i))).m (nxt (rows e i)).f
    rw [(spec (nxt _)).1,←(spec _).1]
    exact (nxt _).edge
  even := fun _ => rfl
  odd := fun _ => rfl

structure Ray (l : Row A) where
  path : Nat → A
  here : ∀ i, Uses (path i) (l.atLevel i)
  prev : ∀ i, l.back i (path (i+1)) = path i

namespace Ladder
variable (z : Ladder)

def go (x : Ray z.l) : Ray z.r where
  path i := z.g i (x.path (i+1))
  here i := above (z.left i) (x.here _)
  prev i := by
    have h := x.prev (i+1)
    rw [z.even] at h
    rw [z.odd]
    exact congrArg (z.g i) h

def back (x : Ray z.r) : Ray z.l where
  path i := z.f i (x.path i)
  here i := above (z.right i) (x.here _)
  prev i := by
    have h := x.prev i
    rw [z.odd] at h
    rw [z.even]
    exact congrArg (z.f i) h

theorem one (x : Ray z.l) (i : Nat) : (z.back (z.go x)).path i = x.path i := by
  change (z.f i ∘ z.g i) (x.path (i+1)) = _
  rw [←z.even,x.prev]

theorem two (x : Ray z.r) (i : Nat) : (z.go (z.back x)).path i = x.path i := by
  change (z.g i ∘ z.f (i+1)) (x.path (i+1)) = _
  rw [←z.odd,x.prev]

end Ladder
#print axioms above
#print axioms zig
#print axioms Ladder.one
#print axioms Ladder.two

theorem start {m n : Term} (a : Linear m) (h : Par m n) :
    ∃ e : Link, e.m = m ∧ e.n = tag n ∧ e.f = origin n :=
  ⟨⟨m,tag n,origin n,a,linear _,by rwa [Edge,forget]⟩,rfl,rfl,rfl⟩

-- Each leaf has a local field. The selected slot and a single local
-- position label each free occurrence of the result.
def weave (m : T A) (r : A → T B) : T (A × B) :=
  sub (fun a => ren (Prod.mk a) (r a)) m

theorem pairHere (m : T A) (r : A → T B) (a : A) (b : B) :
    Uses (a,b) (weave m r) ↔ Uses a m ∧ Uses b (r a) := by
  constructor
  · intro h
    obtain ⟨x,u,v⟩ := srcSub h
    obtain ⟨y,w,e⟩ := srcRen v
    cases e
    exact ⟨u,w⟩
  · rintro ⟨u,v⟩
    exact u.subst (s := fun i => ren (Prod.mk i) (r i)) (v.rename (Prod.mk _))

theorem readPair (m : T A) (r : A → T B) (s : A × B → T C) :
    sub s (weave m r) = sub (fun a => sub (fun b => s (a,b)) (r a)) m := by
  rw [weave,subSub]
  simp only [subRen]

theorem transfer (m : T A) (r : A → T B) (s : A → T C)
    (keep : ∀ i, Beta (sub (fun _ => s i) (r i)) (s i)) :
    Beta (sub (fun p => s p.1) (weave m r)) (sub s m) := by
  rw [readPair]
  exact Bohm.betaSub keep m

-- Three layers. Only the innermost fillings, not the row outputs, are fixed.
theorem leaves (u : T A) (v : T B) (r : A × B → T C) (s : A × B → T D)
    (fixing : ∀ i, Beta (sub (fun _ => s i) (r i)) (s i)) :
    Beta (sub (fun p => s p.1) (weave (weave u (fun _ => v)) r))
         (sub (fun a => sub (fun b => s (a,b)) v) u) := by
  rw [←readPair u (fun _ => v) s]
  exact transfer _ r _ fixing

namespace Row
variable (l : Row A) (r : A → Row B)
def root : Nat → A → A
  | 0 => id
  | i+1 => root i ∘ l.back i

def field (i : Nat) (a : A) := (r (l.root i a)).atLevel i
def parent (i : Nat) (p : A × B) :=
  (l.back i p.1, (r (l.root (i+1) p.1)).back i p.2)

def Quiet (r : A → Row B) :=
  ∀ a i, Factor.absHead ((r a).atLevel i) = false

def join (q : Quiet r) : Row (A × B) where
  atLevel i := weave (l.atLevel i) (l.field r i)
  back := l.parent r
  erase i := by
    have x : ∀ a, Factor.absHead (ren (Prod.mk a) (l.field r i a)) = false := by
      intro a
      have s : Factor.absHead (l.field r i a) = false := q _ _
      cases h : l.field r i a with
      | app | var => rfl
      | lam => rw [h] at s; cases s
    rw [weave,weave,renSub,JoinCost.Expose.commute x,←l.erase,subRen]
    congr 1
    funext a
    simp only [devRen,renRen,field,←Row.erase]
    rfl

theorem initial (x : Ray l) (i : Nat) : l.root i (x.path i) = x.path 0 := by
  induction i with
  | zero => rfl
  | succ i h => rw [root,Function.comp_apply,x.prev,h]

variable (q : Quiet r)

def project (y : Ray (l.join r q)) : Ray l where
  path i := (y.path i).1
  here i := ((pairHere _ _ _ _).mp (y.here i)).1
  prev i := congrArg Prod.fst (y.prev i)

def assemble (x : Ray l) (y : Ray (r (x.path 0))) : Ray (l.join r q) where
  path i := (x.path i, y.path i)
  here i := by
    apply (pairHere _ _ _ _).mpr
    refine ⟨x.here i,?_⟩
    rw [field,initial]
    exact y.here _
  prev i := by
    change l.parent r i (x.path (i+1),y.path (i+1)) = _
    simp only [parent,initial,x.prev,y.prev]

def extract (y : Ray (l.join r q)) : Ray (r ((l.project r q y).path 0)) where
  path i := (y.path i).2
  here i := by
    rw [←l.initial (l.project r q y) i]
    exact ((pairHere _ _ _ _).mp (y.here i)).2
  prev i := by
    rw [←l.initial (l.project r q y) (i+1)]
    exact congrArg Prod.snd (y.prev i)

theorem piece (y : Ray (l.join r q)) (i : Nat) :
    (l.assemble r q (l.project r q y) (l.extract r q y)).path i = y.path i := rfl

theorem onto (h : ∀ a, Nonempty (Ray (r a))) (x : Ray l) :
    ∃ y : Ray (l.join r q), (l.project r q y).path = x.path := by
  obtain ⟨w⟩ := h (x.path 0)
  exact ⟨l.assemble r q x w,rfl⟩
end Row
#print axioms start
#print axioms leaves
#print axioms Row.join
#print axioms Row.piece
#print axioms Row.onto

-- No commutation, joint fixedness of rows or compatibility in the
-- exponent is assumed. A single onto pair map gives all finite choices.
namespace Addresses

inductive Bits : Nat → Type where
  | nil : Bits 0
  | bit {n : Nat} : Bool → Bits n → Bits (n+1)

variable (p : A → A × A)
def Both := ∀ a b : A, ∃ x, p x = (a,b)
def walk : {n : Nat} → Bits n → A → A
  | _, .nil, a => a
  | _, .bit false w, a => walk w (p a).1
  | _, .bit true w, a => walk w (p a).2

theorem allLeaves (h : Both p) (n : Nat) (f : Bits n → A) :
    ∃ x, ∀ w, walk p w x = f w := by
  induction n with
  | zero => exact ⟨f .nil,fun w => by cases w; rfl⟩
  | succ n ih =>
    obtain ⟨l,a⟩ := ih (fun w => f (.bit false w))
    obtain ⟨r,b⟩ := ih (fun w => f (.bit true w))
    obtain ⟨x,c⟩ := h l r
    refine ⟨x,?_⟩
    intro w
    cases w with
    | bit k w =>
      cases k
      · rw [walk,c]; exact a _
      · rw [walk,c]; exact b _

def pick : Nat → A → A
  | 0, x => (p x).2
  | i+1, x => pick i (p x).1

theorem separate (h : Both p) (n : Nat) (f : Nat → A) :
    ∃ x, ∀ i < n, pick p i x = f i := by
  induction n generalizing f with
  | zero => exact ⟨f 0,fun _ a => False.elim (Nat.not_lt_zero _ a)⟩
  | succ n ih =>
    obtain ⟨a,u⟩ := ih (fun i => f (i+1))
    obtain ⟨x,k⟩ := h a (f 0)
    refine ⟨x,?_⟩
    rintro (_|i) hi
    · rw [pick,k]
    · rw [pick,k]; exact u _ (Nat.lt_of_succ_lt_succ hi)

theorem simultaneous (h : Both p) (n : Nat) (f : ∀ k, Bits k → A) :
    ∃ x, ∀ k < n, ∀ w : Bits k, walk p w (pick p k x) = f k w := by
  have u := fun k => allLeaves p h k (f k)
  obtain ⟨x,b⟩ := separate p h n (fun i => Classical.choose (u i))
  refine ⟨x,fun i l w => ?_⟩
  rw [b _ l]
  exact Classical.choose_spec (u i) w

-- Equality on the thin test functions only. The inner evaluation can be arbitrary.
theorem identical (e : (A → B) → C) (E : C → C)
    (ok : (A → B) → Prop)
    (l : ∀ f, ok f → ok (fun a => f (p a).1) ∧ e (fun a => f (p a).1) = e f)
    (r : ∀ f, ok f → ok (fun a => f (p a).2) ∧ e (fun a => f (p a).2) = E (e f))
    (f : A → B) (hf : ok f) (i : Nat) :
    ok (fun a => f (pick p i a)) ∧ e (fun a => f (pick p i a)) = E (e f) := by
  induction i with
  | zero => exact r f hf
  | succ i h =>
    have a := l _ h.1
    exact ⟨a.1,a.2.trans h.2⟩
end Addresses
#print axioms Addresses.simultaneous
#print axioms Addresses.identical
namespace Burst
local infixl:70 " ·ₗ " => T.app

def dd : T A := lam (var none ·ₗ var none)
def q (x y : T A) := dd ·ₗ dd ·ₗ x ·ₗ y
def fan (x : T A) : Nat → T A
  | 0 => x
  | n+1 => q (fan x n) (fan x n)
def tree (n : Nat) : T A := lam (fan (var none) n)
def square (f : T A) : T A :=
  lam (ren some f ·ₗ (ren some f ·ₗ var none))
def i : T A := lam (var none)
def z0 : T (Option A) := var none
def z1 : T (Option (Option A)) := var (some none)
def z2 : T (Option (Option (Option A))) := var (some (some none))
def z3 : T (Option (Option (Option (Option A)))) := var (some (some (some none)))
def driver : T A := lam (lam (lam (lam
  (q (z2 ·ₗ z1) (z0 ·ₗ z3 ·ₗ z3 ·ₗ square z2 ·ₗ z1 ·ₗ z0)))))
def run (x : T A) (n : Nat) := i ·ₗ driver ·ₗ driver ·ₗ tree n ·ₗ x ·ₗ i

theorem sQ (x y : T A) (s : A → T B) :
    sub s (q x y) = q (sub s x) (sub s y) := rfl
theorem dQ (x y : T A) : dev (q x y) = q (dev x) (dev y) := rfl
theorem rQ (x y : T A) (s : A → B) :
    ren s (q x y) = q (ren s x) (ren s y) := rfl

theorem sf (x : T A) (n : Nat) (s : A → T B) :
    sub s (fan x n) = fan (sub s x) n := by
  induction n with
  | zero => rfl
  | succ n h => rw [fan,fan,sQ,h]

theorem rf (x : T A) (n : Nat) (s : A → B) :
    ren s (fan x n) = fan (ren s x) n := by
  induction n with
  | zero => rfl
  | succ n h => rw [fan,fan,rQ,h]

theorem df (x : T A) (n : Nat) : dev (fan x n) = fan (dev x) n := by
  induction n with
  | zero => rfl
  | succ n h => rw [fan,fan,dQ,h]

theorem extend (x : T A) (n m : Nat) : fan (fan x n) m = fan x (n+m) := by
  induction m with
  | zero => rfl
  | succ m h => rw [fan,h,Nat.add_succ,fan]

theorem rt (s : A → B) (n : Nat) : ren s (tree n) = tree n := by
  rw [tree,ren,rf]; rfl
theorem st (s : A → T B) (n : Nat) : sub s (tree n) = tree n := by
  rw [tree,sub,sf]; rfl
theorem dt (n : Nat) : dev (tree n : T A) = tree n := by
  rw [tree,dev,df]; rfl
theorem act (x : T A) (n : Nat) : dev (tree n ·ₗ x) = fan (dev x) n := by
  rw [tree,dev,df,sf]; rfl

theorem dtwo (n : Nat) :
    dev (square (tree n) : T A) = tree (n+n) := by
  rw [square,dev,rt,act,act,extend]; rfl

def pre (x : T A) (n : Nat) : T A :=
  lam (lam (q (tree n ·ₗ z1)
     (z0 ·ₗ driver ·ₗ driver ·ₗ square (tree n) ·ₗ z1 ·ₗ z0))) ·ₗ x ·ₗ i

def last (x : T A) (n : Nat) : T A :=
  lam (q (fan (ren some x) n)
    (z0 ·ₗ driver ·ₗ driver ·ₗ tree (n+n) ·ₗ ren some x ·ₗ z0)) ·ₗ i

theorem three (x : A) (n : Nat) :
    dev (dev (dev (run (var x) n))) = pre (var x) n := by
  let body : T (Option A) := lam (lam (q (z2 ·ₗ z1)
    (z0 ·ₗ driver ·ₗ driver ·ₗ square z2 ·ₗ z1 ·ₗ z0)))
  change dev (lam body ·ₗ dev (dev (tree n)) ·ₗ var x ·ₗ i) = _
  rw [dt,dt,dev,dev,dev]
  dsimp only [pre,square,body,sub,dev,q,z0,z1,z2,ren,up,plug]
  simp only [dt,rt]
  rfl
  all_goals intro a h; cases h

theorem four (x : A) (n : Nat) : dev (pre (var x) n) = last (var x) n := by
  rw [pre,dev,dev,dev,dev,dQ,act]
  simp only [dev,dtwo,sQ,sub,sf,st]
  rfl
  all_goals intro a h; cases h

theorem five (x : A) (n : Nat) :
    dev (dev (dev (dev (dev (run (var x) n))))) =
      q (fan (var x) n) (run (var x) (n+n)) := by
  rw [three,four,last,dev,dQ,df,sQ]
  simp only [dev,dt,sub,sf,st]
  rfl

def slowHalf : T A := lam (lam (lam (q z1
  (q (z0 ·ₗ z2 ·ₗ z2 ·ₗ z1 ·ₗ z0) (z0 ·ₗ z2 ·ₗ z2 ·ₗ z1 ·ₗ z0)))))
def slow (x : T A) := i ·ₗ slowHalf ·ₗ slowHalf ·ₗ x ·ₗ i

set_option maxHeartbeats 1200000 in
theorem slowTurn (x : A) :
    dev (dev (dev (dev (slow (var x))))) =
      q (var x) (q (slow (var x)) (slow (var x))) := by rfl
end Burst
#print axioms Burst.dtwo
#print axioms Burst.five
#print axioms Burst.slowTurn
end Families
""")
