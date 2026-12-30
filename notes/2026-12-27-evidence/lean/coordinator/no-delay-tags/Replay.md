# Replay.lean

Historical Lean input for coordinator/no-delay-tags. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Directed.Budget

/- Can a right proof, despite arbitrarily large submitted costs, be followed
   by a finite table and then defeated by a single delayed terminal?
   The finite 5/3 template and the numerical recursion are external inputs. -/
namespace Ordinary
open FrontierResearch FrontierResearch.T FrontierResearch.Directed.Budget
set_option autoImplicit false

variable {A : Type} {x y z u v t : T A} {i j k l n m r s : Nat}

def feed (x : Closed) : Nat → Closed
  | 0 => x
  | n+1 => app (feed x n) ident

def hide (x : Closed) : Nat → Closed
  | 0 => x
  | n+1 => const (hide x n)

def delay (x : Closed) (r : Nat) := feed (hide x r) r

theorem appendI (x : Closed) (n : Nat) :
    feed x (n+1) = feed (app x ident) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun t => app t ident) ih

theorem feedRed {x y : Closed} (e : Red x y) (n : Nat) : Red (feed x n) (feed y n) := by
  induction n with
  | zero => exact e
  | succ _ a => exact a.app .refl

theorem delayRed (x : Closed) (n : Nat) : Red (delay x n) x := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    unfold delay
    rw [appendI]
    apply Red.trans _ ih
    apply feedRed
    change Red (app (lam (ren some (hide x n))) ident) (hide x n)
    exact .step (.root (.refl _) (.refl _)) (by rw [cancel]; exact .refl)

theorem one {x y : Closed} (a : Par (feed x (n+1)) y) :
    ∃ b, y = feed b n := by
  induction n generalizing y with
  | zero => exact ⟨y,rfl⟩
  | succ n ih =>
    rw [feed] at a
    change Par (app (app (feed x n) ident) ident) y at a
    cases a with
    | app e w =>
      obtain ⟨b,rfl⟩ := ih e
      have wi : Rigid ident := rigidLam (by intro _ l; cases l; rfl)
      cases wi w
      exact ⟨b,rfl⟩

theorem short {x y : Closed} (g : Rounds i (feed x n) y) (b : i < n) :
    ∃ p, y = app p ident := by
  induction i generalizing x y n with
  | zero =>
    cases g
    cases n with
    | zero => omega
    | succ n => exact ⟨_,rfl⟩
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases g with
      | more e g =>
        obtain ⟨p,rfl⟩ := one e
        exact ih g (by omega)

def Clear (p : Closed) := ∀ t, ¬ Red p (app t ident)

theorem high {p : Closed} (g : Clear p) (e : Compare i (delay p n) p) : n ≤ i := by
  obtain ⟨q,f,h⟩ := e
  apply Nat.le_of_not_gt
  intro l
  obtain ⟨t,rfl⟩ := short f l
  exact g t h


theorem row (r : Rounds i x y) (a : Par x z) :
    ∃ t, Rounds i z t ∧ Par y t := by
  induction r generalizing z with
  | done => exact ⟨_,.done,a⟩
  | more e _ ih =>
    obtain ⟨u,v,w⟩ := e.diamond a
    obtain ⟨o,g,h⟩ := ih v
    exact ⟨_,.more w g,h⟩

theorem box (r : Rounds i x y) (a : Rounds j x z) :
    ∃ t, Rounds i z t ∧ Rounds j y t := by
  induction a generalizing y with
  | done => exact ⟨_,r,.done⟩
  | more e _ ih =>
    obtain ⟨_,g,h⟩ := row r e
    obtain ⟨_,u,v⟩ := ih g
    exact ⟨_,u,.more h v⟩

def Join (i j : Nat) (x y : T A) := ∃ t, Rounds i x t ∧ Rounds j y t

theorem Join.tri (h : Join i j x y) (e : Join k l y z) : Join (i+k) (l+j) x z := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,c,d⟩ := e
  obtain ⟨_,u,v⟩ := box c b
  exact ⟨_,append a u,append d v⟩

theorem Join.go (h : Join i j x y) (e : Rounds k x z) : Join i (j+k) z y := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,u,v⟩ := box a e
  exact ⟨_,u,append b v⟩

def Zero (x : Closed) := ∀ b, Red x (lam b) → False

theorem Zero.next {x : Closed} (e : Zero x) (t : Closed) : Zero (app x t) := by
  intro b g
  obtain ⟨_,a⟩ := count g
  obtain ⟨_,_,p,_⟩ := inertApp a (fun h => e _ h)
  cases p

theorem Join.cancel {x y u v : Closed} (h : Join i j (app x y) (app u v)) (a : Zero x)
    (b : Zero u) : Join i j x u ∧ Join i j y v := by
  obtain ⟨t,l,r⟩ := h
  obtain ⟨_,_,rfl,s,t⟩ := inertApp l (fun h => a _ h)
  obtain ⟨_,_,p,w,z⟩ := inertApp r (fun h => b _ h)
  cases p
  exact ⟨⟨_,s,w⟩,⟨_,t,z⟩⟩

theorem tall {x p : Closed} (a : Join i j x p) (e : Red x (delay p n)) (c : Clear p) :
    n ≤ i := by
  obtain ⟨q,g,h⟩ := a
  exact high c ((show Compare i x p from ⟨q,g,erase h⟩).left e)

structure Item where
  x : Closed
  p : Nat
  q : Nat

structure Stage where
  constant : Closed
  quiet : Closed
  stable : Zero quiet
  list : Closed → Closed → Closed
  state : Closed → Closed → Nat → Closed
  signal : Nat → Closed
  height : Nat → Nat
  clear : Clear constant
  expose : ∀ c v n, Rounds 3 (state c v n) (app (app (app quiet c)
    (list c (state c v (n+1)))) (signal n))
  deliver : ∀ n, Red (signal n) (delay constant (height n))

namespace Stage

variable {b : Stage} {e : Item}

def field (b : Stage) (d y : Closed) := app (app (app b.quiet d) (b.list d y)) b.constant

theorem before (b : Stage) (c v : Closed) (n : Nat) :
    Beta (b.state c v n) (b.field c (b.state c v (n+1))) :=
  (erase (b.expose c v n)).sound.trans
    (.app .refl ((b.deliver n).trans (delayRed _ _)).sound)

structure Table (b : Stage) where
  ok : Nat → Closed → Prop
  arm1 : Nat → Closed → Nat
  arm2 : Nat → Closed → Nat
  d : Nat → Closed → Closed
  y : Nat → Closed → Closed
  showField : ∀ {n x}, ok n x → Join (arm1 n x) (arm2 n x) x (b.field (d n x) (y n x))
  offers : Nat → Closed → Nat → List Closed
  legal : ∀ {n x j t}, ok n x → t ∈ offers n x j → ok (n+1) t
  exactOld : ∀ {n x i j d' a u}, ok n x →
    Rounds i (b.list d' a) u →
    Rounds j (b.list (d n x) (y n x)) u →
    ∃ z, z ∈ offers n x j ∧ Rounds i a z

namespace Table
variable {w : Table b}

def cost (w : Table b) (n : Nat) (e : Item) := e.p+w.arm1 n e.x

def next (w : Table b) (n : Nat) (e : Item) : List Item :=
  (w.offers n e.x (w.arm2 n e.x+e.q+3)).map (fun z => ⟨z,w.cost n e,0⟩)

def Match (w : Table b) (c v : Closed) (n : Nat) (e : Item) :=
  w.ok n e.x ∧ Join e.p e.q (b.state c v n) e.x

variable {c v : Closed}

theorem move (h : w.Match c v n e) :
    b.height n ≤ w.cost n e ∧ ∃ f, f ∈ w.next n e ∧ w.Match c v (n+1) f := by
  have g := (h.2.tri (w.showField h.1)).go (b.expose c v n)
  have f := g.cancel ((b.stable.next _).next _) ((b.stable.next _).next _)
  have t := tall f.2 (b.deliver n) b.clear
  obtain ⟨u,l,r⟩ := (f.1.cancel (b.stable.next _) (b.stable.next _)).2
  obtain ⟨z,mem,j⟩ := w.exactOld h.1 l r
  exact ⟨t,⟨_, List.mem_map.mpr ⟨z,mem,rfl⟩, w.legal h.1 mem, _,j,.done⟩⟩

def frontier (w : Table b) (seeds : Nat → Nat → List Item) (h : Nat) : Nat → List Item
  | 0 => seeds h 0
  | n+1 => seeds h (n+1) ++ (frontier w seeds h n).flatMap (w.next n)

def limit (w : Table b) (seeds : Nat → Nat → List Item) (h : Nat) : Nat :=
  ((w.frontier seeds h h).map (w.cost h)).sum + 1

variable {seeds : Nat → Nat → List Item} {h : Nat}

theorem fresh (a : e ∈ seeds h n) : e ∈ w.frontier seeds h n := by
  cases n with
  | zero => exact a
  | succ n => exact List.mem_append_left _ a

theorem reach (a : e ∈ w.frontier seeds h n) (p : w.Match c v n e) (l : n ≤ m) :
    ∃ f, f ∈ w.frontier seeds h m ∧ w.Match c v m f := by
  induction l with
  | refl => exact ⟨_,a,p⟩
  | step _ ih =>
    obtain ⟨f,g,t⟩ := ih
    obtain ⟨_,u,v,r⟩ := move t
    exact ⟨u,List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,g,v⟩),r⟩

theorem leSum {a : List Nat} (g : n ∈ a) : n ≤ a.sum := by
  induction a with
  | nil => cases g
  | cons i l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp g with rfl|a
    · omega
    have := ih a
    omega

structure Ready (w : Table b) (seeds : Nat → Nat → List Item) : Prop where
  cover : ∀ {n e}, w.ok n e.x → ∃ h, n ≤ h ∧ e ∈ seeds h n
  beat : ∀ h, w.limit seeds h ≤ b.height h

theorem avoids (ok : Ready w seeds) {x : Closed} (p : w.ok n x)
    (a : Beta (b.state c v n) x) : False := by
  obtain ⟨_,l,r⟩ := churchRosser.mp a
  obtain ⟨i,u⟩ := count l
  obtain ⟨j,vv⟩ := count r
  let e : Item := ⟨x,i,j⟩
  obtain ⟨h,sl,start⟩ := ok.cover (e:=e) p
  obtain ⟨f,m,z⟩ := reach (w:=w) (c:=c) (v:=v) (fresh start) ⟨p,_,u,vv⟩ sl
  have bound := Nat.le_trans (ok.beat h) (move z).1
  have contradiction : w.cost h f < w.limit seeds h :=
    Nat.lt_succ_of_le (leSum (List.mem_map.mpr ⟨_,m,rfl⟩))
  exact Nat.not_lt_of_ge bound contradiction

#print axioms high
#print axioms before
#print axioms move
#print axioms avoids

end Table
end Stage

open WeakHead
namespace Tags

variable {a b d g x y z u v t : Closed}

theorem Zero.step (p : Zero x) (q : Red x y) : Zero y :=
  fun _ r => p _ (q.trans r)

theorem consumed {l : T (Option Empty)} (a : Path x (lam l)) (u : Path (app x y) t) :
    (∃ o, t = app o y ∧ Path o (lam l)) ∨ Path (sub (plug y) l) t := by
  generalize e : lam l = z at a
  induction a with
  | refl =>
    cases e
    cases u with
    | refl => exact .inl ⟨_,rfl,.refl⟩
    | step h g =>
      have eq := Head.det h .root
      rw [eq] at g
      exact .inr g
  | step h g ih =>
    cases u with
    | refl => exact .inl ⟨_,rfl, Path.step h g⟩
    | step l p =>
      have eq := Head.det l (Head.left h)
      rw [eq] at p
      exact ih p e

theorem peel {l : T (Option Empty)} (a : Path x (lam l)) (u : Red (app x y) t) :
    (∃ o p, t = app o p ∧ ¬ Zero o ∧ Red y p) ∨ Red (sub (plug y) l) t := by
  obtain ⟨w,h,r⟩ := WeakHead.factor u
  rcases consumed a h with ⟨o,rfl,b⟩|k
  · cases r with
    | app c d =>
      refine .inl ⟨_,_,rfl,?_,d⟩
      intro i
      obtain ⟨_,z,v⟩ := c.red.confluent b.red
      obtain ⟨_,q⟩ := count v
      obtain ⟨_,rfl,_⟩ := binder q
      exact i _ z
  exact .inr (k.red.trans r.red)

theorem splitDisplay (u : Red (app (app x y) z) t) (h : Zero x) :
    ∃ a b c, t = app (app a b) c ∧ Zero (app a b) ∧ Red y b := by
  obtain ⟨_,v⟩ := count u
  obtain ⟨_,_,rfl,g,_⟩ := inertApp v (fun a => h.next y _ a)
  obtain ⟨_,_,rfl,p,q⟩ := inertApp g (fun a => h _ a)
  exact ⟨_,_,_,rfl, (Zero.step h (erase p)).next _,erase q⟩

def vol {A : Type} : T A → Nat
 | var _ => 1
 | lam b => 1 + vol b
 | app t u => 1 + vol t + vol u

structure Headed (b : Stage) : Prop where
  start : ∀ c v n, ∃ p l, b.state c v n = app p v ∧ Path p (lam l) ∧
       sub (plug v) l =
         app (app (app b.quiet c) (b.list c (b.state c v (n+1)))) (b.signal n)

def Out (b : Stage) (c v : Closed) (n : Nat) (t : Closed) :=
  (∃ o p, t = app o p ∧ ¬ Zero o ∧ Red v p) ∨
    ∃ a p q, t = app (app a p) q ∧ Zero (app a p) ∧ Red (b.list c (b.state c v (n+1))) p

theorem openTag {b : Stage} (h : Headed b) {c : Closed}
    (j : Red (b.state c v n) t) : Out b c v n t := by
  obtain ⟨p,l,rfl',k,m⟩ := h.start c v n
  rw [rfl'] at j
  rcases peel k j with u|u
  · exact .inl u
  rw [m] at u
  exact .inr (splitDisplay u (b.stable.next _))

variable {S : Stage} {c : Closed} {w : Stage.Table S}
  {seeds : Nat → Nat → List Item}

structure Reading (S : Stage) where
  raw : Closed → Prop
  read : ∀ {c x y t}, Red (S.list c x) t → Red (S.list c y) t →
       (∃ h, vol h ≤ vol t ∧ Red x h ∧ Red y h) ∨ ∃ e, raw e ∧ Beta x e

structure Good (w : Stage.Table S) (r : Reading S) : Prop where
  after : ∀ {n t}, 1 < n → r.raw t → w.ok n t

variable {r : Reading S}
theorem distinctStep (a : Stage.Table.Ready w seeds) (g : Good w r) (h : Headed S)
    (l : 0 < n) (u : Red (S.state c x n) t) (v : Red (S.state c y n) t) :
    Beta x y := by
  suffices ∀ m n t, vol t < m → 0 < n → Red (S.state c x n) t → Red (S.state c y n) t →
      Beta x y from this _ _ _ (Nat.lt_succ_self _) l u v
  intro m
  induction m with
  | zero => intro n t z; omega
  | succ m ih =>
    intro n t z l u v
    rcases openTag h u with ⟨o,p,rfl,ko,hx⟩|⟨d,p,q,rfl,kd,hx⟩
    · rcases openTag h v with ⟨_,_,e,_,hy⟩|⟨_,_,_,e,k,_⟩
      · cases e
        exact hx.sound.trans hy.sound.symm
      cases e
      exact False.elim (ko k)
    rcases openTag h v with ⟨_,_,e,k,_⟩|⟨_,_,_,e,_,hy⟩
    · cases e
      exact False.elim (k kd)
    cases e
    rcases r.read hx hy with ⟨b,vb,px,py⟩|⟨_,raw,e⟩
    · simp only [vol] at z
      exact ih _ _ (by omega) (by omega) px py
    exact False.elim (Stage.Table.avoids a (g.after (by omega) raw) e)

theorem reflectPositive (a : Stage.Table.Ready w seeds) (g : Good w r) (h : Headed S)
    (l : 0 < n) (u : Beta (S.state c x n) (S.state c y n)) : Beta x y := by
  obtain ⟨_,e,f⟩ := churchRosser.mp u
  exact distinctStep a g h l e f

#print axioms reflectPositive
end Tags
end Ordinary

#eval Lean.versionString
open FrontierResearch FrontierResearch.T
#print Ordinary.Tags.Headed
#print Ordinary.Tags.Reading
#print Ordinary.Tags.Good
#check @WeakHead.factor
#check @Ordinary.Tags.peel
#check @Ordinary.Tags.openTag
#check @Ordinary.Tags.reflectPositive
#check @Ordinary.Stage.before
namespace TagReview
variable {F : Closed → Closed} {j b x y : Closed}
def Prints (F : Closed → Closed) (j : Closed) : Prop :=
  ∀ {x y}, Beta (F x) (F y) → ¬ Beta x y → Beta x (F x) ∨ Beta x j

theorem pairOnly (p : Prints F j)
    (compat : ∀ {u v}, Beta u v → Beta (F u) (F v))
    (link : Beta (F j) b)
    (e : Beta (F x) (F y)) (d : ¬ Beta x y) :
    (Beta x b ∧ Beta y j) ∨ (Beta x j ∧ Beta y b) := by
  rcases p e d with hx|hx <;>
    rcases p e.symm (fun g => d g.symm) with hy|hy
  · exact (d (hx.trans (e.trans hy.symm))).elim
  · exact .inl ⟨hx.trans (e.trans ((compat hy).trans link)),hy⟩
  · exact .inr ⟨hx,hy.trans (e.symm.trans ((compat hx).trans link))⟩
  · exact (d (hx.trans hy.symm)).elim

theorem reflectZero {S : Ordinary.Stage} {c : Closed}
    (p : Prints (S.field c) j)
    (nf : ∀ t, ¬ Beta (S.state c t 1) (S.field c (S.state c t 1)))
    (pos : ∀ u v, Beta (S.state c u 1) (S.state c v 1) → Beta u v)
    (e : Beta (S.state c x 0) (S.state c y 0)) : Beta x y := by
  have w := (S.before c x 0).symm.trans (e.trans (S.before c y 0))
  apply pos
  by_cases h : Beta (S.state c x 1) (S.state c y 1)
  · exact h
  rcases p w h with a|a
  · exact (nf x a).elim
  rcases p w.symm (fun z => h z.symm) with d|d
  · exact (nf y d).elim
  exact a.trans d.symm
#check @pairOnly
#check @reflectZero
#print axioms pairOnly
#print axioms reflectZero
end TagReview

```
