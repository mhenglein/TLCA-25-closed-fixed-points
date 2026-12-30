# Single.lean

Historical Lean input for coordinator/no-delay. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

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
  key : Closed
  list : Closed → Closed → Closed
  state : Nat → Closed
  signal : Nat → Closed
  height : Nat → Nat
  clear : Clear constant
  expose : ∀ n, Rounds 2 (state n) (app (app (app quiet key)
    (list key (state (n+1)))) (signal n))
  deliver : ∀ n, Red (signal n) (delay constant (height n))

namespace Stage

variable {b : Stage} {e : Item}

def field (b : Stage) (d y : Closed) := app (app (app b.quiet d) (b.list d y)) b.constant

theorem before (b : Stage) (n : Nat) : Beta (b.state n) (b.field b.key (b.state (n+1))) :=
  (erase (b.expose n)).sound.trans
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
  exactOld : ∀ {n x i j a u}, ok n x →
    Rounds i (b.list b.key a) u →
    Rounds j (b.list (d n x) (y n x)) u →
    ∃ z, z ∈ offers n x j ∧ Rounds i a z

namespace Table
variable {w : Table b}

def cost (w : Table b) (n : Nat) (e : Item) := e.p+w.arm1 n e.x

def next (w : Table b) (n : Nat) (e : Item) : List Item :=
  (w.offers n e.x (w.arm2 n e.x+e.q+2)).map (fun z => ⟨z,w.cost n e,0⟩)

def Match (w : Table b) (n : Nat) (e : Item) :=
  w.ok n e.x ∧ Join e.p e.q (b.state n) e.x

theorem move (h : w.Match n e) :
    b.height n ≤ w.cost n e ∧ ∃ f, f ∈ w.next n e ∧ w.Match (n+1) f := by
  have g := (h.2.tri (w.showField h.1)).go (b.expose n)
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

theorem reach (a : e ∈ w.frontier seeds h n) (p : w.Match n e) (l : n ≤ m) :
    ∃ f, f ∈ w.frontier seeds h m ∧ w.Match m f := by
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
    (a : Beta (b.state n) x) : False := by
  obtain ⟨_,l,r⟩ := churchRosser.mp a
  obtain ⟨i,u⟩ := count l
  obtain ⟨j,v⟩ := count r
  let e : Item := ⟨x,i,j⟩
  obtain ⟨h,sl,start⟩ := ok.cover (e:=e) p
  obtain ⟨f,m,z⟩ := reach (w:=w) (fresh start) ⟨p,_,u,v⟩ sl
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
end Ordinary

```
