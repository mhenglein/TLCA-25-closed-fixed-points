# Products.lean

Historical Lean input for related/parent-passive. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Directed.Delay
import FrontierResearch.Bohm
/- Question. Can work done in a selector during mandatory head steps break
   the cost descent for two list lengths? Check peeling in actual syntax,
   including open versus instantiated prefixes. The simultaneous reading
   and existence of a returning finite script are separate premises. -/
namespace FrontierResearch.ListGuard
open T Factor Directed.Budget Directed.Delay
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {i j k g : Nat} {m n o p t u s v r a b c : Closed}

inductive Lits : {A : Type} → Nat → T A → Prop where
  | any {A : Type} {m : T A} : Lits 0 m
  | intro {A : Type} {k : Nat} {b : T (Option A)} :
      Lits k b → Lits (k+1) (lam b)

theorem Lits.move {x y : T A} (h : Lits k x) (q : Par x y) : Lits k y := by
  induction h with
  | any => exact .any
  | intro _ ih => cases q with | lam l => exact .intro (ih l)

theorem Lits.change {x : T A} (h : Lits k x) (f : A → T B) :
    Lits k (sub f x) := by
  induction h generalizing B with
  | any => exact .any
  | intro _ ih => exact .intro (ih (up f))

theorem Lits.along {x y : T A} (h : Lits k x) (q : Red x y) :
    Lits k y := by
  induction q with
  | refl => exact h
  | step a _ ih => exact ih (h.move a)

def Hood (k : Nat) (m : Closed) : Prop :=
  ∀ {d}, Red m (lam d) → Lits k (lam d)

theorem Hood.advance (h : Hood k m) (q : Par m n) : Hood k n :=
  fun e => h (.step q e)

theorem Hood.arg (h : Hood (k+1) m) (n : Closed) : Hood k (m ·ₗ n) := by
  intro d q
  generalize e : m ·ₗ n = x at q
  generalize w : (lam d : Closed) = y at q
  induction q generalizing m n with
  | refl => rw [←e] at w; cases w
  | step l c ih =>
    cases e
    cases l with
    | app a _ => exact ih (h.advance a) _ rfl w
    | root a _ =>
      cases h (.step (.lam a) .refl) with
      | intro f =>
        cases w
        exact (f.change _).along c

theorem overChain (h : Hood (k+g) m) : Hood k (chain g m) := by
  induction g generalizing m with
  | zero => exact h
  | succ g ih => exact ih (h.arg I)

theorem overPad (h : Lits k m) : Lits (k+g) (suspend g m) := by
  induction g with
  | zero => exact h
  | succ g ih =>
    rw [suspend]
    apply Lits.intro
    rw [BohmSeed.renAsSub]
    exact ih.change _

def pack (g : Nat) (m n a b t : Closed) :=
  chain g (suspend g m) ·ₗ n ·ₗ a ·ₗ b ·ₗ t

theorem seeTag (h : Hood 3 m) (r : normal t = true)
    (q : Red (m ·ₗ t ·ₗ s) (n ·ₗ u ·ₗ v)) : t = u := by
  generalize e : m ·ₗ t ·ₗ s = x at q
  generalize w : n ·ₗ u ·ₗ v = y at q
  induction q generalizing m s with
  | refl => rw [←e] at w; cases w; rfl
  | step l c ih =>
    cases e
    cases l with
    | app l _ =>
      cases l with
      | app a d =>
        rw [normalRigid r d] at c ih
        exact ih (h.advance a) rfl w
      | root a _ =>
        cases h (.step (.lam a) .refl) with
        | intro f =>
          cases w
          have aux : ∀ {m s : Closed}, Lits 2 m → Red (m ·ₗ s) (n ·ₗ u ·ₗ v) → False := by
            intro m s b r
            generalize e : m ·ₗ s = x at r
            generalize w : n ·ₗ u ·ₗ v = y at r
            induction r generalizing m s with
            | refl =>
              cases b
              rw [←e] at w
              cases w
            | step k a ih =>
              cases e
              cases k with
              | app l _ => exact ih (b.move l) rfl w
              | root l _ =>
                cases b with
                | intro j =>
                  cases w
                  have f := ((j.move l).change _).along a
                  cases f
          exact (aux (f.change _) c).elim

theorem noEarly (h : Lits 6 m) (r : normal t = true) (d : t ≠ u)
    (q : Red (pack g m o a b t ·ₗ s) (n ·ₗ u ·ₗ v)) : False :=
by
  have hp : Hood (6+g) (suspend g m) := fun z => (overPad h).along z
  have hq : Hood 6 (chain g (suspend g m)) := overChain hp
  have h1 : Hood 5 _ := hq.arg o
  have h2 : Hood 4 _ := h1.arg a
  exact d (seeTag (h2.arg b) r q)

/-- The extra rightmost argument can take a step in EVERY paid round. -/
theorem tickSelector (h : Tick m n) (r : Rounds i (m ·ₗ s) v)
    (miss : ∀ q, v ≠ m ·ₗ q) :
    ∃ j w, i = j+1 ∧ Red s w ∧ Rounds j (n ·ₗ w) v := by
  induction i generalizing s with
  | zero => cases r; exact (miss _ rfl).elim
  | succ k ih =>
    cases r with
    | more l f =>
      cases l with
      | root => cases h.1
      | app a b =>
        rcases h.2 _ a with rfl|rfl
        · obtain ⟨j,w,e,d,t⟩ := ih f
          exact ⟨k,w,rfl,.step b d,pad t (by omega)⟩
        · exact ⟨k,_,rfl,.step b .refl,f⟩

theorem selectorCost (g : Nat) (h : normal m = true) (d : normal n = true)
    (z : normal a = true) (w : normal b = true) (l : normal t = true)
    (q : Rounds i (pack g m n a b t ·ₗ s) v)
    (miss : ∀ p y, v ≠ p ·ₗ t ·ₗ y) :
    ∃ j e, i = j+g ∧ Red s e ∧ Rounds j (m ·ₗ n ·ₗ a ·ₗ b ·ₗ t ·ₗ e) v := by
  induction g generalizing i s with
  | zero => exact ⟨i,s,rfl,.refl,q⟩
  | succ g ih =>
    rw [pack,chain,suspend] at q
    have step := ((((tick (suspendNormal g h)).spine g).arg d).arg z).arg w
    obtain ⟨j,x,r,o,y⟩ := tickSelector (step.arg l) q (miss _)
    obtain ⟨u,e,c,k,y⟩ := ih y
    exact ⟨u,e,by omega,o.trans k,y⟩

theorem remove (h : Lits 6 m) (d : normal m = true) (z : normal n = true)
    (f : normal a = true) (w : normal b = true) (l : normal t = true)
    (e : normal u = true) (neq : t ≠ u)
    (q : Compare i (pack g m n a b t ·ₗ s) (pack g m n a b u ·ₗ v)) :
    ∃ j r, i = j+g ∧ Red s r ∧
        Compare j (m ·ₗ n ·ₗ a ·ₗ b ·ₗ t ·ₗ r) (m ·ₗ n ·ₗ a ·ₗ b ·ₗ u ·ₗ v) := by
  obtain ⟨y,h1,h2⟩ := q
  obtain ⟨j,r,eq,ad,j1⟩ := selectorCost g d z f w l h1
    (fun p y eq => noEarly h e (Ne.symm neq) (eq ▸ h2 : Red _ (p ·ₗ t ·ₗ y)))
  obtain ⟨k,h3⟩ := count h2
  obtain ⟨_,u',_,av,j2⟩ := selectorCost g d z f w e h3
    (fun p y eq => noEarly h l neq (eq ▸ erase h1 : Red _ (p ·ₗ u ·ₗ y)))
  exact ⟨j,r,eq,ad,y,j1,(Red.app .refl av).trans (erase j2)⟩

#print axioms remove

open Bohm
abbrev E := T Unit
def put (x : Closed) (r : E) := sub (fun _ => x) r

variable {x y z f : Closed} {e l l' r' h h' : E}

theorem parPut (x : Closed) (a : Par l l') : Par (put x l) (put x l') :=
  a.subst (fun _ => .refl _)
theorem redPut (x : Closed) (a : Red l l') : Red (put x l) (put x l') :=
  a.map (f:= put x) (parPut x)
theorem constant (x a : Closed) : put x (closedIn a) = a := by
  rw [put,closedSub,closedSelf]

/-- Initial free work is open in the future recursive input x. -/
def Open (x y : Closed) (i : Nat) (l h : E) :=
  ∃ e, Red l e ∧ Compare i (put x e) (put y h)

theorem Open.advance (d : Open x y i l h) (a : Par l l') (b : Par h h') :
    Open x y (i+1) l' h' := by
  obtain ⟨e,w,q⟩ := d
  obtain ⟨u,v,z⟩ := w.confluent (.step a .refl)
  exact ⟨u,z,(q.left (redPut x v)).right ⟨_,.more (parPut y b) .done,.refl⟩⟩

theorem appRounds {m n o p : T A} (a : Rounds i m n) (b : Rounds i o p) :
    Rounds i (m ·ₗ o) (n ·ₗ p) := by
  induction a generalizing o with
  | done => cases b; exact .done
  | more u _ ih =>
    cases b with
    | more l r => exact .more (.app u l) (ih r)

theorem Open.app (a : Open x y i l h) (b : Open x y i l' h') :
    Open x y i (l ·ₗ l') (h ·ₗ h') := by
  obtain ⟨u,v,_,w,t⟩ := a
  obtain ⟨s,r,_,d,e⟩ := b
  exact ⟨_,.app v r,_,appRounds w d,.app t e⟩

theorem Open.literal (a : Closed) : Open x y i (closedIn a) (closedIn a) := by
  refine ⟨_,.refl,?_⟩
  rw [constant,constant]
  exact ⟨_,pad .done (Nat.zero_le i),.refl⟩

def Stuck (m : T A) := ∀ {d}, Red m (lam d) → False

theorem Stuck.pass {m n : T A} (h : Stuck m) (q : Red m n) : Stuck n :=
  fun e => h (q.trans e)

theorem Stuck.over {m : T A} (h : Stuck m) (n : T A) : Stuck (m ·ₗ n) := by
  intro d q
  obtain ⟨_,r⟩ := count q
  obtain ⟨_,_,e,_,_⟩ := inertApp r h
  cases e

theorem Stuck.under (h : Stuck (put x l)) : Stuck l := by
  intro d q
  exact h (redPut x q)

theorem Open.take (a : Open x y i (l ·ₗ l') (h ·ₗ h'))
    (z : Stuck (put x l)) (u : Stuck (put y h)) :
    Open x y i l h ∧ Open x y i l' h' := by
  obtain ⟨s,r,_,v,w⟩ := a
  obtain ⟨_,e⟩ := count r
  obtain ⟨j,k,rfl,r1,r2⟩ := inertApp e z.under
  obtain ⟨_,_,rfl,c1,c2⟩ := inertApp v (z.pass (redPut x (erase r1)))
  obtain ⟨_,d⟩ := count w
  obtain ⟨_,_,eq,d1,d2⟩ := inertApp d u
  cases eq
  exact ⟨⟨j,erase r1,_,c1,erase d1⟩,⟨k,erase r2,_,c2,erase d2⟩⟩

theorem Open.finish (a : Open x y i (var () ·ₗ l) (var () ·ₗ h)) :
    ∃ s, Red (put x l) s ∧ Compare i (x ·ₗ s) (y ·ₗ put y h) := by
  have g : Stuck (var ()) := by
    intro b d
    have e := Rigid.eq (normalRigid (m:=var ()) rfl) d
    cases e
  obtain ⟨_,v,w⟩ := a
  obtain ⟨_,b⟩ := count v
  obtain ⟨_,_,rfl,o,r⟩ := inertApp b g
  have e := Rigid.eq (normalRigid (m:=var ()) rfl) (erase o)
  cases e
  exact ⟨_,redPut x (erase r),w⟩

/-- Store the outermost operand first. -/
def spine (n : Closed) : List E → E
  | [] => closedIn n
  | e :: l => spine n l ·ₗ e

theorem inertSpine (z : Stuck t) (x : Closed) (v : List E) :
    Stuck (put x (spine t v)) := by
  induction v with
  | nil => rw [spine,constant]; exact z
  | cons _ _ ih => exact ih.over _

def Read (B : E → E) (t : Closed) :=
  ∀ (x y : Closed) (i : Nat) (L R : List E),
    L.length = R.length →
    Open x y i (B (spine t L)) (B (spine t R)) →
    ∀ a : Closed, Open x y i (spine a L) (spine a R)

theorem direct (z : Stuck t) : Read id t := by
  intro x y i L R d a b
  induction L generalizing R with
  | nil =>
    cases R with
    | nil => exact Open.literal _
    | cons => cases d
  | cons l L ih =>
    cases R with
    | nil => cases d
    | cons h R =>
      obtain ⟨u,v⟩ := a.take (inertSpine z x L) (inertSpine z y R)
      exact (ih R (Nat.succ.inj d) u).app v

/-- Only steps with an actual command demand allow discarding B.
    All ordinary steps are synchronized, including before that demand. -/
inductive Run (B : E → E) (t a : Closed) :
    (E → E) → E → E → Nat → E → E → Prop where
  | stop {l h : E} : Run B t a id l h 0 l h
  | step {l h l' h' r s : E} {j : Nat} {C : E → E} :
      Par (C l) (C l') → Par (C h) (C h') →
      Run B t a C l' h' j r s → Run B t a C l h (j+1) r s
  | call {L R : List E} {r s : E} {j : Nat} {C : E → E} :
      (C = B ∨ C = id) → L.length = R.length →
      Run B t a id (spine a L) (spine a R) j r s →
      Run B t a C (spine t L) (spine t R) j r s

theorem Run.apply {B C : E → E} (q : Run B t a C l h j l' h')
    (z : Stuck t) (b : Read B t) (w : Open x y i (C l) (C h)) :
    Open x y (i+j) l' h' := by
  induction q generalizing i with
  | stop => exact w
  | step s f _ ih =>
    rw [←Nat.add_assoc,Nat.add_right_comm]
    exact ih (w.advance s f)
  | @call L R r s j C v e _ ih =>
    have u : Read C t := by
      rcases v with rfl|rfl
      · exact b
      · exact direct z
    exact ih (u _ _ _ _ _ e w a)

theorem result {B : E → E}
    (q : Run B t a B l h j (var () ·ₗ l') (var () ·ₗ h'))
    (z : Stuck t) (b : Read B t) (w : Open x y i (B l) (B h)) :
    ∃ s, Red (put x l') s ∧ Compare (i+j) (x ·ₗ s) (y ·ₗ put y h') :=
  (q.apply z b w).finish

#print axioms result

/- Selector states may include the old input as data. The separate x
    in the frame is filled only after the open prefix. -/
variable {sel : Closed → Closed → Prop} {B : E → E} {frame : Closed → E}

def CaseAt (sel : Closed → Closed → Prop) (B : E → E) (frame : Closed → E)
    (x y : Closed) (i : Nat) :=
  ∃ q r s, sel x q ∧ sel y r ∧ Red q s ∧
    Compare i (put x (B (frame s))) (put y (B (frame r)))

def Returns (sel : Closed → Closed → Prop) (B : E → E) (frame : Closed → E)
    (t a : Closed) (d : Nat) :=
  ∀ x y q r, sel x q → sel y r →
    ∃ l h, sel x (put x l) ∧ sel y (put y h) ∧
      Run B t a B (frame q) (frame r) d (var () ·ₗ l) (var () ·ₗ h)

theorem CaseAt.push (init : CaseAt sel B frame x y i)
    (start : ∀ q r, Red q r → Red (B (frame q)) (B (frame r)))
    (z : Stuck t) (b : Read B t) (ret : Returns sel B frame t a j) :
    ∃ q r s, sel x q ∧ sel y r ∧ Red q s ∧ Compare (i+j) (x ·ₗ s) (y ·ₗ r) := by
  obtain ⟨q,r,s,v,w,u,c⟩ := init
  obtain ⟨l,h,d,e,run⟩ := ret x y q r v w
  obtain ⟨p,f,g⟩ := result run z b (x:=x) (y:=y) (i:=i) ⟨_,start _ _ u,c⟩
  exact ⟨_,_,p,d,e,f,g⟩

theorem different {T A : Closed} {d cost : Nat}
    (h : Lits 6 m) (nd : normal m = true) (nn : normal n = true)
    (na : normal a = true) (nb : normal b = true) (nt : normal t = true)
    (nu : normal u = true) (neq : t ≠ u) (big : d + cost < g)
    (z : Stuck T) (rd : Read B T) (ret : Returns sel B frame T A d)
    (start : ∀ q r, Red q r → Red (B (frame q)) (B (frame r)))
    (wrap : ∀ q s, Rounds cost (m ·ₗ n ·ₗ a ·ₗ b ·ₗ q ·ₗ s)
      (put (pack g m n a b q) (B (frame s))))
    (cong : ∀ x y, Beta x y → ∃ l r, sel x l ∧ sel y r ∧
      Beta (put x (B (frame l))) (put y (B (frame r)))) :
    ¬ Beta (pack g m n a b t) (pack g m n a b u) := by
  intro eq
  obtain ⟨l,r,vs,ws,c⟩ := cong _ _ eq
  obtain ⟨i,p⟩ := compareIff.mp c
  have zero : ∀ j, CaseAt sel B frame (pack g m n a b t) (pack g m n a b u) j → False := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro init
      obtain ⟨q,v,s,k,f,w,cmp⟩ := init.push start z rd ret
      obtain ⟨j',s',e,ad,adv⟩ := remove h nd nn na nb nt nu neq cmp
      have pay := (adv.left (erase (wrap t s'))).right ⟨_,wrap u v,.refl⟩
      exact ih (j'+cost) (by omega) ⟨q,v,s',k,f,w.trans ad,pay⟩
  exact zero i ⟨l,r,l,vs,ws,.refl,p⟩

#print axioms different
end FrontierResearch.ListGuard


```
