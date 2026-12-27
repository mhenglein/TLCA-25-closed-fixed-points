# replay.lean

Historical Lean input for coordinator/pattern. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.WeakHead
open FrontierResearch
namespace D26
inductive P : Type → Type 1 where
  | var {A} : A → P A
  | app {A} : P A → P A → P A
  | lam {A} : P (Option A) → P A
  | hole {A} : T A → T A → P A
open P
variable {A B : Type}

def get {A : Type} (b : Bool) : P A → T A
  | .var x => .var x
  | .app u v => .app (get b u) (get b v)
  | .lam u => .lam (get b u)
  | .hole u v => if b then u else v

def inert {A : Type} (e : A) : P A → T A
  | .var x => .var x
  | .app u v => .app (inert e u) (inert e v)
  | .lam u => .lam (inert (some e) u)
  | .hole _ _ => .var e

def move {A B : Type} (f : A → B) : P A → P B
  | .var x => .var (f x)
  | .app u v => .app (move f u) (move f v)
  | .lam u => .lam (move (Option.map f) u)
  | .hole x y => .hole (ren f x) (ren f y)

def liftP (s : A → P B) : Option A → P (Option B)
  | none => .var none
  | some a => move some (s a)

def fill {A B : Type} (s : A → P B) : P A → P B
  | .var x => s x
  | .app u v => .app (fill s u) (fill s v)
  | .lam u => .lam (fill (liftP s) u)
  | .hole x y => .hole (sub (fun a => get true (s a)) x) (sub (fun a => get false (s a)) y)

theorem readMove (b : Bool) (f : A → B) (p : P A) :
    get b (move f p) = ren f (get b p) := by
  induction p generalizing B with
  | var => rfl
  | app _ _ l r => simp only [get,move,ren,l,r]
  | lam _ ih => simp only [get,move,ren,ih]
  | hole => cases b <;> rfl

theorem inertMove (e : A) (f : A → B) (p : P A) :
    inert (f e) (move f p) = ren f (inert e p) := by
  induction p generalizing B with
  | var => rfl
  | app _ _ l r => simp only [inert,move,ren,l,r]
  | lam _ ih => exact congrArg T.lam (ih (some e) (Option.map f))
  | hole => rfl

theorem readFill (b : Bool) (s : A → P B) (p : P A) :
    get b (fill s p) = sub (fun a => get b (s a)) (get b p) := by
  induction p generalizing B with
  | var => rfl
  | app _ _ l r => simp only [get,fill,sub,l,r]
  | lam _ ih =>
    rw [fill,get,get,sub,ih]
    congr 2
    funext a
    cases a with
    | none => rfl
    | some => exact readMove b some _
  | hole => cases b <;> rfl

theorem inertFill (e : A) (f : B) (s : A → P B) (ok : s e = .var f) (p : P A) :
    inert f (fill s p) = sub (fun a => inert f (s a)) (inert e p) := by
  induction p generalizing B with
  | var => rfl
  | app _ _ l r => simp only [inert,fill,sub,l _ _ _ ok,r _ _ _ ok]
  | lam _ ih =>
    rw [fill,inert,inert,sub,ih (some e) (some f) (liftP s) (by rw [liftP,ok]; rfl)]
    congr 2
    funext a
    cases a with
    | none => rfl
    | some => exact inertMove f some _
  | hole => simp only [fill,inert,sub,ok]

def put (v : P A) : Option A → P A
  | none => v
  | some x => .var x

theorem both (u : P (Option A)) (v : P A) (e : A) :
    (∀ b, get b (fill (put v) u) = sub (plug (get b v)) (get b u)) ∧
    inert e (fill (put v) u) = sub (plug (inert e v)) (inert (some e) u) := by
  constructor
  · intro b
    rw [readFill]
    congr 1
    funext x
    cases x <;> rfl
  · rw [inertFill (some e) e (put v) rfl]
    congr 1
    funext x
    cases x <;> rfl

theorem boundary (u : T (Option A)) (v : T A) (p : P A) (e : A) :
    ∃ q : P A, get true q = sub (plug (get true p)) u ∧
      get false q = get false (.app (.hole (.lam u) v) p) ∧ inert e q = .var e :=
  ⟨.hole (sub (plug (get true p)) u) (.app v (get false p)), rfl, rfl, rfl⟩
#print axioms D26.both
#print axioms D26.boundary
end D26
open FrontierResearch FrontierResearch.T
namespace Replay26
-- e is a free variable reserved for a hole. Last argument is the union.
inductive Union : {A : Type} → A → T A → T A → T A → Prop where
  | left {A : Type} (e : A) (y) : Union e (var e) y (var e)
  | right {A : Type} (e : A) (x) : Union e x (var e) (var e)
  | shrink {A : Type} (e : A) (a b) :
      Union e (app (var e) a) (app (var e) b) (var e)
  | atom {A : Type} (e z : A) : Union e (var z) (var z) (var z)
  | ap {A : Type} {e : A} {a b c u v w} :
      Union e a b c → Union e u v w → Union e (app a u) (app b v) (app c w)
  | abs {A : Type} {e : A} {a b c} :
      Union (some e) a b c → Union e (lam a) (lam b) (lam c)

variable {A B : Type} {x y z : T A} {e : A}

theorem shift (h : Union e x y z) (f : A → B) :
    Union (f e) (ren f x) (ren f y) (ren f z) := by
  induction h generalizing B with
  | left => exact .left _ _
  | right => exact .right _ _
  | shrink => exact .shrink _ _ _
  | atom => exact .atom _ _
  | ap _ _ l r => exact .ap (l _) (r _)
  | abs _ ih => exact .abs (ih (Option.map f))

theorem replace (h : Union e x y z) (d : B) (f g k : A → T B)
    (hf : f e = var d) (hg : g e = var d) (hk : k e = var d)
    (hs : ∀ a, Union d (f a) (g a) (k a)) :
    Union d (sub f x) (sub g y) (sub k z) := by
  induction h generalizing B with
  | left => rw [sub,sub,hf,hk]; exact .left _ _
  | right => rw [sub,sub,hg,hk]; exact .right _ _
  | shrink =>
    simp only [sub,hf,hg,hk]
    exact .shrink _ _ _
  | atom => exact hs _
  | ap _ _ l r => exact .ap (l d f g k hf hg hk hs) (r d f g k hf hg hk hs)
  | abs _ ih =>
    apply Union.abs
    apply ih (some d) (up f) (up g) (up k)
    · rw [up,hf]; rfl
    · rw [up,hg]; rfl
    · rw [up,hk]; rfl
    · intro a
      cases a with
      | none => exact .atom _ _
      | some a => exact shift (hs a) some

theorem contract {a b c : T (Option A)} (body : Union (some e) a b c)
    (arg : Union e x y z) :
    Union e (sub (plug x) a) (sub (plug y) b) (sub (plug z) c) := by
  apply replace body e _ _ _ rfl rfl rfl
  intro i
  cases i with
  | none => exact arg
  | some => exact .atom _ _

inductive St (e : A) : List (T A) → List (T A) → List (T A) → Prop where
  | nil : St e [] [] []
  | cons {x y z xs ys zs} : Union e x y z → St e xs ys zs →
      St e (x::xs) (y::ys) (z::zs)

def bump : List (T A) → Nat
 | [] => 1
 | _::_ => 0

inductive Run : T A → List (T A) → Nat → Nat → Prop where
  | done {x xs} : Run x xs 0 0
  | push {x a xs n r} : Run x (a::xs) n r → Run (app x a) xs (n+1) r
  | pop {b a xs n r} : Run (sub (plug a) b) xs n r →
      Run (lam b) (a::xs) (n+1) (r + bump xs)

theorem noSteps {xs : List (T A)} {k : Nat} (h : Run x xs 0 k) : k = 0 := by
  cases h
  rfl

theorem replay {xs ys zs : List (T A)} {n r s : Nat}
    (h : Union e x y z) (hs : St e xs ys zs)
    (l : Run x xs (n+1) r) (q : Run y ys (n+1) s) :
    ∃ k, Run z zs n k ∧ r ≤ k+1 := by
  induction n generalizing x y z xs ys zs r s with
  | zero =>
    refine ⟨0,.done,?_⟩
    cases l with
    | push p => cases p; decide
    | pop p => rw [noSteps p, Nat.zero_add]; unfold bump; split <;> decide
  | succ n ih =>
    cases h with
    | left => cases l
    | right => cases q
    | atom => cases l
    | shrink => cases l with | push p => cases p
    | ap f a =>
      cases l with | push p =>
        cases q with | push t =>
          obtain ⟨k,w,hk⟩ := ih f (.cons a hs) p t
          exact ⟨k,.push w,hk⟩
    | abs f =>
      cases hs with
      | nil => cases l
      | cons a rest =>
        cases l with | pop p =>
          cases q with | pop t =>
            obtain ⟨k,w,hk⟩ := ih (contract f a) rest p t
            refine ⟨_,.pop w,?_⟩
            cases rest <;> simp only [bump] <;> omega
#print axioms replay
end Replay26
namespace Replay26
variable {A : Type} {x y z : T A} {e : A}

theorem trivialUnion (e : A) (x : T A) : Union e x x x := by
  induction x with
  | var => exact .atom _ _
  | app _ _ l r => exact .ap (l _) (r _)
  | lam _ ih => exact .abs (ih _)

theorem charge {xs : List (T A)} {n r : Nat} (h : Run x xs n r) : r ≤ n := by
  induction h with
  | done => exact Nat.le_refl _
  | push _ ih => omega
  | pop _ ih => unfold bump; split <;> omega

theorem takeSteps {xs : List (T A)} {n r : Nat} (h : Run x xs n r)
    (m : Nat) (bound : m ≤ n) : ∃ t, Run x xs m t := by
  induction h generalizing m with
  | done => cases bound; exact ⟨_,.done⟩
  | push _ ih =>
    cases m with
    | zero => exact ⟨_,.done⟩
    | succ m =>
      obtain ⟨t,p⟩ := ih m (by omega)
      exact ⟨_,.push p⟩
  | pop _ ih =>
    cases m with
    | zero => exact ⟨_,.done⟩
    | succ m =>
      obtain ⟨t,p⟩ := ih m (by omega)
      exact ⟨_,.pop p⟩

def Active (x : T A) := ∀ k : Nat, ∃ n r, Run x [] n r ∧ k ≤ r

theorem unionActive (h : Union e x y z) (l : Active x) (q : Active y) : Active z := by
  intro k
  obtain ⟨n,r,p,hr⟩ := l (k+1)
  have hn := charge p
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨m,s,t,hs⟩ := q (n+1)
    obtain ⟨j,u⟩ := takeSteps t (n+1) (Nat.le_trans hs (charge t))
    obtain ⟨b,v,hb⟩ := replay h .nil p u
    exact ⟨n,b,v,by omega⟩
#print axioms unionActive
end Replay26

namespace Check26
open D26 Replay26
variable {A : Type}

theorem merge (p q : P A) (e : A) (eq : get true p = get true q) :
    ∃ r : P A, get true r = get false p ∧ get false r = get false q ∧
      Union e (inert e p) (inert e q) (inert e r) := by
  induction p with
  | hole x y =>
    exact ⟨.hole y (get false q),rfl,rfl,.left _ _⟩
  | var x =>
    cases q with
    | hole z w => exact ⟨.hole (.var x) w,rfl,rfl,.right _ _⟩
    | var y =>
      simp only [D26.get,T.var.injEq] at eq
      subst y
      exact ⟨.var x,rfl,rfl,.atom _ _⟩
    | app => cases eq
    | lam => cases eq
  | app a b l r =>
    cases q with
    | hole x y => exact ⟨.hole (get false (.app a b)) y,rfl,rfl,.right _ _⟩
    | var => cases eq
    | lam => cases eq
    | app c d =>
      simp only [D26.get,T.app.injEq] at eq
      obtain ⟨f,hf,kf,uf⟩ := l c e eq.1
      obtain ⟨g,hg,kg,ug⟩ := r d e eq.2
      exact ⟨.app f g,by simp only [D26.get,hf,hg],by simp only [D26.get,kf,kg],.ap uf ug⟩
  | lam a ih =>
    cases q with
    | hole x y => exact ⟨.hole (get false (.lam a)) y,rfl,rfl,.right _ _⟩
    | var => cases eq
    | app => cases eq
    | lam b =>
      simp only [D26.get,T.lam.injEq] at eq
      obtain ⟨f,hf,kf,uf⟩ := ih b (some e) eq
      exact ⟨.lam f,congrArg T.lam hf,congrArg T.lam kf,.abs uf⟩

theorem step (p : P A) (e : A) (out : T A) (h : Par (get true p) out) :
    ∃ (q : P A) (i : T A), get true q = out ∧ Par (get false p) (get false q) ∧
      Union e (inert e p) (inert e p) i ∧ Par i (inert e q) := by
  induction p with
  | hole x y => exact ⟨.hole out y, .var e,rfl,.refl _,.atom _ _,.refl _⟩
  | var x =>
    cases h
    exact ⟨.var x,.var x,rfl,.refl _,.atom _ _,.refl _⟩
  | lam b ih =>
    cases h with
    | lam hb =>
      obtain ⟨q,i,hq,pr,u,pi⟩ := ih (some e) _ hb
      exact ⟨.lam q,.lam i,congrArg T.lam hq,.lam pr,.abs u,.lam pi⟩
  | app a b l r =>
    rw [D26.get] at h
    generalize ha : get true a = fn at h
    cases h with
    | app hf hb =>
      rw [← ha] at hf
      obtain ⟨f,i,hf,pr,u,pi⟩ := l e _ hf
      obtain ⟨g,j,hg,ps,v,pj⟩ := r e _ hb
      exact ⟨.app f g,.app i j,congr (congrArg T.app hf) hg,.app pr ps,.ap u v,.app pi pj⟩
    | @root _ _ u _ w hf hb =>
      cases a with
      | var => cases ha
      | app => cases ha
      | hole x y =>
        exact ⟨.hole (sub (plug w) u) (.app y (get false b)), .var e,rfl,.refl _,.shrink _ _ _,.refl _⟩
      | lam a =>
        simp only [D26.get,T.lam.injEq] at ha
        rw [← ha] at hf
        obtain ⟨f,i,hf',pr,u,pi⟩ := l e _ (.lam hf)
        obtain ⟨g,j,hg,ps,v,pj⟩ := r e _ hb
        simp only [inert] at u
        cases u with
        | abs u' =>
          obtain ⟨f',rfl⟩ : ∃ w, f = P.lam w := by
            cases f with
            | lam x => exact ⟨_,rfl⟩
            | hole => simp only [inert] at pi; cases pi
            | var => cases hf'
            | app => cases hf'
          simp only [D26.get,T.lam.injEq] at hf'
          rw [← hf',← hg]
          simp only [D26.get] at pr
          simp only [inert] at pi
          cases pr with
          | lam pr' =>
            cases pi with
            | lam pi' =>
              refine ⟨fill (put g) f', _,(both f' g e).1 true,?_,.ap (.abs u') v,?_⟩
              · rw [(both f' g e).1 false]
                exact .root pr' ps
              · rw [(both f' g e).2]
                exact .root pi' pj
#print axioms merge
#print axioms step
end Check26
namespace Check26
open D26 Replay26
variable {A : Type}
def Stable (A : Type) := ∀ a b : T A, Par a b → Active a → Active b

theorem travel (st : Stable A) {x y : T A} (red : Red x y) (p : P A) (e : A)
    (eq : get true p = x) (live : Active (inert e p)) :
    ∃ r : P A, get true r = y ∧ Red (get false p) (get false r) ∧ Active (inert e r) := by
  induction red generalizing p with
  | refl => exact ⟨p,eq,.refl,live⟩
  | step h _ ih =>
    rw [← eq] at h
    obtain ⟨q,i,hq,pr,u,pi⟩ := step p e _ h
    have act := st _ _ pi (unionActive u live live)
    obtain ⟨r,er,a,b⟩ := ih q hq act
    exact ⟨r,er,.step pr a,b⟩

theorem coincidence (st : Stable A) (p q : P A) (e : A)
    (a : Active (inert e p)) (b : Active (inert e q))
    (eq : Beta (get true p) (get true q)) :
    ∃ r : P A, Red (get false p) (get true r) ∧
        Red (get false q) (get false r) ∧ Active (inert e r) := by
  obtain ⟨_,l,t⟩ := churchRosser.mp eq
  obtain ⟨u,eu,ru,au⟩ := travel st l p e rfl a
  obtain ⟨v,ev,rv,av⟩ := travel st t q e rfl b
  obtain ⟨r,hr,kr,h⟩ := merge u v e (eu.trans ev.symm)
  exact ⟨r,hr.symm ▸ ru,kr.symm ▸ rv,unionActive h au av⟩
#print axioms coincidence
#check coincidence
end Check26

namespace Check26
open D26 Replay26 FrontierResearch.WeakHead
variable {A : Type} {x y z : T A} {xs : List (T A)}

def hits (x : T A) (xs : List (T A)) (k : Nat) :=
  ∃ n r, Run x xs n r ∧ k ≤ r

theorem unpush {k : Nat} : hits (app x y) xs k ↔ hits x (y::xs) k := by
  constructor
  · rintro ⟨_,_,p,r⟩
    cases p with
    | done => exact ⟨_,_,.done,r⟩
    | push p => exact ⟨_,_,p,r⟩
  · rintro ⟨_,_,p,r⟩
    exact ⟨_,_,.push p,r⟩

theorem backward (h : Head x y) (k : Nat) (p : hits y xs k) : hits x xs k := by
  induction h generalizing xs with
  | root =>
    obtain ⟨_,_,w,v⟩ := p
    exact ⟨_,_,.push (.pop w),by omega⟩
  | left _ ih => exact unpush.mpr (ih (unpush.mp p))

theorem forward (h : Head x y) (k : Nat) (p : hits x xs (k+1)) : hits y xs k := by
  induction h generalizing xs with
  | root =>
    obtain ⟨_,_,w,v⟩ := unpush.mp p
    cases w with
    | done => omega
    | pop u =>
      refine ⟨_,_,u,?_⟩
      unfold bump at v
      split at v <;> omega
  | left _ ih => exact unpush.mpr (ih (unpush.mp p))

theorem onward (p : Path x y) (a : Active x) : Active y := by
  induction p with
  | refl => exact a
  | step h _ ih => exact ih (fun k => forward h k (a (k+1)))

def pile (x : T A) : List (T A) → T A
  | [] => x
  | h::t => pile (app x h) t

theorem stack (p : Red x y) (l : List (T A)) : Red (pile x l) (pile y l) := by
  induction l generalizing x y with
  | nil => exact p
  | cons _ _ ih => exact ih (p.app .refl)

def Opens (x : T A) := ∃ b, Red x (lam b)

theorem opened {n r : Nat} (p : Run x xs n r) (pos : 0 < r)
    (l : List (T A)) (a : T A) (he : xs = l ++ [a]) : Opens (pile x l) := by
  induction p generalizing l with
  | done => omega
  | push _ ih => exact ih pos (_::l) (by rw [he]; rfl)
  | pop w ih =>
    cases l with
    | nil => exact ⟨_,.refl⟩
    | cons h t =>
      simp only [List.cons_append,List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      rw [he] at pos
      have emptyFee : Replay26.bump (t ++ [a]) = 0 := by cases t <;> rfl
      rw [emptyFee] at pos
      obtain ⟨b,hb⟩ := ih pos t he
      exact ⟨b,(stack (.step (.root (.refl _) (.refl _)) .refl) t).trans hb⟩

def Good (x : T A) := ∀ y, Red x y → ∃ f a, y = app f a ∧ Opens f

theorem belowLam {b : T (Option A)} (p : Red (lam b) x) : ∃ t, x = lam t := by
  obtain ⟨_,q,s⟩ := factor p
  cases q with
  | refl => cases s; exact ⟨_,rfl⟩
  | step h _ => cases h

theorem good (act : Active x) : Good x := by
  intro y h
  obtain ⟨_,p,b⟩ := factor h
  have t := onward p act
  cases b with
  | var =>
    obtain ⟨_,_,w,v⟩ := t 1
    cases w; omega
  | lam =>
    obtain ⟨_,_,w,v⟩ := t 1
    cases w; omega
  | app l _ =>
    obtain ⟨_,_,w,v⟩ := unpush.mp (show hits _ [] 1 from t 1)
    obtain ⟨_,o⟩ := opened w v [] _ rfl
    obtain ⟨_,r,s⟩ := l.red.confluent o
    obtain ⟨_,rfl⟩ := belowLam s
    exact ⟨_,_,rfl,_,r⟩

theorem alive (g : Good x) : Active x := by
  intro k
  induction k generalizing x with
  | zero => exact ⟨_,_,.done,by decide⟩
  | succ k ih =>
    obtain ⟨f,a,rfl,b,r⟩ := g x .refl
    obtain ⟨_,p,t⟩ := factor r
    cases t with
    | lam =>
      have tail : Red (app f a) _ :=
        (p.red.app (Red.refl (m:=a))).trans (.step (.root (.refl _) (.refl _)) .refl)
      obtain ⟨_,_,w,v⟩ := ih (fun y z => g y (tail.trans z))
      apply unpush.mpr
      have back {u v : T A} (q : Path u v) (h : hits v [a] (k+1)) : hits u [a] (k+1) := by
        induction q with
        | refl => exact h
        | step l _ ih => exact backward l _ (ih h)
      exact back p ⟨_,_,.pop w,Nat.succ_le_succ v⟩

theorem stable : Stable A := by
  intro a b h k
  exact alive (fun y z => good k y (.step h z))

theorem commonPattern (p q : P A) (e : A)
    (a : Good (inert e p)) (b : Good (inert e q))
    (eq : Beta (get true p) (get true q)) :
    ∃ r : P A, Red (get false p) (get true r) ∧
        Red (get false q) (get false r) ∧ Good (inert e r) := by
  obtain ⟨r,x,y,z⟩ := coincidence stable p q e (alive a) (alive b) eq
  exact ⟨r,x,y,good z⟩
#print axioms commonPattern
#check commonPattern
end Check26

namespace R1Pattern
open FrontierResearch FrontierResearch.T
variable {A B C : Type}

-- Reconstruct any scoped argument by β at a literal lambda, not by η.
theorem restore (m : T (Option A)) :
    Par (app (ren some (lam m)) (var none)) m := by
  have eq : sub (plug (var (none : Option A))) (ren (Option.map some) m) = m := by
    rw [subRen]
    have same : (fun x : Option A => plug (var (none : Option A)) (Option.map some x)) = var := by
      funext x
      cases x <;> rfl
    rw [same,subId]
  have h := (show Par (app (ren some (lam m)) (var none))
      (sub (plug (var none)) (ren (Option.map some) m)) from .root (.refl _) (.refl _))
  rw [eq] at h
  exact h

theorem restoreTwo (m : T (Option (Option A))) :
    Red (app (app (ren some (ren some (lam (lam m)))) (var (some none))) (var none)) m :=
  .step (.app ((restore (lam m)).rename some) (.refl _)) (.step (restore m) .refl)

-- An old row remains an instance after replacing the previous template.
theorem regroup {row : T A} {old : T B} {newH : T C}
    (a : B → T A) (c : C → T B)
    (givenRow : Beta row (sub a old)) (change : Beta old (sub c newH)) :
    Beta row (sub (fun x => sub a (c x)) newH) := by
  rw [← subSub]
  obtain ⟨_,u,v⟩ := churchRosser.mp change
  apply givenRow.trans
  apply churchRosser.mpr
  exact ⟨_, u.map (f := sub a) (fun h => h.subst (fun _ => .refl _)),
    v.map (f := sub a) (fun h => h.subst (fun _ => .refl _))⟩
#print axioms restoreTwo
#print axioms regroup
#check restoreTwo
#check regroup
end R1Pattern

```
