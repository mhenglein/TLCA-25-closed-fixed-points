# scopes.lean

Historical Lean input for direct/transport. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch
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

```
