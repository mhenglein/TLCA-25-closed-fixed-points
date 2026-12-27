# Box.lean

Historical Lean input for hourly/20261227-0728/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch
namespace Link
open FrontierResearch
-- The first coordinate binds ordinary variables. The second binds local marks.
-- Each box carries its event number, a live flag, and references to exterior boxes.
inductive D : Type → Type → Type 1 where
  | var {A B : Type} : A → D A B
  | lam {A B : Type} : D (Option A) B → D A B
  | app {A B : Type} : D A B → D A B → D A B
  | tag {A B : Type} : B → D A B → D A B
  | box {A B : Type} : Nat → Bool → List B → D A (Option B) → D A B
open D
variable {A B C E H K : Type}

def drop {A B : Type} : D A B → T A
  | var i => T.var i
  | lam t => T.lam (drop t)
  | app t u => T.app (drop t) (drop u)
  | tag _ t | box _ _ _ t => drop t

def rn {A B C E : Type} (f : A → C) (g : B → E) : D A B → D C E
  | var i => var (f i)
  | lam t => lam (rn (Option.map f) g t)
  | app t u => app (rn f g t) (rn f g u)
  | tag i t => tag (g i) (rn f g t)
  | box j v l t => box j v (l.map g) (rn f (Option.map g) t)

def inc (f : A → D C E) : Option A → D (Option C) E
  | none => var none
  | some i => rn some id (f i)
def wk (f : A → D C E) (i : A) := rn id some (f i)

def ps {A B C E : Type} (f : A → D C E) (g : B → E) : D A B → D C E
  | var i => f i
  | lam t => lam (ps (inc f) g t)
  | app t u => app (ps f g t) (ps f g u)
  | tag i t => tag (g i) (ps f g t)
  | box j v l t => box j v (l.map g) (ps (wk f) (Option.map g) t)

def give (u : D A B) : Option A → D A B
  | none => u
  | some i => var i

theorem rn_rn (x : D A B) (f : A → C) (g : B → E) (k : C → H) (h : E → K) :
    rn k h (rn f g x) = rn (k ∘ f) (h ∘ g) x := by
  induction x generalizing C E H K with
  | var => rfl
  | tag _ _ ih => simp only [rn,ih,Function.comp_apply]
  | app _ _ l r => simp only [rn,l,r]
  | lam _ ih =>
    simp only [rn,ih]
    congr 2
    funext i;cases i <;> rfl
  | box _ _ _ _ ih =>
    simp only [rn,ih,List.map_map]
    congr 2
    funext i;cases i <;> rfl

theorem ps_rn (x : D A B) (f : A → C) (g : B → E) (k : C → D H K) (h : E → K) :
    ps k h (rn f g x) = ps (k ∘ f) (h ∘ g) x := by
  induction x generalizing C E H K with
  | var => rfl
  | tag _ _ ih => simp only [rn,ps,ih,Function.comp_apply]
  | app _ _ l r => simp only [rn,ps,l,r]
  | lam _ ih =>
    simp only [rn,ps,ih]
    congr 2
    funext i;cases i <;> rfl
  | box _ _ _ _ ih =>
    simp only [rn,ps,ih,List.map_map]
    congr 2
    funext i;cases i <;> rfl

theorem rn_ps (x : D A B) (f : A → D C E) (g : B → E) (k : C → H) (h : E → K) :
    rn k h (ps f g x) = ps (rn k h ∘ f) (h ∘ g) x := by
  induction x generalizing C E H K with
  | var => rfl
  | tag _ _ ih => simp only [rn,ps,ih,Function.comp_apply]
  | app _ _ l r => simp only [rn,ps,l,r]
  | lam _ ih =>
    simp only [rn,ps,ih]
    congr 2
    funext i;cases i with
    | none => rfl
    | some => simp only [Function.comp_apply,inc,rn_rn];rfl
  | box _ _ _ _ ih =>
    simp only [rn,ps,ih,List.map_map]
    congr 2
    · funext i;simp only [Function.comp_apply,wk,rn_rn];rfl
    · funext i;cases i <;> rfl

theorem ps_ps (x : D A B) (f : A → D C E) (g : B → E) (k : C → D H K) (h : E → K) :
    ps k h (ps f g x) = ps (ps k h ∘ f) (h ∘ g) x := by
  induction x generalizing C E H K with
  | var => rfl
  | tag _ _ ih => simp only [ps,ih,Function.comp_apply]
  | app _ _ l r => simp only [ps,l,r]
  | lam _ ih =>
    simp only [ps,ih]
    congr 2
    funext i;cases i with
    | none => rfl
    | some => simp only [Function.comp_apply,inc,ps_rn,rn_ps];rfl
  | box _ _ _ _ ih =>
    simp only [ps,ih,List.map_map]
    congr 2
    · funext i;simp only [Function.comp_apply,wk,ps_rn,rn_ps];rfl
    · funext i;cases i <;> rfl

theorem oid : (Option.map id : Option A → Option A) = id := by
  funext i;cases i <;> rfl

theorem pid (x : D A B) : ps var id x = x := by
  induction x with
  | var => rfl
  | tag _ _ ih => simp [ps,ih]
  | app _ _ l r => simp [ps,l,r]
  | @lam A B _ ih =>
    have e : inc (var (A:=A) (B:=B)) = var := by funext i;cases i <;> rfl
    simp [ps,e,ih]
  | @box A B _ _ _ _ ih =>
    have e : wk (var (A:=A) (B:=B)) = var := by rfl
    simp only [ps,e,oid,ih,List.map_id]

theorem subst (z : D (Option A) B) (u : D A B) (f : A → D C E) (g : B → E) :
    ps f g (ps (give u) id z) = ps (give (ps f g u)) id (ps (inc f) g z) := by
  rw [ps_ps,ps_ps]
  congr 1
  funext i; cases i with
  | none => rfl
  | some i =>
    simp only [Function.comp_apply,inc,give,ps_rn]
    exact (pid (f i)).symm

theorem rename (z : D (Option A) B) (u : D A B) (f : A → C) (g : B → E) :
    rn f g (ps (give u) id z) = ps (give (rn f g u)) id (rn (Option.map f) g z) := by
  rw [rn_ps,ps_rn]
  congr 1
  funext i; cases i <;> rfl

```
