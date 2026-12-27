# Q.lean

Historical Lean input for hourly/20261227-0828/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace Lab
open FrontierResearch Link
inductive W : Type → Type 1 where
 | v {A : Type} : Bool → A → W A
 | l {A : Type} : Bool → W (Option A) → W A
 | a {A : Type} : Bool → W A → W A → W A
open W
variable {A B C E : Type}

def paint (b : Bool) : W A → W A
 | v c x => v (b || c) x
 | a c f x => a (b || c) f x
 | l c t => l (b || c) t
@[simp] theorem paint0 (x : W A) : paint false x = x := by cases x <;> rfl
@[simp] theorem paintPaint (x : W A) (c d : Bool) :
    paint c (paint d x) = paint (c || d) x := by
  cases x <;> simp [paint,Bool.or_assoc]

def wr {A B : Type} (r : A → B) : W A → W B
 | v b x => v b (r x)
 | l b t => l b (wr (Option.map r) t)
 | a b t u => a b (wr r t) (wr r u)
def lift (s : A → W B) : Option A → W (Option B)
 | none => v false none
 | some i => wr some (s i)
def ws {A B : Type} (s : A → W B) : W A → W B
 | v b i => paint b (s i)
 | l b t => l b (ws (lift s) t)
 | a b t u => a b (ws s t) (ws s u)
def fill (x : W A) : Option A → W A
 | none => x
 | some i => v false i

theorem wr_paint (x : W A) (b : Bool) (r : A → B) :
    wr r (paint b x) = paint b (wr r x) := by cases x <;> rfl
theorem ws_paint (x : W A) (b : Bool) (s : A → W B) :
    ws s (paint b x) = paint b (ws s x) := by
  cases x with
  | v c i => exact (paintPaint (s i) b c).symm
  | l | a => rfl
theorem wr_id (x : W A) : wr id x = x := by
  induction x <;> simp only [wr,oid,id_eq, *]

-- Observe only existence of live boxes with the chosen birth color at a position.
def view {A B : Type} (h : Nat → Bool) : D A B → W A
 | .var x => v false x
 | .lam t => l false (view h t)
 | .app u t => a false (view h u) (view h t)
 | .tag _ t => view h t
 | .box i b _ t => paint (b && h i) (view h t)

variable {h : Nat → Bool}
theorem seeRn (x : D A B) (r : A → C) (k : B → E) :
    view h (rn r k x) = wr r (view h x) := by
  induction x generalizing C E <;> simp only [view,rn,wr,wr_paint, *]
theorem seePs (x : D A B) (s : A → D C E) (k : B → E) :
    view h (ps s k x) = ws (view h ∘ s) (view h x) := by
  induction x generalizing C E with
  | var i => simp only [view,ps,ws,paint0,Function.comp_apply]
  | tag _ _ ih => exact ih _ _
  | app _ _ l r => simp only [view,ps,ws,l,r]
  | lam _ ih =>
    simp only [view,ps,ws,ih];congr 2;funext i
    cases i <;> simp [Function.comp,inc,view,lift,seeRn]
  | box _ _ _ _ ih =>
    simp only [view,ps,ws_paint,ih];congr 2;funext i
    simp [Function.comp,wk,seeRn,wr_id]

theorem seeHit {m n o : D A B} (b : Hit m n o) :
    ∃ c t, view h m = l c t ∧ view h o = ws (fill (view h n)) t := by
  induction b with
  | fire body x =>
    refine ⟨_,_,rfl,?_⟩
    rw [seePs];congr 1;funext i;cases i <;> rfl
  | relay _ _ ih => exact ih
  | cross _ _ _ _ ih =>
    obtain ⟨c,t,g,k⟩ := ih
    refine ⟨_,t,by rw [view,g];rfl,?_⟩
    simp only [view,Bool.false_and,paint0,k,seeRn,wr_id]

inductive Move : {A : Type} → W A → W A → Prop
 | left {A : Type} {m n : W A} (c : Bool) (x : W A) :
     Move m n → Move (a c m x) (a c n x)
 | right {A : Type} {m n : W A} (c : Bool) (x : W A) :
     Move m n → Move (a c x m) (a c x n)
 | under {A : Type} {m n : W (Option A)} (c : Bool) :
     Move m n → Move (l c m) (l c n)
 | beta {A : Type} (b c : Bool) (t : W (Option A)) (u : W A) :
     Move (a b (l c t) u) (paint b (ws (fill u) t))

variable {x y z : W A}
theorem unPaint (b : Bool) (x : W A) (d : Move (paint b x) y) :
    ∃ t, Move x t ∧ paint b t = y := by
  cases x with
  | v => rw [paint] at d;cases d
  | l c t =>
    rw [paint] at d
    cases d with
    | under _ k => exact ⟨_,.under c k,rfl⟩
  | a c f x =>
    rw [paint] at d
    cases d with
    | left _ _ k => exact ⟨_,.left c x k,rfl⟩
    | right _ _ k => exact ⟨_,.right c f k,rfl⟩
    | beta => exact ⟨_,.beta c _ _ _,paintPaint ..⟩

```
