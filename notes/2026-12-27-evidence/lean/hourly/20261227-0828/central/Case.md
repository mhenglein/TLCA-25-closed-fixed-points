# Case.lean

Historical Lean input for hourly/20261227-0828/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
theorem war (u : W A) (f : A → B) (g : B → C) :
    wr g (wr f u) = wr (g ∘ f) u := by
  induction u generalizing B C with
  | v => rfl
  | a _ _ _ l r => simp only [wr,l,r]
  | l _ _ ih =>
    simp only [wr,ih]
    congr 2;funext i;cases i <;> rfl
theorem was (u : W A) (f : A → B) (g : B → W C) :
    ws g (wr f u) = ws (g ∘ f) u := by
  induction u generalizing B C with
  | v => rfl
  | a _ _ _ l j => simp only [ws,wr,l,j]
  | l _ _ ih =>
    simp only [ws,wr,ih]
    congr 2;funext i;cases i <;> rfl
theorem sid (u : W A) : ws (v false) u = u := by
  induction u with
  | v b i => cases b <;> rfl
  | a _ _ _ l r => simp only [ws,l,r]
  | @l X _ _ ih =>
    have e : lift (v (A:=X) false) = v false := by funext i;cases i <;> rfl
    simp only [ws,e,ih]
theorem cancel (x y : W A) : ws (fill x) (wr some y) = y := by
  rw [was]; exact sid y

theorem Walk.thenW (b : Walk x y) (d : Walk y z) : Walk x z := by
  induction b with
  | refl => exact d
  | more s _ ih => exact .more s (ih d)
theorem Walk.L (b : Walk x y) (c : Bool) (t : W A) :
    Walk (a c x t) (a c y t) := by
  induction b with
  | refl => exact .refl _
  | more s _ ih => exact .more (.left c t s) ih
theorem Walk.R (b : Walk x y) (c : Bool) (t : W A) :
    Walk (a c t x) (a c t y) := by
  induction b with
  | refl => exact .refl _
  | more s _ ih => exact .more (.right c t s) ih
theorem Move.one (m : Move x y) : Walk x y := .more m (.refl _)
theorem beta (b c : Bool) (t : W (Option A)) (u : W A) :
    Walk (a b (l c t) u) (paint b (ws (fill u) t)) := (Move.beta ..).one

def bx (f g : Bool) (u : W A) := l f (l g (wr some (wr some u)))
theorem bx1 (u x : W A) (f g b : Bool) :
    Walk (a b (bx f g u) x) (l (b || g) (wr some u)) := by
  unfold bx
  apply (beta ..).thenW
  rw [ws,paint,was,was]
  have e : (lift (fill x) ∘ some) ∘ some = (v (A:=Option A) false ∘ some) := rfl
  rw [e,← was, sid]
  exact .refl _
theorem bx2 (u x y : W A) (f g b c : Bool) :
    Walk (a c (a b (bx f g u) x) y) (paint c u) := by
  apply ((bx1 u x f g b).L c y).thenW
  apply (beta ..).thenW
  rw [cancel]
  exact .refl _

-- Fully arbitrary labels on both selectors, dummy projections, two box
-- binders and predecessor. Applications from the caller start uncolored.
def mainCell (u : W (Option (Option A))) (i j : Bool) (x y : W A) :=
   a false (a false (l i (l j u)) (bx false false x)) (bx false false y)
def bodyOut (u : W (Option (Option A))) (x y : W A) :=
   ws (fill (bx false false y)) (ws (lift (fill (bx false false x))) u)
theorem take2 (u : W (Option (Option A))) (i j : Bool) (x y : W A) :
    Walk (mainCell u i j x y) (bodyOut u x y) := by
  unfold mainCell bodyOut
  apply ((beta ..).L _ _).thenW
  rw [paint0,ws]
  exact (by simpa only [paint0] using beta false j (ws (lift (fill (bx false false x))) u) (bx false false y))

def zBody (e f g : Bool) (p q : W (Option (Option A))) :=
    a e (a f (v g (some none)) p) q
def sBody (b e f g d k : Bool) (p q : W (Option (Option A))) (t : W A) :=
    a b (a e (a f (v g none) p) q) (bx d k (wr some (wr some t)))

theorem paintBx (u : W A) (b : Bool) : paint b (bx false false u) = bx b false u := by
  cases b <;> rfl
theorem wrws (u : W A) (f : A → W B) (r : B → C) :
    wr r (ws f u) = ws (wr r ∘ f) u := by
  induction u generalizing B C with
  | v => exact wr_paint ..
  | a _ _ _ l j => simp only [ws,wr,l,j]
  | l _ _ ih =>
    simp only [ws,wr,ih]
    congr 2;funext i
    cases i with
    | none => rfl
    | some => simp only [lift,Function.comp_apply,war];rfl
theorem commute (u : W A) (s : A → W B) :
    ws (lift s) (wr some u) = wr some (ws s u) := by
  rw [was,wrws];rfl
theorem subBx (u : W A) (d k : Bool) (s : A → W B) :
    ws s (bx d k u) = bx d k (ws s u) := by
  unfold bx
  rw [ws,ws,commute,commute]

theorem zeroCell (i j e f g : Bool) (p q : W (Option (Option A))) (x y : W A) :
    Walk (mainCell (zBody e f g p q) i j x y) (paint e x) := by
  apply (take2 ..).thenW
  unfold bodyOut zBody
  simp only [ws,lift,fill,ws_paint]
  rw [cancel,paintBx]
  exact bx2 x _ _ g false f e
theorem succCell (i j b e f g d k : Bool) (p q : W (Option (Option A))) (t x y : W A) :
    Walk (mainCell (sBody b e f g d k p q t) i j x y) (a b (paint e y) (bx d k t)) := by
  apply (take2 ..).thenW
  unfold bodyOut sBody
  simp only [ws,lift,fill,ws_paint,paintBx,subBx,commute,cancel]
  exact (bx2 y _ _ g false f e).L _ _

theorem Move.tint (s : Move x y) (b : Bool) : Move (paint b x) (paint b y) := by
  cases s with
  | left _ _ q => exact .left _ _ q
  | right _ _ q => exact .right _ _ q
  | under _ q => exact .under _ q
  | beta => rw [paint,paintPaint];exact .beta ..
theorem Walk.tint (s : Walk x y) (b : Bool) : Walk (paint b x) (paint b y) := by
  induction s with
  | refl => exact .refl _
  | more m _ ih => exact .more (m.tint _) ih

-- Any mark surrounding an entire first-order result vanishes at its read.
theorem read (b c : Bool) (x u : W A) (body : W (Option A)) (s : Walk x (l c body)) :
    Walk (a false (paint b x) u) (ws (fill u) body) := by
  apply ((s.tint b).L false u).thenW
  rw [paint]
  simpa only [paint0] using beta false (b || c) body u

#print axioms zeroCell
#print axioms succCell
#print axioms read

```
