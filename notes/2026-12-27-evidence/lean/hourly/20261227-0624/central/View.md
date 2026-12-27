# View.lean

Historical Lean input for hourly/20261227-0624/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
def fromPlain : Plain A → Token A
 | .site z v => .site z v
 | .mark k f x => .mark k f x
 | .close => .close

def showOne (i : Bool) : Token A → W A
 | .slot _ _ p => (p i).map fromPlain
 | t => [t]
def showW (i : Bool) (w : W A) := w.flatMap (showOne i)

@[simp] theorem show_nil (i : Bool) : showW (A:=A) i [] = [] := rfl
@[simp] theorem show_add (i : Bool) (u v : W A) :
    showW i (u++v) = showW i u ++ showW i v := List.flatMap_append
@[simp] theorem show_wrap (i k : Bool) (f x : V A) (w : W A) :
    showW i (wrap k f x w) = wrap k f x (showW i w) := by
  simp [wrap,showW,showOne]
theorem show_map (i : Bool) (g : V A → V B) (w : W A) :
    showW i (onW g w) = onW g (showW i w) := by
  have one (a : Token A) : showOne i (onTok g a) = onW g (showOne i a) := by
    cases a with
    | site | mark | close => rfl
    | slot =>
      have e : onTok g ∘ fromPlain = fromPlain ∘ plainMap g := by
        funext x;cases x <;> rfl
      simp only [onTok,showOne,onW,boxMap,List.map_map,e]
  induction w with
  | nil => rfl
  | cons a t ih =>
    change showOne i (onTok g a) ++ showW i (onW g t) = onW g (showOne i a ++ showW i t)
    rw [one,ih,w_add]

def view {A : Type} (i : Bool) : Tree A → Tree A
 | var w a => var (showW i w) a
 | app w f x => app (showW i w) (view i f) (view i x)
 | lam w b => lam (showW i w) (view i b)

theorem stripView (i : Bool) (t : Tree A) : strip (view i t) = strip t := by
  induction t with
  | var => rfl
  | app _ _ _ l r => simp only [view,strip,l,r]
  | lam _ _ h => simp only [view,strip,h]

theorem viewPre (i : Bool) (w : W A) (m : Tree A) :
    view i (pre w m) = pre (showW i w) (view i m) := by
  cases m <;> simp only [view,pre,show_add]

theorem viewRename (i : Bool) (m : Tree A) (r : A → B) :
    view i (rename r m) = rename r (view i m) := by
  induction m generalizing B with
  | var => simp only [rename,view,show_map]
  | app _ _ _ l h => simp only [rename,view,show_map,l,h]
  | lam _ _ h => simp only [rename,view,show_map,h]

theorem viewPut (i : Bool) (m : Tree A) (r : A → Tree B) :
    view i (put r m) = put (fun j => view i (r j)) (view i m) := by
  have eq {A B : Type} (r : A → Tree B) : base (fun j => view i (r j)) = base r := by
    funext j; exact stripView i _
  induction m generalizing B with
  | var => simp only [put,viewPre,view,show_map,eq]
  | app _ _ _ l h => simp only [put,view,show_map,l,h,eq]
  | lam _ _ h =>
    simp only [put,view,show_map,h,eq]
    congr 2
    funext j;cases j with
    | none => rfl
    | some => exact viewRename _ _ _

theorem viewFire (i : Bool) (a b : W A) (f : Tree (Option A)) (x : Tree A) :
    view i (fire a b f x) = fire (showW i a) (showW i b) (view i f) (view i x) := by
  have e (u : Tree A) : (fun j => view i (fill u j)) = fill (view i u) := by
    funext j;cases j <;> rfl
  simp only [fire,viewPre,show_add,viewPut,e,event,show_wrap,stripView]

theorem Step.viewed (r : Step m n) (i : Bool) : Step (view i m) (view i n) := by
  induction r with
  | atom => exact .atom _ _
  | under _ _ h => exact .under _ h
  | pair _ _ _ l t => exact .pair _ l t
  | root _ _ _ _ l t => rw [viewFire];exact .root _ _ l t

inductive Run {A : Type} : Tree A → Tree A → Prop
 | refl (a : Tree A) : Run a a
 | cons {x y z : Tree A} : Step x y → Run y z → Run x z

theorem Run.viewed (h : Run m n) (i : Bool) : Run (view i m) (view i n) := by
  induction h with
  | refl => exact .refl _
  | cons s _ ih => exact .cons (s.viewed i) ih

theorem Run.plain (h : Run m n) : Red (strip m) (strip n) := by
  induction h with
  | refl => exact .refl
  | cons s _ ih => exact .step s.plain ih

theorem Run.cross (h : Run m n) (k : Step m o) : ∃ t, Step n t ∧ Run o t := by
  induction h generalizing o with
  | refl => exact ⟨_,k,.refl _⟩
  | cons a _ ih =>
    obtain ⟨_,l,r⟩ := a.diamond k
    obtain ⟨_,u,v⟩ := ih l
    exact ⟨_,u,.cons r v⟩
theorem Run.rectangle (h : Run m n) (k : Run m o) : ∃ t, Run n t ∧ Run o t := by
  induction h generalizing o with
  | refl => exact ⟨_,k,.refl _⟩
  | cons a _ ih =>
    obtain ⟨_,l,r⟩ := k.cross a
    obtain ⟨_,u,v⟩ := ih r
    exact ⟨_,u,.cons l v⟩
#print axioms Step.viewed
#print axioms Run.rectangle

```
