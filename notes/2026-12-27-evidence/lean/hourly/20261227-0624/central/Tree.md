# Tree.lean

Historical Lean input for hourly/20261227-0624/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
inductive Tree : Type → Type 1 where
 | var {A : Type} (w : W A) (i : A) : Tree A
 | app {A : Type} (w : W A) (f x : Tree A) : Tree A
 | lam {A : Type} (w : W A) (u : Tree (Option A)) : Tree A
open Tree
def strip {A : Type} : Tree A → T A
 | var _ i => T.var i
 | app _ f x => .app (strip f) (strip x)
 | lam _ u => .lam (strip u)

def pre (w : W A) : Tree A → Tree A
 | var u i => var (w++u) i
 | app u f x => app (w++u) f x
 | lam u b => lam (w++u) b

@[simp] theorem stripPre (w : W A) (t : Tree A) : strip (pre w t) = strip t := by
  cases t <;> rfl
@[simp] theorem preNil (t : Tree A) : pre [] t = t := by cases t <;> rfl
theorem prePre (w t : W A) (m : Tree A) : pre w (pre t m) = pre (w++t) m := by
  cases m <;> simp only [pre,List.append_assoc]

def rename {A B : Type} (r : A → B) : Tree A → Tree B
 | var w i => var (onW (rv r) w) (r i)
 | app w f x => app (onW (rv r) w) (rename r f) (rename r x)
 | lam w u => lam (onW (rv r) w) (rename (Option.map r) u)

def inc (s : A → Tree B) : Option A → Tree (Option B)
 | none => var [] none
 | some i => rename some (s i)
def base (s : A → Tree B) (i : A) := strip (s i)
def put {A B : Type} (s : A → Tree B) : Tree A → Tree B
 | var w i => pre (onW (sv (base s)) w) (s i)
 | app w f x => app (onW (sv (base s)) w) (put s f) (put s x)
 | lam w u => lam (onW (sv (base s)) w) (put (inc s) u)

def fill (x : Tree A) : Option A → Tree A
 | none => x
 | some i => var [] i

@[simp] theorem stripRen (t : Tree A) (r : A → B) :
    strip (rename r t) = ren r (strip t) := by
  induction t generalizing B with
  | var => rfl
  | app _ _ _ l h => simp only [rename,strip,ren,l,h]
  | lam _ _ ih => simp only [rename,strip,ren,ih]

theorem baseInc (s : A → Tree B) : base (inc s) = up (base s) := by
  funext i;cases i with
  | none => rfl
  | some => simp only [inc,base,up,stripRen]

theorem baseFill (t : Tree A) : base (fill t) = plug (strip t) := by
  funext i;cases i <;> rfl

@[simp] theorem stripPut (t : Tree A) (s : A → Tree B) :
    strip (put s t) = sub (base s) (strip t) := by
  induction t generalizing B with
  | var => exact stripPre _ _
  | app _ _ _ l h => simp only [put,strip,sub,l,h]
  | lam _ _ ih => simp only [put,strip,sub,ih,baseInc]

theorem renamePre (w : W A) (t : Tree A) (r : A → B) :
    rename r (pre w t) = pre (onW (rv r) w) (rename r t) := by
  cases t <;> simp only [pre,rename,w_add]
theorem putPre (w : W A) (t : Tree A) (r : A → Tree B) :
    put r (pre w t) = pre (onW (sv (base r)) w) (put r t) := by
  cases t with
  | var u i => rw [pre,put,put,w_add,prePre]
  | app | lam => simp only [pre,put,w_add]

theorem rename2 (m : Tree A) (r : A → B) (s : B → C) :
    rename s (rename r m) = rename (fun i => s (r i)) m := by
  induction m generalizing B C with
  | var => simp only [rename,w_comp,rr]
  | app _ _ _ l h => simp only [rename,l,h,w_comp,rr]
  | lam _ _ ih =>
    simp only [rename,ih,w_comp,rr]
    congr 2
    funext i; cases i <;> rfl

theorem putRename (m : Tree A) (r : A → B) (s : B → Tree C) :
    put s (rename r m) = put (fun i => s (r i)) m := by
  induction m generalizing B C with
  | var => simp only [rename,put,w_comp,sr];rfl
  | app _ _ _ l h => simp only [rename,put,l,h,w_comp,sr];rfl
  | lam _ _ ih =>
    simp only [rename,put,ih,w_comp,sr]
    congr 2
    funext i;cases i <;> rfl

theorem renamePut (m : Tree A) (r : A → Tree B) (s : B → C) :
    rename s (put r m) = put (fun i => rename s (r i)) m := by
  have eq {A B C : Type} (r : A → Tree B) (s : B → C) :
      base (fun i => rename s (r i)) = fun i => ren s (base r i) := by
    funext i; exact stripRen _ _
  induction m generalizing B C with
  | var => simp only [put,renamePre,w_comp,rs,eq]
  | app _ _ _ l h => simp only [rename,put,l,h,w_comp,rs,eq]
  | lam _ _ ih =>
    simp only [rename,put,ih,w_comp,rs,eq]
    congr 2
    funext i;cases i with
    | none => rfl
    | some => simp only [inc,rename2];rfl

theorem put2 (m : Tree A) (r : A → Tree B) (s : B → Tree C) :
    put s (put r m) = put (fun i => put s (r i)) m := by
  have eq {A B C : Type} (r : A → Tree B) (s : B → Tree C) :
      base (fun i => put s (r i)) = fun i => sub (base s) (base r i) := by
    funext i;exact stripPut _ _
  induction m generalizing B C with
  | var => simp only [put,putPre,w_comp,ss,eq]
  | app _ _ _ l h => simp only [put,l,h,w_comp,ss,eq]
  | lam _ _ ih =>
    simp only [put,ih,w_comp,ss,eq]
    congr 2
    funext i;cases i with
    | none => rfl
    | some => simp only [inc,putRename,renamePut]

theorem substFill (m : Tree (Option A)) (x : Tree A) (s : A → Tree B) :
    put s (put (fill x) m) = put (fill (put s x)) (put (inc s) m) := by
  rw [put2,put2]
  congr 1
  funext i
  cases i with
  | none => simp only [inc,put,w_nil,preNil,fill]
  | some i =>
    have e {A : Type} (t : Tree A) : put (fun i => var [] i) t = t := by
      have vi {A : Type} : sv (T.var (A:=A)) = id := by
        funext q;induction q using Quotient.inductionOn with
        | _ u => exact congrArg val (subId u)
      have wi {A : Type} (w : W A) : onW id w = w := by
        have g : onTok (A:=A) id = id := by
          funext a
          cases a with
          | site | mark | close => rfl
          | slot z v p =>
            have u : boxMap id p = p := by
              have v : plainMap (A:=A) id = id := by funext x;cases x <;> rfl
              funext i;simp [boxMap,v]
            simp [onTok,u]
        simp [onW,g]
      have bv {A : Type} : base (fun i : A => var [] i) = T.var := rfl
      induction t with
      | var => simp only [put,bv,vi,wi,pre,List.append_nil]
      | app _ _ _ l h => simp only [put,l,h,bv,vi,wi]
      | @lam A _ _ ih =>
        have u : inc (fun i : A => var [] i) = fun j => var [] j := by
          funext j;cases j <;> rfl
        simp only [put,u,ih,bv,vi,wi]
    simpa only [fill,inc,put,w_nil,preNil,putRename] using (e (s i)).symm

#print axioms put2
#print axioms substFill

```
