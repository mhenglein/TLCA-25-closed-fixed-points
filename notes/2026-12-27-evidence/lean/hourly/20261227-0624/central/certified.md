# certified.lean

Historical Lean input for hourly/20261227-0624/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch
namespace RecordCall
open FrontierResearch
variable {A B C : Type}

def same (A : Type) : Setoid (T A) where
  r := Beta
  iseqv := ⟨fun _ => .refl, fun a => a.symm, fun a b => a.trans b⟩
abbrev V (A : Type) := Quotient (same A)
def val (t : T A) : V A := Quotient.mk _ t
theorem val_eq {x y : T A} (h : Beta x y) : val x = val y := Quotient.sound h
theorem eq_val {x y : T A} (h : val x = val y) : Beta x y := Quotient.exact h

theorem renBeta {x y : T A} (h : Beta x y) (r : A → B) :
    Beta (ren r x) (ren r y) := by
  induction h generalizing B with
  | refl => exact .refl
  | symm _ ih => exact (ih _).symm
  | trans _ _ l k => exact (l _).trans (k _)
  | app _ _ l k => exact .app (l r) (k r)
  | lam _ ih => exact .lam (ih _)
  | root => rw [contractRen];exact .root

theorem subBeta {x y : T A} (h : Beta x y) (r : A → T B) :
    Beta (sub r x) (sub r y) := by
  induction h generalizing B with
  | refl => exact .refl
  | symm _ ih => exact (ih _).symm
  | trans _ _ l k => exact (l _).trans (k _)
  | app _ _ l k => exact .app (l r) (k r)
  | lam _ ih => exact .lam (ih _)
  | root => rw [contractSub];exact .root

theorem envBeta {r s : A → T B} (h : ∀ i, Beta (r i) (s i)) (x : T A) :
    Beta (sub r x) (sub s x) := by
  induction x generalizing B with
  | var => exact h _
  | app _ _ l k => exact .app (l h) (k h)
  | lam _ ih =>
    apply Beta.lam
    apply ih
    intro i
    cases i with
    | none => exact .refl
    | some i => exact renBeta (h i) some

def applyV (u v : V A) : V A := Quotient.liftOn₂ u v
  (fun f x => val (T.app f x)) (fun _ _ _ _ h g => val_eq (.app h g))
def rv (r : A → B) (v : V A) : V B := Quotient.liftOn v
  (fun t => val (ren r t)) (fun _ _ h => val_eq (renBeta h r))
def sv (r : A → T B) (v : V A) : V B := Quotient.liftOn v
  (fun t => val (sub r t)) (fun _ _ h => val_eq (subBeta h r))

theorem svEnv {r s : A → T B} (h : ∀ i, Beta (r i) (s i)) : sv r = sv s := by
  funext v
  induction v using Quotient.inductionOn with
  | _ x => exact val_eq (envBeta h x)

-- Linearized ordered forest. Each original letter carries its starting subtree class.
-- A bracket is an opening carrying the call pair, the binder word, and a closing.
inductive Plain (A : Type) where
 | site (z : Nat) (v : V A)
 | mark (kind : Bool) (fn arg : V A)
 | close

abbrev Bundle (A : Type) := Bool → List (Plain A)
def plainMap (g : V A → V B) : Plain A → Plain B
 | .site z v => .site z (g v)
 | .mark k u v => .mark k (g u) (g v)
 | .close => .close

def boxMap (g : V A → V B) (p : Bundle A) : Bundle B :=
  fun i => (p i).map (plainMap g)
theorem boxComp (g : V A → V B) (h : V B → V C) (p : Bundle A) :
    boxMap h (boxMap g p) = boxMap (fun x => h (g x)) p := by
  have e : plainMap h ∘ plainMap g = plainMap (fun x => h (g x)) := by
    funext x;cases x <;> rfl
  funext i;simp only [boxMap,List.map_map,e]

-- A single fresh U site with its two already written words.
inductive Token (A : Type) where
 | site (z : Nat) (v : V A)
 | mark (kind : Bool) (fn arg : V A)
 | close
 | slot (z : Nat) (v : V A) (p : Bundle A)
abbrev W (A : Type) := List (Token A)
def onTok (g : V A → V B) : Token A → Token B
 | .site z v => .site z (g v)
 | .mark k u v => .mark k (g u) (g v)
 | .close => .close
 | .slot z v p => .slot z (g v) (boxMap g p)

def onW (g : V A → V B) (w : W A) : W B := w.map (onTok g)
def wrap (k : Bool) (f x : V A) (w : W A) : W A := .mark k f x :: (w ++ [.close])

@[simp] theorem w_nil (g : V A → V B) : onW g [] = [] := rfl
@[simp] theorem w_add (g : V A → V B) (p q : W A) :
    onW g (p++q) = onW g p ++ onW g q := List.map_append
@[simp] theorem w_wrap (g : V A → V B) (k : Bool) (f x : V A) (w : W A) :
    onW g (wrap k f x w) = wrap k (g f) (g x) (onW g w) := by
  simp [wrap,onW,onTok]
theorem w_comp (g : V A → V B) (h : V B → V C) (w : W A) :
    onW h (onW g w) = onW (fun x => h (g x)) w := by
  have e : onTok h ∘ onTok g = onTok (fun x => h (g x)) := by
    funext x;cases x with
    | site | mark | close => rfl
    | slot => simp only [Function.comp_apply,onTok,boxComp]
  simp only [onW,List.map_map,e]

theorem rr (r : A → B) (s : B → C) :
    (fun x => rv s (rv r x)) = rv (fun i => s (r i)) := by
  funext v
  induction v using Quotient.inductionOn with
  | _ x => exact congrArg val (renRen x r s)
theorem sr (r : A → B) (s : B → T C) :
    (fun x => sv s (rv r x)) = sv (fun i => s (r i)) := by
  funext v
  induction v using Quotient.inductionOn with
  | _ x => exact congrArg val (subRen x r s)
theorem rs (r : A → T B) (s : B → C) :
    (fun x => rv s (sv r x)) = sv (fun i => ren s (r i)) := by
  funext v
  induction v using Quotient.inductionOn with
  | _ x => exact congrArg val (renSub x r s)
theorem ss (r : A → T B) (s : B → T C) :
    (fun x => sv s (sv r x)) = sv (fun i => sub s (r i)) := by
  funext v
  induction v using Quotient.inductionOn with
  | _ x => exact congrArg val (subSub x r s)
#print axioms svEnv
#print axioms ss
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
def event (k : Bool) (b : W A) (f : Tree (Option A)) (x : Tree A) :=
  wrap k (val (T.lam (strip f))) (val (strip x)) b
def fire (a b : W A) (f : Tree (Option A)) (x : Tree A) :=
  pre (a ++ event false b f x) (put (fill (pre (event true b f x) x)) f)

theorem stripFire (a b : W A) (f : Tree (Option A)) (x : Tree A) :
    strip (fire a b f x) = sub (plug (strip x)) (strip f) := by
  simp only [fire,stripPre,stripPut,baseFill]

theorem renameFill (f : Tree (Option A)) (x : Tree A) (r : A → B) :
    rename r (put (fill x) f) = put (fill (rename r x)) (rename (Option.map r) f) := by
  rw [renamePut,putRename]
  congr 1
  funext i;cases i <;> rfl

theorem renameEvent (k : Bool) (b : W A) (f : Tree (Option A)) (x : Tree A)
    (r : A → B) :
    onW (rv r) (event k b f x) =
    event k (onW (rv r) b) (rename (Option.map r) f) (rename r x) := by
  simp only [event,w_wrap,stripRen];rfl
theorem substEvent (k : Bool) (b : W A) (f : Tree (Option A)) (x : Tree A)
    (r : A → Tree B) :
    onW (sv (base r)) (event k b f x) =
    event k (onW (sv (base r)) b) (put (inc r) f) (put r x) := by
  simp only [event,w_wrap,stripPut,baseInc];rfl
theorem renameFire (a b : W A) (f : Tree (Option A)) (x : Tree A)
    (r : A → B) :
    rename r (fire a b f x) =
    fire (onW (rv r) a) (onW (rv r) b) (rename (Option.map r) f) (rename r x) := by
  simp only [fire,renamePre,w_add,renameEvent,renameFill]
theorem substFire (a b : W A) (f : Tree (Option A)) (x : Tree A)
    (r : A → Tree B) :
    put r (fire a b f x) =
    fire (onW (sv (base r)) a) (onW (sv (base r)) b) (put (inc r) f) (put r x) := by
  simp only [fire,putPre,w_add,substEvent,substFill]

inductive Step : {A : Type} → Tree A → Tree A → Prop
 | atom {A : Type} (w : W A) (i : A) : Step (var w i) (var w i)
 | under {A : Type} {f g : Tree (Option A)} (w : W A) :
       Step f g → Step (lam w f) (lam w g)
 | pair {A : Type} {f g x y : Tree A} (w : W A) :
       Step f g → Step x y → Step (app w f x) (app w g y)
 | root {A : Type} {f g : Tree (Option A)} {x y : Tree A} (a b : W A) :
       Step f g → Step x y → Step (app a (lam b f) x) (fire a b g y)

variable {m n o : Tree A}
theorem Step.plain (s : Step m n) : Par (strip m) (strip n) := by
  induction s with
  | atom => exact .var _
  | under _ _ ih => exact .lam ih
  | pair _ _ _ l r => exact .app l r
  | root _ _ _ _ l r => rw [stripFire];exact .root l r

theorem Step.refl (m : Tree A) : Step m m := by
  induction m with
  | var => exact .atom _ _
  | lam _ _ ih => exact .under _ ih
  | app _ _ _ l r => exact .pair _ l r

theorem Step.pref (s : Step m n) (w : W A) : Step (pre w m) (pre w n) := by
  cases s with
  | atom => exact .atom _ _
  | under _ h => exact .under _ h
  | pair _ l r => exact .pair _ l r
  | root a b l r =>
    rw [fire,prePre,← List.append_assoc]
    exact .root (w++a) b l r

theorem Step.renamed (s : Step m n) (r : A → B) : Step (rename r m) (rename r n) := by
  induction s generalizing B with
  | atom => exact .atom _ _
  | under _ _ ih => exact .under _ (ih _)
  | pair _ _ _ l k => exact .pair _ (l r) (k r)
  | root _ _ _ _ l k => rw [renameFire];exact .root _ _ (l _) (k r)

theorem incStep {r t : A → Tree B} (h : ∀ i, Step (r i) (t i)) :
    ∀ i, Step (inc r i) (inc t i)
 | none => .atom _ _
 | some i => (h i).renamed some
theorem envStep {r t : A → Tree B} (h : ∀ i, Step (r i) (t i)) :
    sv (base r) = sv (base t) :=
  svEnv (fun i => (h i).plain.sound)

theorem Step.substituted (s : Step m n) {r t : A → Tree B} (h : ∀ i, Step (r i) (t i)) :
    Step (put r m) (put t n) := by
  induction s generalizing B with
  | atom w i => rw [put,put,envStep h];exact (h i).pref _
  | under _ _ ih => rw [put,put,envStep h];exact .under _ (ih (incStep h))
  | pair _ _ _ l k => rw [put,put,envStep h];exact .pair _ (l h) (k h)
  | root _ _ _ _ l k =>
    rw [put,put,substFire,envStep h]
    exact .root _ _ (l (incStep h)) (k h)

theorem eventEq {f g : Tree (Option A)} (h : Step f g) (e : Step m n)
    (k : Bool) (b : W A) : event k b f m = event k b g n := by
  rw [event,event,val_eq (Beta.lam h.plain.sound),val_eq e.plain.sound]

theorem contract {f g : Tree (Option A)} (h : Step f g) (e : Step m n)
    (a b : W A) : Step (fire a b f m) (fire a b g n) := by
  rw [fire,fire,eventEq h e false,eventEq h e true]
  apply Step.pref
  apply Step.substituted h
  intro i
  cases i with
  | none => exact e.pref _
  | some => exact .atom _ _

-- The overlap cases use the selected residuals, including cancellation.
theorem Step.diamond (h : Step m n) (k : Step m o) : ∃ t, Step n t ∧ Step o t := by
  induction h with
  | atom => cases k;exact ⟨_,.atom _ _,.atom _ _⟩
  | under _ _ ih =>
    cases k with
    | under _ g =>
      obtain ⟨_,l,r⟩ := ih g
      exact ⟨_,.under _ l,.under _ r⟩
  | pair w hleft _ il ir =>
    cases k with
    | pair _ a b =>
      obtain ⟨_,l,l'⟩ := il a
      obtain ⟨_,r,r'⟩ := ir b
      exact ⟨_,.pair w l r,.pair w l' r'⟩
    | root _ u a b =>
      cases hleft
      obtain ⟨_,l,l'⟩ := il (.under _ a)
      obtain ⟨_,r,r'⟩ := ir b
      cases l' with
      | under _ v =>
        cases l with
        | under _ t => exact ⟨_,.root _ _ t r, contract v r' w u⟩
  | root w u _ _ il ir =>
    cases k with
    | pair _ a b =>
      cases a with
      | under _ v =>
        obtain ⟨_,l,l'⟩ := il v
        obtain ⟨_,r,r'⟩ := ir b
        exact ⟨_,contract l r w u,.root w u l' r'⟩
    | root _ _ a b =>
      obtain ⟨_,l,l'⟩ := il a
      obtain ⟨_,r,r'⟩ := ir b
      exact ⟨_,contract l r w u,contract l' r' w u⟩

#print axioms Step.plain
#print axioms substFire
#print axioms Step.substituted
#print axioms Step.diamond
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
abbrev Q := V Empty
abbrev Ledger := Nat → Q → Bundle Empty → Prop

-- A stack checks the class at each nesting level, and the complete two words
-- of every slot occurrence in precisely the same closing environment.
def out (k : Bool) (f x : V A) := if k then x else applyV f x
inductive Read (G : Ledger) : List Q → W Empty → List Q → Prop
 | nil (s : List Q) : Read G s [] s
 | leaf {v : Q} {z : Nat} {s t : List Q} {w : W Empty} :
     Read G (v::s) w t → Read G (v::s) (.site z v :: w) t
 | bundle {v : Q} {z : Nat} {s t : List Q} {w : W Empty} {p : Bundle Empty} :
     G z v p → Read G (v::s) w t → Read G (v::s) (.slot z v p :: w) t
 | start {k : Bool} {v f x : Q} {s t : List Q} {w : W Empty} :
     out k f x = v → Read G (f::v::s) w t → Read G (v::s) (.mark k f x :: w) t
 | stop {v : Q} {s t : List Q} {w : W Empty} :
     Read G s w t → Read G (v::s) (.close :: w) t

variable {G : Ledger}
theorem Read.append {s t u : List Q} {w v : W Empty}
    (l : Read G s w t) (r : Read G t v u) : Read G s (w++v) u := by
  induction l with
  | nil => exact r
  | leaf _ h => exact .leaf (h r)
  | bundle g _ h => exact .bundle g (h r)
  | start g _ h => exact .start g (h r)
  | stop _ h => exact .stop (h r)

theorem Read.cut {s u : List Q} {w v : W Empty} (r : Read G s (w++v) u) :
    ∃ t, Read G s w t ∧ Read G t v u := by
  induction w generalizing s with
  | nil => exact ⟨_,.nil _,r⟩
  | cons a w ih =>
    rw [List.cons_append] at r
    cases r with
    | leaf h => obtain ⟨_,l,r⟩ := ih h; exact ⟨_,.leaf l,r⟩
    | bundle g h => obtain ⟨_,l,r⟩ := ih h; exact ⟨_,.bundle g l,r⟩
    | start e h => obtain ⟨_,l,r⟩ := ih h; exact ⟨_,.start e l,r⟩
    | stop h => obtain ⟨_,l,r⟩ := ih h; exact ⟨_,.stop l,r⟩

theorem Read.unique {s t t' : List Q} {w : W Empty} (h : Read G s w t)
    (k : Read G s w t') : t = t' := by
  induction h generalizing t' with
  | nil => cases k;rfl
  | leaf _ ih | bundle _ _ ih | start _ _ ih | stop _ ih => cases k;exact ih (by assumption)

def OK (G : Ledger) (v : V A) (w : W A) :=
  ∀ (ρ : A → Closed) (tail : List Q),
    Read G (sv ρ v :: tail) (onW (sv ρ) w) (sv ρ v :: tail)

theorem emptyOK (v : V A) : OK G v [] := fun _ _ => .nil _
theorem siteOK (v : V A) (i : Nat) : OK G v [.site i v] :=
  fun _ _ => .leaf (.nil _)
theorem slotOK {z : Nat} {v : V A} {p : Bundle A}
    (h : ∀ ρ : A → Closed, G z (sv ρ v) (boxMap (sv ρ) p)) :
    OK G v [.slot z v p] := fun ρ _ => .bundle (h ρ) (.nil _)

theorem OK.add {v : V A} {w u : W A} (a : OK G v w) (b : OK G v u) :
    OK G v (w++u) := by
  intro ρ t;rw [w_add];exact (a ρ t).append (b ρ t)

theorem OK.r {v : V A} {w : W A} (a : OK G v w) (r : A → B) :
    OK G (rv r v) (onW (rv r) w) := by
  intro ρ t
  rw [w_comp,sr]
  have e := congrFun (sr r ρ) v
  rw [show sv ρ (rv r v) = sv (fun i => ρ (r i)) v from e]
  exact a _ t

theorem OK.subs {v : V A} {w : W A} (a : OK G v w) (r : A → T B) :
    OK G (sv r v) (onW (sv r) w) := by
  intro ρ t
  rw [w_comp,ss]
  have e := congrFun (ss r ρ) v
  rw [show sv ρ (sv r v) = sv (fun i => sub ρ (r i)) v from e]
  exact a _ t

theorem outSub (f x : V A) (k : Bool) (ρ : A → T B) :
    out k (sv ρ f) (sv ρ x) = sv ρ (out k f x) := by
  induction f using Quotient.inductionOn with
  | _ y =>
    induction x using Quotient.inductionOn with
    | _ z => cases k <;> rfl

theorem OK.wrapped {v : V A} {w : W A} (h : OK G v w) (k : Bool) (x : V A) :
    OK G (out k v x) (wrap k v x w) := by
  intro ρ t
  rw [w_wrap,wrap]
  exact .start (outSub v x k ρ) ((h ρ _).append (.stop (.nil _)))

def Fit (G : Ledger) {A : Type} : Tree A → Prop
 | var w i => OK G (val (T.var i)) w
 | app w f x => OK G (val (T.app (strip f) (strip x))) w ∧ Fit G f ∧ Fit G x
 | lam w b => OK G (val (T.lam (strip b))) w ∧ Fit G b

theorem Fit.pref {w : W A} (h : Fit G m) (g : OK G (val (strip m)) w) : Fit G (pre w m) := by
  cases m with
  | var => exact g.add h
  | lam | app => exact ⟨g.add h.1,h.2⟩

theorem Fit.renamed (h : Fit G m) (r : A → B) : Fit G (rename r m) := by
  induction m generalizing B with
  | var => exact OK.r h r
  | lam _ _ ih => rw [rename,Fit,stripRen]; exact ⟨h.1.r r,ih h.2 _⟩
  | app _ _ _ l k => rw [rename,Fit,stripRen,stripRen]; exact ⟨h.1.r r,l h.2.1 _,k h.2.2 _⟩

theorem Fit.substituted (h : Fit G m) {r : A → Tree B} (e : ∀ i, Fit G (r i)) :
    Fit G (put r m) := by
  induction m generalizing B with
  | var _ i => exact (e i).pref (OK.subs h (base r))
  | lam _ _ ih =>
    rw [put,Fit,stripPut,baseInc]
    refine ⟨h.1.subs (base r),ih h.2 ?_⟩
    intro i
    cases i with
    | none => exact emptyOK _
    | some j => exact (e j).renamed some
  | app _ _ _ l k =>
    rw [put,Fit,stripPut,stripPut]
    exact ⟨h.1.subs (base r),l h.2.1 e,k h.2.2 e⟩

theorem goodFire {a b : W A} {f : Tree (Option A)} {x : Tree A}
    (h : Fit G (app a (lam b f) x)) : Fit G (fire a b f x) := by
  have g : OK G (val (T.lam (strip f))) b := h.2.1.1
  have ga : OK G (val (strip x)) (event true b f x) := g.wrapped true (val (strip x))
  have u := h.2.2.pref ga
  have good : ∀ i, Fit G (fill (pre (event true b f x) x) i) := by
    intro i
    cases i with
    | none => exact u
    | some => exact emptyOK _
  apply Fit.pref (Fit.substituted h.2.1.2 good)
  rw [stripPut,baseFill,stripPre,← val_eq Beta.root]
  exact h.1.add (g.wrapped false (val (strip x)))

theorem Step.keeps (s : Step m n) (h : Fit G m) : Fit G n := by
  induction s with
  | atom => exact h
  | under _ r ih =>
    refine ⟨?_,ih h.2⟩
    rw [← val_eq (Beta.lam r.plain.sound)]
    exact h.1
  | pair _ r t l k =>
    refine ⟨?_,l h.2.1,k h.2.2⟩
    rw [← val_eq (Beta.app r.plain.sound t.plain.sound)]
    exact h.1
  | root _ _ r t l k =>
    apply goodFire
    refine ⟨?_,⟨?_,l h.2.1.2⟩,k h.2.2⟩
    · rw [strip,← val_eq (Beta.app (.lam r.plain.sound) t.plain.sound)];exact h.1
    · rw [← val_eq (Beta.lam r.plain.sound)];exact h.2.1.1

theorem Run.keeps (s : Run m n) (h : Fit G m) : Fit G n := by
  induction s with
  | refl => exact h
  | cons r _ ih => exact ih (r.keeps h)
#print axioms goodFire
#print axioms Step.keeps
#print axioms Run.keeps
-- Each source position has its own scope, one entire subterm, and two words.
structure Source where
  scope : Type
  term : T scope
  history : Bundle scope

def ledger (src : Nat → Source) : Ledger :=
  fun z v p => ∃ ρ : (src z).scope → Closed,
    v = val (sub ρ (src z).term) ∧ p = boxMap (sv ρ) (src z).history

theorem initSlot (src : Nat → Source) (z : Nat) :
    OK (ledger src) (val (src z).term) [.slot z (val (src z).term) (src z).history] :=
  slotOK (fun ρ => ⟨ρ,rfl,rfl⟩)

def label {A : Type} : Tree A → W A
 | var w _ | lam w _ | app w _ _ => w

inductive At : {A : Type} → Tree A → Q → W Empty → Prop
 | here {A : Type} (x : Tree A) (ρ : A → Closed) :
     At x (sv ρ (val (strip x))) (onW (sv ρ) (label x))
 | down {A : Type} {v : Q} {w : W Empty} {x : Tree (Option A)} (l : W A) :
     At x v w → At (lam l x) v w
 | fn {A : Type} {v : Q} {w : W Empty} {x : Tree A} (l : W A) (y : Tree A) :
     At x v w → At (app l x y) v w
 | arg {A : Type} {v : Q} {w : W Empty} {y : Tree A} (l : W A) (x : Tree A) :
     At y v w → At (app l x y) v w

theorem At.valid {v : Q} {w : W Empty} (a : At m v w) (h : Fit G m) :
    Read G [v] w [v] := by
  induction a with
  | here x ρ =>
    cases x with
    | var => exact h ρ []
    | lam | app => exact h.1 ρ []
  | down _ _ ih => exact ih h.2
  | fn _ _ _ ih => exact ih h.2.1
  | arg _ _ _ ih => exact ih h.2.2

-- The stack can be calculated from the prefix alone without any admissibility test.
def scan (s : List Q) : W Empty → List Q
 | [] => s
 | .mark _ f _ :: rest => scan (f::s) rest
 | .close :: rest => scan s.tail rest
 | _ :: rest => scan s rest

theorem Read.scanEq {s t : List Q} {w : W Empty} (h : Read G s w t) : scan s w = t := by
  induction h with
  | nil => rfl
  | leaf _ ih | bundle _ _ ih | start _ _ ih | stop _ ih => exact ih

theorem slotFound {s t : List Q} {w a b : W Empty} {z : Nat} {v : Q} {p : Bundle Empty}
    (h : Read G s w t) (split : w = a ++ .slot z v p :: b) :
    (∃ trail, scan s a = v::trail) ∧ G z v p := by
  subst w
  obtain ⟨_,l,r⟩ := h.cut
  cases r with
  | bundle g _ => exact ⟨⟨_,l.scanEq⟩,g⟩

-- A given surviving occurrence has a SINGLE closing substitution for both views.
theorem coupled (src : Nat → Source) (r : Run m n) (initial : Fit (ledger src) m)
    {q v : Q} {w a b : W Empty} {z : Nat} {p : Bundle Empty}
    (node : At n q w) (split : w = a ++ .slot z v p :: b) :
    ∃ (ρ : (src z).scope → Closed) (tail : List Q),
      v = val (sub ρ (src z).term) ∧ scan [q] a = v :: tail ∧
      ∀ bit, Run (view bit m) (view bit n) ∧
        showW bit w = showW bit a ++
          (((src z).history bit).map (plainMap (sv ρ))).map fromPlain ++ showW bit b := by
  obtain ⟨⟨tail,e⟩,ρ,g,rfl⟩ := slotFound (node.valid (r.keeps initial)) split
  refine ⟨ρ,tail,g,e,fun i => ⟨r.viewed i,?_⟩⟩
  rw [split,show_add,List.append_assoc]
  rfl

#print axioms initSlot
#print axioms coupled
end RecordCall
namespace Chrono
-- E d is the number of tracked activations through the first d blocks.
-- The target N d = 8*d + l may be met and subsequently lost.
theorem crossing (E : Nat → Nat) (j l : Nat) (start : E 0 < l)
    (last : 8*j+l ≤ E j) :
    ∃ d, 0<d ∧ d≤j ∧ E (d-1) < 8*(d-1)+l ∧
      ∀ a, d≤a → a≤j → 8*a+l ≤ E a := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : 8*j+l ≤ E j
    · obtain ⟨d,h1,h2,h3,h4⟩ := ih h
      refine ⟨d,h1,by omega,h3,fun a low hi => ?_⟩
      by_cases endpt : a=j+1
      · rw [endpt]; exact last
      · exact h4 a low (by omega)
    · exact ⟨j+1,by omega,by omega,by simpa using Nat.lt_of_not_ge h,fun a low hi =>
        by have : a=j+1 := by omega
           rw [this]; exact last⟩

-- There are nine consecutive activations ending at the specified phase
-- in one block. The subsequent lower bounds hold simultaneously for every h.
theorem sustained {E : Nat → Nat} {j l p : Nat} (start : E 0 < l)
    (last : 8*j+l ≤ E j) (cap : ∀ i, i<j → E (i+1) ≤ E i+p) :
    ∃ d N, 0<d ∧ d≤j ∧ E (d-1)+9 ≤ N ∧ N ≤ E d ∧ N%8=l%8 ∧
      (∀ h, d+h ≤ j → N+8*h ≤ E (d+h)) ∧
      (p=9 → E d=N ∧ E d=E (d-1)+9 ∧
        (d<j → E d+8 ≤ E (d+1))) := by
  obtain ⟨d,pos,lim,pre,post⟩ := crossing E j l start last
  have cur := post d (Nat.le_refl _) lim
  have one := cap (d-1) (by omega)
  rw [Nat.sub_add_cancel pos] at one
  refine ⟨d, 8*d+l,pos,lim,by omega,cur,by omega,?_,?_⟩
  · intro h bound
    have := post (d+h) (by omega) bound
    omega
  · intro nine
    refine ⟨by omega,by omega,fun lt => ?_⟩
    have := post (d+1) (by omega) lt
    omega

-- Leave space at the end for w more blocks, and get many levels per residue.
theorem residue {s b w p j : Nat} {E : Nat → Nat}
    (cap : ∀ i, i<j → E (i+1) ≤ E i+p)
    (count : 8*(j+b) ≤ E j+7) (low : 1 ≤ s)
    (room : w*p+7+s ≤ 8*b) (zero : E 0=0) :
    ∃ d N, 0<d ∧ d+w≤j ∧ E (d-1)+9 ≤ N ∧ N ≤ E d ∧ N%8=s%8 ∧
      (∀ h, d+h ≤ j → N+8*h ≤ E (d+h)) ∧
      (p=9 → E d=N ∧ E d=E (d-1)+9 ∧
        (d<j → E d+8 ≤ E (d+1))) := by
  have bound : 8*j+s ≤ E j := by omega
  obtain ⟨d,hd,hj,hpre,hpost⟩ := crossing E j s (by omega) bound
  have step (i : Nat) (lim : j-w ≤ i) (hi : i ≤ j) : 8*i+s ≤ E i := by
    have diff : E j ≤ E i+(j-i)*p := by
      suffices h : ∀ k, i+k ≤ j → E (i+k) ≤ E i+k*p by
        have := h (j-i) (by omega)
        rw [Nat.add_sub_of_le hi] at this
        exact this
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro h
        have := cap (i+k) (by omega)
        have := ih (by omega)
        rw [Nat.succ_mul, ← Nat.add_assoc]
        omega
    have := Nat.mul_le_mul_right p (show j-i≤w by omega)
    omega
  have dl : d+w≤j := by
    apply Classical.byContradiction
    intro h
    have := step (d-1) (by omega) (by omega)
    omega
  have cur := hpost d (Nat.le_refl _) hj
  have one := cap (d-1) (by omega)
  rw [Nat.sub_add_cancel hd] at one
  refine ⟨d,8*d+s,hd,dl,by omega,cur,by omega,?_,?_⟩
  · intro h bound'
    have := hpost (d+h) (by omega) bound'
    omega
  · intro nine
    refine ⟨by omega,by omega,fun lt => ?_⟩
    have := hpost (d+1) (by omega) lt
    omega
#print axioms sustained
#print axioms residue
end Chrono
namespace RecordCall
open FrontierResearch
abbrev CW := W Empty
def weight : Token Empty → Int
 | .close => -1
 | .mark .. => 1
 | _ => 0
def net (l : CW) : Int := (l.map weight).sum
@[simp] theorem nets (a b : CW) : net (a++b) = net a + net b := by
  simp [net]
@[simp] theorem netCons (a : Token Empty) (b : CW) : net (a::b) = weight a + net b := rfl
@[simp] theorem netZero : net [] = 0 := rfl

def balanced (w : CW) := net w=0 ∧ ∀ a b, w=a++b → 0 ≤ net a
def whole (w : CW) := net w=0 ∧ ∀ a b : CW, w=a++b → a≠[] → b≠[] → 0 < net a
def clean (i : Bool) (t : Nat) (w : CW) :=
  ∀ c ∈ w, ∀ v rest, showOne i c ≠ .site t v :: rest
def valid (i : Bool) (w : CW) :=
  ∀ c ∈ w, match c with
    | .slot _ _ p => balanced ((p i).map fromPlain)
    | _ => True

theorem noTag {i : Bool} {t : Nat} {w : CW} (cl : clean i t w) (v : Q) (rest : CW) :
    showW i w ≠ .site t v :: rest := by
  induction w with
  | nil => simp
  | cons c w ih =>
    change showOne i c ++ showW i w ≠ _
    have nc := cl c (by simp)
    have h := ih (fun d hd => cl d (List.mem_cons_of_mem _ hd))
    cases e : showOne i c with
    | nil => exact h
    | cons x xs =>
      intro bad
      have ex : x = .site t v := (List.cons.inj bad).1
      subst x
      exact nc v xs e

theorem locate {i : Bool} {w : CW} {x : Token Empty} {a b : CW}
    (cut : showW i w = a ++ x :: b) :
    ∃ (l r : CW) (c : Token Empty) (u v : CW),
      w=l++c::r ∧ showOne i c=u++x::v ∧ a=showW i l++u ∧ b=v++showW i r := by
  induction w generalizing a with
  | nil => simp [showW] at cut
  | cons c w ih =>
    change showOne i c ++ showW i w = _ at cut
    rcases List.append_eq_append_iff.mp cut with ⟨mid,l,r⟩ | ⟨mid,l,r⟩
    · obtain ⟨u,v,k,p,q,e,g,f,h⟩ := ih r
      exact ⟨c::u,v,k,p,q,by rw [e];rfl,g,by simp [l,f,showW],h⟩
    · cases mid with
      | nil =>
        obtain ⟨u,v,k,p,q,e,g,f,h⟩ := ih (a:=[]) (by simpa using r.symm)
        exact ⟨c::u,v,k,p,q,by rw [e];rfl,g,by simp [showW] at f; simp [showW,l,f];exact f.1,h⟩
      | cons y ys =>
        obtain ⟨e,h⟩ := List.cons.inj r
        subst y
        exact ⟨[],w,c,a,ys,rfl,l,rfl,h⟩

theorem stays {u v w b r : CW} {x : Token Empty} (bal : balanced (u++x::v))
    (prim : whole (x::w)) (rem : w++b = v++r) :
    ∃ k, v=w++k ∧ b=k++r := by
  rcases List.append_eq_append_iff.mp rem with g|⟨k,h,k'⟩
  · exact g
  cases k with
  | nil => exact ⟨[],by simpa using h.symm,by simpa using k'.symm⟩
  | cons a t =>
    have e := prim.2 (x::v) (a::t) (by rw [h];rfl) (by simp) (by simp)
    have := bal.2 u (x::v) rfl
    have q := bal.1
    rw [nets] at q
    omega

theorem opening {i : Bool} {t : Nat} {w a b d : CW} {k : Bool} {f x v : Q}
    (cl : clean i t w) (va : valid i w)
    (cut : showW i w = a ++ .mark k f x :: .site t v :: (d++b))
    (prim : whole (.mark k f x :: .site t v :: d)) :
    ∃ (l r : CW) (z : Nat) (y : Q) (p : Bundle Empty) (u j : CW),
      w=l++.slot z y p::r ∧
      (p i).map fromPlain = u ++ (.mark k f x :: .site t v :: d) ++ j ∧
      a=showW i l++u ∧ b=j++showW i r := by
  obtain ⟨l,r,c,u,m,e,g,h,o⟩ := locate cut
  have hc : c ∈ w := by simp [e]
  have no : m≠[] := by
    intro em
    rw [em,List.nil_append] at o
    have cr : clean i t r := by
      intro c hh
      apply cl c
      simp [e,hh]
    exact noTag cr v (d++b) o.symm
  have big : 1 < (showOne i c).length := by
    rw [g,List.length_append,List.length_cons]
    have : 0 < m.length := by cases m <;> simp_all
    omega
  cases c with
  | site | mark | close => simp [showOne] at big
  | slot z y p =>
    have bal := va _ hc
    change balanced (showOne i (.slot z y p)) at bal
    rw [g] at bal
    obtain ⟨j,hj,bj⟩ := stays bal (w:=.site t v::d) (b:=b) prim o
    exact ⟨l,r,z,y,p,u,j,e,by rw [hj] at g;simpa [showOne] using g,h,bj⟩

theorem viewNet {i : Bool} {w : CW} (h : valid i w) : net (showW i w) = net w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have head := h c (by simp)
    have tail := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    change net (showOne i c ++ showW i w) = _
    rw [nets,tail,netCons]
    cases c with
    | site | mark | close => simp [showOne]
    | slot z v p =>
      have he : balanced ((p i).map fromPlain) := head
      simp only [showOne,he.1,weight]

-- The WHOLE specified bracket comes from a single slot. Only the FIRST CHILD
-- is tested for the tag. No separate matching of the children inside d.
theorem oneHost {A : Type} {m n : Tree A}
    (src : Nat → Source) (r : Run m n) (initial : Fit (ledger src) m)
    {i : Bool} {t : Nat} {w a b d : CW} {k : Bool} {q f x v : Q}
    (node : At n q w)
    (cl : clean i t w) (va : valid i w) (ba : balanced (showW i w))
    (top : net a=0) (cut : showW i w = a ++ .mark k f x :: .site t v :: (d++b))
    (prim : whole (.mark k f x :: .site t v :: d)) :
    ∃ (l r : CW) (z : Nat) (y : Q) (p : Bundle Empty) (u j : CW)
        (ρ : (src z).scope → Closed),
      w=l++.slot z y p::r ∧ net l=0 ∧ net u=0 ∧
      y=val (sub ρ (src z).term) ∧ p=boxMap (sv ρ) (src z).history ∧
      (p i).map fromPlain = u ++ (.mark k f x :: .site t v :: d) ++ j ∧
      a=showW i l++u ∧ b=j++showW i r ∧
      ∀ bit, showW bit w = showW bit l ++ (p bit).map fromPlain ++ showW bit r := by
  obtain ⟨l,h,z,y,p,u,j,e,g,pre,post⟩ := opening cl va cut prim
  have bal : balanced ((p i).map fromPlain) := va (.slot z y p) (by simp [e])
  have vu := bal.2 u ((.mark k f x :: .site t v :: d) ++ j) (by rw [g,List.append_assoc])
  have vl := ba.2 (showW i l) (showW i (.slot z y p :: h)) (by rw [e,show_add])
  rw [pre,nets] at top
  have ll : net l = 0 := by
    have vl' : valid i l := fun c h' => va c (by simp [e,h'])
    rw [← viewNet vl']
    omega
  obtain ⟨_,ρ,g1,g2⟩ := slotFound (node.valid (r.keeps initial)) e
  refine ⟨l,h,z,y,p,u,j,ρ,e,ll,by omega,g1,g2,g,pre,post,fun bit => ?_⟩
  rw [e,show_add,List.append_assoc]
  rfl
#print axioms opening
#print axioms oneHost
end RecordCall
namespace Chrono
-- a activations available in one written source, plus one idle choice.
theorem choices (a : Nat) : (a+1)^10 ≤ 2^(7*a+3) := by
  induction a with
  | zero => decide
  | succ a ih =>
    by_cases small : a=0
    · subst a; decide
    have d := Nat.pow_le_pow_left (show 2*(a+1+1)≤3*(a+1) by omega) 10
    rw [Nat.mul_pow,Nat.mul_pow] at d
    rw [show 7*(a+1)+3=7*a+3+7 by omega,Nat.pow_add]
    omega

def countChoices : List Nat → Nat
 | [] => 1
 | a::r => (a+1)*countChoices r
def cost : List Nat → Nat
 | [] => 0
 | a::r => (7*a+3)+cost r

theorem packed (ls : List Nat) : (countChoices ls)^10 ≤ 2^(cost ls) := by
  induction ls with
  | nil => decide
  | cons a r ih =>
    rw [countChoices,cost,Nat.mul_pow,Nat.pow_add]
    exact Nat.mul_le_mul (choices a) ih

theorem spare (p : Nat) (nine : 9 ≤ p) : 19*p+16 ≤ 4*2^p := by
  induction p with
  | zero => omega
  | succ a ih =>
    by_cases h : a=8
    · subst a;decide
    have := ih (by omega)
    rw [Nat.pow_succ];omega

theorem budget {n i p b : Nat} {ls : List Nat}
    (size : cost ls+p≤n) (index : 2^n≤i+1) (half : b=i/2) (nine : 9≤p) :
    8*p*(countChoices ls)^10+7+11*p < 8*b := by
  have pos (l : List Nat) : 1 ≤ countChoices l := by
    induction l with
    | nil => exact Nat.le_refl 1
    | cons a r ih => exact Nat.mul_le_mul (show 1≤a+1 by omega) ih
  have minR := Nat.pow_le_pow_left (pos ls) 10
  rw [Nat.one_pow] at minR
  have small := Nat.pow_le_pow_right (show 0<2 by decide) size
  rw [Nat.pow_add] at small
  have bounds := Nat.mul_le_mul (packed ls) (spare p nine)
  rw [show 2^(cost ls)*(4*2^p)=4*(2^(cost ls)*2^p) by ac_rfl] at bounds
  rw [Nat.mul_add,Nat.mul_comm _ (19*p),Nat.mul_assoc] at bounds
  have extra := Nat.mul_le_mul_left (11*p) minR
  rw [Nat.mul_one,Nat.mul_assoc] at extra
  rw [Nat.mul_assoc 8 p]
  omega

-- A bounded potential on the overlapping ten-block states is impossible.
theorem walk {W E : Nat → Nat} (j J p b cap : Nat)
    (lim : ∀ l, W l ≤ cap)
    (growth : 8*(j+b) ≤ E j+7) (trim : J≤j) (drop : E j ≤ E J+p)
    (low : E 10 ≤ 10*p) (room : cap+7+11*p < 8*b)
    (len : 10≤J)
    (edge : ∀ k, 10≤k → k<J → W k + E (k+1) ≤ W (k+1) + E k + 8) :
    False := by
  have telesc (k : Nat) (ge : 10≤k) (le : k≤J) :
      E k ≤ W k + E 10 + 8*(k-10) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : k=9
      · subst k;change E 10 ≤ W 10 + E 10 + 8*(10-10);omega
      have := edge k (by omega) le
      have := ih (by omega) (by omega)
      omega
  have := telesc J len (Nat.le_refl _)
  have := lim J
  omega
#print axioms packed
#print axioms budget
#print axioms walk
end Chrono

```
