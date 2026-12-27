# Value.lean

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

```
