import FrontierResearch.TheoryReturn.Path

/-! Completeness in the other direction. Ground equations used under
    binders can be applied by closed application after abstracting the hole. -/
namespace FrontierResearch.TheoryReturn.Exact
open T Factor Slots Recurrence SuffixReturn Edge Path
open Bohm (closedIn closedSelf closedSub)
local infixl:70 " ·ₗ " => T.app

open RawChange.Ground (generated context along)
variable {g : Frame} {A : Type} {m n p q a b c d : T A} {k : Nat} {X Y : Closed}

def fill (t : T (Option A)) (X : Closed) := sub (plug (closedIn X)) t

def switch : Option (Option A) → Option (Option A)
  | none => some none
  | some none => none
  | some (some u) => some (some u)

theorem under (t : T (Option (Option A))) (X : Closed) :
    fill (lam (ren switch t)) X = lam (fill t X) := by
  unfold fill
  rw [sub,subRen]
  have e : (fun x : Option (Option A) => up (plug (closedIn X)) (switch x)) =
      plug (closedIn X) := by
    funext x
    rcases x with _|(_|v)
    · change ren some (closedIn X : T A) = closedIn X
      rw [BohmSeed.renAsSub,closedSub]
    · rfl
    · rfl
  rw [e]

inductive Inside (g : Frame) {A : Type} : T A → T A → Prop where
  | base {m n : T A} : Beta m n → Inside g m n
  | link {X Y : Closed} : Eqn g X Y → (t : T (Option A)) → Inside g (fill t X) (fill t Y)
  | trans {m n p : T A} : Inside g m n → Inside g n p → Inside g m p

theorem Inside.right (h : Inside g m n) (z : T A) : Inside g (m ·ₗ z) (n ·ₗ z) := by
  induction h with
  | base e => exact .base (.app e .refl)
  | link e t =>
    have j := Inside.link e (t ·ₗ ren some z)
    simp only [fill,sub,cancel] at j
    exact j
  | trans _ _ i j => exact .trans i j

theorem Inside.left (h : Inside g m n) (z : T A) : Inside g (z ·ₗ m) (z ·ₗ n) := by
  induction h with
  | base e => exact .base (.app .refl e)
  | link e t =>
    have j := Inside.link e (ren some z ·ₗ t)
    simp only [fill,sub,cancel] at j
    exact j
  | trans _ _ i j => exact .trans i j

theorem Inside.lift {s t : T (Option A)} (h : Inside g s t) : Inside g (lam s) (lam t) := by
  induction h with
  | base e => exact .base e.lam
  | link e w =>
    have j := Inside.link e (lam (ren switch w))
    rwa [under,under] at j
  | trans _ _ i j => exact .trans i j

theorem Inside.ground (h : Inside g X Y) : Eqn g X Y := by
  induction h with
  | base e => exact .base e
  | link e t =>
    unfold fill
    rw [closedSelf,closedSelf]
    exact along (generated _) (context (generated _) (lam t) e) .root .root
  | trans _ _ i j => exact .chain i j

theorem atCells {u v x y : Closed} (h : Eqn g (enc u v) (enc x y))
    (i : Lit u a) (j : Lit v b) (l : Lit x c) (s : Lit y d) :
    Inside g (enc a b) (enc c d) := by
  have beta {z : Closed} {t : T A} (e : Lit z t) : Beta (closedIn z) t := by
    obtain ⟨_,r,rfl⟩ := e
    exact weaken r.sound _
  exact .trans (.base (encCongr (beta i).symm (beta j).symm))
    (.trans (.link h (var none)) (.base (encCongr (beta l) (beta s))))

theorem mark (l : Shape a b m) (r : Shape c d n) (h : Slot g a b c d) : Inside g m n := by
  have j : Eqn g (enc g.a g.b) (enc g.c g.d) := .add ⟨rfl,rfl⟩
  have v : Eqn g (enc g.b g.a) (enc g.d g.c) :=
    along (generated _) (context (generated _) L j) (swap _ _) (swap _ _)
  refine .trans (.base (Bridge.shapeBeta l)) (.trans ?_ (.base (Bridge.shapeBeta r).symm))
  rcases h with (h|h)|(h|h)
  · exact atCells j h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact atCells v h.2.1 h.1 h.2.2.2 h.2.2.1
  · exact atCells (.flip j) h.2.2.1 h.2.2.2 h.1 h.2.1
  · exact atCells (.flip v) h.2.2.2 h.2.2.1 h.2.1 h.1

theorem single (h : Step g m n) : Inside g m n := by
  induction h with
  | v => exact .base .refl
  | ap _ _ l r => exact .trans (l.right _) (r.left _)
  | abs _ i => exact i.lift
  | mark i j s => exact mark i j s

theorem sound (h : Meet g k X Y) : Eqn g X Y := by
  obtain ⟨_,_,l,r,t⟩ := h
  refine along (generated _) ?_ l.sound.symm r.sound.symm
  clear l r
  induction t with
  | nil => exact .base .refl
  | cons e _ i => exact .chain (single e).ground i

theorem paths : Eqn g X Y ↔ ∃ k, Meet g k X Y :=
  ⟨extension,fun ⟨_,t⟩ => sound t⟩

end FrontierResearch.TheoryReturn.Exact
