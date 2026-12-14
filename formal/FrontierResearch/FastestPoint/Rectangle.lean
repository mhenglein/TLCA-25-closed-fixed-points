import FrontierResearch.FastestPoint.Prepare

/-! The two diagonal maxima are equal. A common time bound on
    opposite corners suffices, regardless of the cost of the Ω witness. -/
namespace FrontierResearch.FastestPoint.Rectangle
open T BohmView BohmSeed Bohm Directed.Budget VisibleRecursion VisibleRecursion.Time Prepare
open Injective (it itSub itAdd itCongr box fst snd subBox boxCongr fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F G S X Y Z H : Closed} {v : View Empty} {i j k n p h : Nat}

variable {X' Y' : Closed} {e : T Bool}

def holdLeft (X : Closed) (e : T Bool) := sub (fill (closedIn X) (var false)) e
def holdRight (Y : Closed) (e : T Bool) := sub (fill (var false) (closedIn Y)) e

theorem leftFill (X Y : Closed) (e : T Bool) :
    act (holdLeft X e) Y = sub (fill X Y) e := by
  rw [act,holdLeft,subFill,closedSub,closedSelf]; rfl

theorem rightFill (X Y : Closed) (e : T Bool) :
    act (holdRight Y e) X = sub (fill X Y) e := by
  rw [act,holdRight,subFill,closedSub,closedSelf]; rfl

def pairHole (F : Closed) (k : Nat) (e : T Bool) :=
  sub (fill (hole F k) (it (closedIn F) k (var true))) e

theorem bothFill (F : Closed) (k : Nat) (e : T Bool) (s : Bool → Closed) :
    sub s (pairHole F k e) = sub (fill (it F k (s false)) (it F k (s true))) e := by
  rw [pairHole,subFill,fillHole,itSub,closedSub,closedSelf]; rfl

theorem expand (h : Reads (sub (fill (it F k Probes.loopZero) (it F k Probes.loopZero)) e) v)
    (X Y : Closed) : Reads (sub (fill (it F k X) (it F k Y)) e) v := by
  have z : Observes Empty.elim (pairHole F k e) v := by
    apply openBottom
    rw [bothFill]
    exact h
  have d := z.instantiate (s := fill X Y) (g := id) (fun i => nomatch i)
  rw [bothFill] at d
  exact d

def Image (F : Closed) (k : Nat) (X : Closed) := ∃ U, Beta (it F k U) X

theorem corners (h : Reads (sub (fill (it F k Probes.loopZero) (it F k Probes.loopZero)) e) v)
    (x : Image F k X) (x' : Image F k X') (y : Image F k Y) (y' : Image F k Y')
    (a : Within p (sub (fill X' Y) e) v) (b : Within p (sub (fill X Y') e) v) :
    Within p (sub (fill X Y) e) v := by
  obtain ⟨U,s⟩ := x
  obtain ⟨U',s'⟩ := x'
  obtain ⟨V,t⟩ := y
  obtain ⟨V',t'⟩ := y'
  have l : Reads (act (holdRight Y e) (it F k Probes.loopZero)) v := by
    rw [rightFill]
    exact Observes.beta (expand h _ V) (betaFill .refl t e)
  have r : Reads (act (holdLeft X e) (it F k Probes.loopZero)) v := by
    rw [leftFill]
    exact Observes.beta (expand h U _) (betaFill s .refl e)
  obtain ⟨_,q,w⟩ := free l s' s (by rwa [rightFill])
  obtain ⟨_,d,g⟩ := free r t' t (by rwa [leftFill])
  rw [rightFill] at w
  rw [leftFill] at g
  exact Grid.grid q d w g

theorem diagonal (h : Reads (sub (fill (it F k Probes.loopZero) (it F k Probes.loopZero)) e) v)
    (x : Image F k X) (x' : Image F k X') (y : Image F k Y) (y' : Image F k Y') :
    (Within p (sub (fill X' Y) e) v ∧ Within p (sub (fill X Y') e) v) ↔
    (Within p (sub (fill X Y) e) v ∧ Within p (sub (fill X' Y') e) v) :=
  ⟨fun w => ⟨corners h x x' y y' w.1 w.2,corners h x' x y' y w.2 w.1⟩,
   fun w => ⟨corners h x' x y y' w.1 w.2,corners h x x' y' y w.2 w.1⟩⟩

end FrontierResearch.FastestPoint.Rectangle
