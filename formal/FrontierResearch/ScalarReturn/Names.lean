import FrontierResearch.ScalarReturn.Stream

/-! Finite certificates at the two or four prescribed observations. Only beta agreement is used to specialize a raw answer. -/
namespace FrontierResearch.ScalarReturn.Names
open T Factor Slots Projection SwapLabels RawChange RawChange.Ground RawChange.Colors
open RawChange.Patterns RawChange.Single _root_.FrontierResearch.ScalarReturn.Stream
local infixl:70 " ·ₗ " => T.app

variable {C M U V X Y x y : Closed} {s : Bool} {i j : Bool}
  {W : Nat → Closed} {f : Pos → Bool}

def First (C M : Closed) := ∀ u v, Beta (M ·ₗ out C u v) (label C u v)
def Allow (s i j : Bool) := s = true ∨ i = j
def Valid (s : Bool) (f : Pos → Bool) := ∀ p, Allow s (f p) (f (rev p))

def Hit (s : Bool) (C X x y : Closed) :=
  ∀ i j, Allow s i j → Principal X (color C i j) (label C x y) (hue C i j)

/-- A slot at one address either has a direct proof or is a datum
    with the first-label proof. These clauses need not coincide. -/
inductive Answer (s : Bool) (C X : Closed) : Closed → Prop where
  | direct {u v : Closed} :
      (∀ i j, Allow s i j → Principal X (color C i j) (enc u v) (color C i j)) →
      Answer s C X (enc u v)
  | data {u v : Closed} : Hit s C X u v → Answer s C X (out C u v)

theorem self (s : Bool) (C x y : Closed) : Answer s C (enc x y) (enc x y) :=
  .direct fun _ _ _ => insert _ _

theorem dataHit (d : First C M) (e : Beta (M ·ₗ X) (label C x y)) :
    Hit s C X x y := fun _ _ _ =>
  along (generated _) (context (generated _) M (insert _ _)) e (d _ _)

theorem pins (k : Realizes 1 C) (a : Answer s C X Y) (u : Allow s i j)
    (g : Beta X (color C i j)) : Beta Y (color C i j) := by
  cases a with
  | direct h => exact close g (h i j u)
  | data h =>
    have l := close g (h i j u)
    exact encCongr l (SwapLabels.reverse k l)

def turn (b : Bool) (Y : Closed) : Closed := if b then L ·ₗ Y else Y

theorem turnColor (k : Realizes 1 C) (g : Beta Y (color C i j)) :
    Beta (turn true Y) (color C j i) :=
  (Beta.app .refl g).trans (swapped k i j)

abbrev Addr := Pos ⊕ (Bool × Bool)
def bits (f : Pos → Bool) : Addr → Bool × Bool
  | .inl p => (f p, f (rev p))
  | .inr b => b

def Name (s : Bool) (C : Closed) (W : Nat → Closed) : Addr → Closed → Prop
  | .inl p, t => ∃ u, Answer s C (W p.1) u ∧ Beta t (turn p.2 u)
  | .inr b, t => Beta t (color C b.1 b.2)

def Fits (C : Closed) (W : Nat → Closed) (f : Pos → Bool) (n : Nat) :=
  ∀ i < n, Beta (W i) (paint C f (i,false))

def Used (n : Nat) : Addr → Prop
  | .inl p => p.1 < n
  | .inr _ => True

variable {a b : Addr} {n : Nat}

theorem force (k : Realizes 1 C) (v : Valid s f) (g : Fits C W f n)
    (l : Used n a) (h : Name s C W a X) :
    Beta X (color C (bits f a).1 (bits f a).2) := by
  rcases a with ⟨i,_|_⟩|b
  · obtain ⟨_,u,r⟩ := h
    exact r.trans (pins k u (v (i,false)) (g i l))
  · obtain ⟨_,u,r⟩ := h
    exact r.trans (turnColor k (pins k u (v (i,false)) (g i l)))
  · exact h

theorem colorInj (k : Realizes 1 C) {p q : Bool × Bool}
    (g : Beta (color C p.1 p.2) (color C q.1 q.2)) : p = q :=
  Prod.ext (testApart k _ _ _ _ g) (testApart k _ _ _ _
    ((swapped k _ _).symm.trans ((Beta.app .refl g).trans (swapped k _ _))))

def See (M : Closed) (b : Bool) (x : Closed) := if b then M ·ₗ x else x

theorem visible (k : Realizes 1 C) (d : First C M) (v : Valid s f) (g : Fits C W f n)
    (l : Used n a) (m : Used n b) (h : Name s C W a X) (w : Name s C W b Y)
    (o : Bool) (t : Beta (See M o X) (See M o Y)) : bits f a = bits f b := by
  have x := force k v g l h
  have y := force k v g m w
  apply colorInj k
  cases o with
  | false => exact x.symm.trans (t.trans y)
  | true =>
    have z := (d _ _).symm.trans ((Beta.app .refl x.symm).trans
      (t.trans ((Beta.app .refl y).trans (d _ _))))
    exact encCongr z (SwapLabels.reverse k z)

end FrontierResearch.ScalarReturn.Names
