# layer.lean

Historical Lean input for hourly/20261226-2316/phase. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace Phase

variable {X : Type}
-- The binder from this round is a label from the preceding round.
-- Left and right fields may each use several transfers of the current round.
inductive Hist : Nat → W X → Prop where
  | start (x : X) : Hist 0 (.leaf x)
  | keep {n w} : Hist n w → Hist (n+1) w
  | transfer {n l b r z} : Hist (n+1) l → Hist n b → Hist (n+1) r →
      Hist (n+1) (.cat l (.cat (.box z b) r))

theorem outer {w : W X} {n : Nat} (h : Hist n w) : ∃ c, Path w [] c := by
  induction h with
  | start x => exact ⟨x,.leaf x⟩
  | keep _ ih => exact ih
  | transfer _ _ _ _ _ hr =>
    obtain ⟨c,hc⟩ := hr
    exact ⟨c,.right (.right hc)⟩

theorem depth {w : W X} {n : Nat} (h : Hist n w) {s : List Bool} {x : X}
    (f : Path w s x) : s.length ≤ n := by
  induction h generalizing s with
  | start y => cases f; exact Nat.le_refl _
  | keep _ ih => exact Nat.le.step (ih f)
  | transfer _ _ _ il ib ir =>
    cases f with
    | left hl => exact il hl
    | right ht =>
      cases ht with
      | right hr => exact ir hr
      | left hb =>
        cases hb with
        | box hsub => exact Nat.succ_le_succ (ib hsub)

#print axioms outer
#print axioms depth
end Phase

namespace Phase
variable {X : Type}
-- The selected bracket is at outer level. Concatenation may add other material.
inductive Entry (a : Bool) (inner : W X) : W X → Prop where
  | here : Entry a inner (.box a inner)
  | left {l r} : Entry a inner l → Entry a inner (.cat l r)
  | right {l r} : Entry a inner r → Entry a inner (.cat l r)

theorem descend {a : Bool} {v w : W X} (e : Entry a v w)
    {s : List Bool} {x : X} (h : Path v s x) : Path w (a::s) x := by
  induction e with
  | here => exact .box h
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

structure Supply (old next : W X) where
  bm : W X
  mi : W X
  ml : W X
  md : W X
  dj : W X
  dr : W X
  ds : W X
  xHead : Entry true old bm
  mHead : Entry true bm mi
  iOut : Entry false mi ml
  lOut : Entry false ml md
  dOut : Entry false md dj
  dUse : Entry true md dj
  jOut : Entry false dj dr
  rOut : Entry false dr ds
  sUse : Entry true ds next

theorem inherited {v w : W X} (e : Supply v w) {s : List Bool} {x : X}
    (d : Bool) (h : Path v s x) : Path w (block d ++ s) x := by
  have hd : Entry d e.md e.dj := by cases d; exact e.dOut; exact e.dUse
  exact descend e.sUse (descend e.rOut (descend e.jOut (descend hd (descend e.lOut
    (descend e.iOut (descend e.mHead (descend e.xHead h)))))))

#print axioms inherited
end Phase

namespace Phase
variable {X U : Type}
theorem graphExcludes
    (a b : U → W X) (dest : U → X) (hb : ∀ u, Path (b u) [] (dest u))
    (p K m : Nat) (hm : 0 < m) (z : Nat → Bool)
    (P : X → Nat → Nat) (hp : ∀ x l, l < m → P x l ≤ K) (hc : certificate m z a dest P)
    (history : Nat → W X) (start : Hist p (history 0))
    (j r t i d N n : Nat)
    (links : ∀ k, k < j → ∃ w, history (k+1) = sub a w ∧ history k = sub b w)
    (old : Nat → W X) (q : Nat) (init : Hist q (old 0))
    (moves : ∀ k, k < t-1 → Supply (old k) (old (k+1)))
    (endpt : old (t-1) = history j) (choices : List Bool)
    (length : choices.length = t-1) (valid : allowedPrefix m z (demand choices))
    (cut : j < r) (floor : r+i+1 ≤ d+t)
    (hn : 11 ≤ n) (ha : p ≤ n) (hs : N ≤ n)
    (hk : K ≤ 16*N*p) (hh : d ≤ p) (hi : 2^n ≤ i+1) : False := by
  obtain ⟨bound,lb⟩ := graphToWord hm z a dest P hp hc
  obtain ⟨x,orig⟩ := outer init
  exact exclude a b dest hb (allowedPrefix m z) prefixClosed (potential m P) K p
    bound lb history (fun _ _ h => depth start h) j r t i d N n links old x orig
    (fun k h _ w => inherited (moves k h) w)
    endpt choices length valid cut floor hn ha hs hk hh hi

#print axioms graphExcludes
end Phase

```
