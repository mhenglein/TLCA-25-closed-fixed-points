# one-field.lean

Historical Lean input for coordinator/a7. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch
namespace A7
open FrontierResearch FrontierResearch.T
set_option autoImplicit false
variable {A : Type}
-- Work with the surrounding list binder already open. Only one hole.
inductive Shell : (T A → T A) → Prop where
  | hole : Shell (fun x => x)
  | left {c : T A → T A} (r : T A) : Shell c → Shell (fun x => app (c x) r)
  | right {c : T A → T A} (l : T A) : Shell c → Shell (fun x => app l (c x))
structure Field (A : Type) where
  head : Nat → T A
  term : Nat → T A
  wrap : T A
  print : Nat → T A
  back : T A
namespace Field
variable (f : Field A)
def top (i : Nat) (x : T A) := app (f.head i) (app f.wrap x)
def item (i : Nat) (x : T A) := app (f.top i x) (f.term i)
def grow (i : Nat) (x y : T A) :=
  app (f.top i x) (app (f.item (i+1) y) (f.term i))
theorem oneField (X : T A) (pay : Nat → T A)
    (front : ∀ i w, Red (f.item i w) (f.grow i (f.print i) w))
    (rear : ∀ i w, Red (f.item i w) (f.grow i w f.back))
    (delivery : ∀ i, Red (f.print i) (pay i)) (first : Red f.back X)
    (j i : Nat) :
    ∃ c : T A → T A, Shell c ∧ (∀ w, Red (f.item i w) (c w)) ∧
      Red (f.item i X) (c (pay (i+j))) := by
  induction j generalizing i with
  | zero =>
    refine ⟨fun z => f.grow i z X, .left _ (.right _ (.right _ .hole)), ?_, ?_⟩
    · intro w
      exact (rear i w).trans (.app .refl (.app
        (.app (.app .refl (.app .refl first)) .refl) .refl))
    · exact (front i X).trans (.app (.app .refl (.app .refl (delivery i))) .refl)
  | succ j ih =>
    obtain ⟨c,s,r,p⟩ := ih (i+1)
    rw [show i+1+j = i+j.succ by omega] at p
    refine ⟨fun z => app (f.top i (f.print i)) (app (c z) (f.term i)),
      .right _ (.left _ s), ?_, ?_⟩
    · intro w
      exact (front i w).trans (.app .refl (.app (r w) .refl))
    · exact (front i X).trans (.app .refl (.app p .refl))
end Field
-- 'bad' denotes a source call, with all mismatching labels allowed.
-- 'field' denotes the field around such a source.
theorem exclude (bad field : T A → Prop) (readAt : T A → Nat → Prop)
    (fire : ∀ u n, bad u → readAt u n → ∃ w, field w ∧ readAt w n)
    (zero : ∀ w, field w → ¬ readAt w 0)
    (strip : ∀ w n, field w → readAt w (n+1) → ∃ u, bad u ∧ readAt u n)
    (n : Nat) (u : T A) (hu : bad u) : ¬ readAt u n := by
  induction n generalizing u with
  | zero =>
    intro h
    obtain ⟨w,hw,r⟩ := fire u 0 hu h
    exact zero w hw r
  | succ n ih =>
    intro h
    obtain ⟨w,hw,r⟩ := fire u (n+1) hu h
    obtain ⟨v,hv,s⟩ := strip w n hw r
    exact ih v hv s
#print A7.Field.oneField
#print axioms A7.Field.oneField
#print axioms A7.exclude
end A7

```
