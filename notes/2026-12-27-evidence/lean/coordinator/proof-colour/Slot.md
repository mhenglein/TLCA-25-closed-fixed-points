# Slot.lean

Historical Lean input for coordinator/proof-colour. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Recurrence

/- Question: in the two histories of powers.md, can a free variable
   hide in one presentation and appear visibly in the other?
   Check actual raw untyped syntax, including the half-used dummy
   argument. No hypothesis about the dynamics of terms in slots. -/
namespace PowerTest
open FrontierResearch FrontierResearch.T
set_option autoImplicit false
variable {A B C : Type} {s t x y : T A} {b : Bool}

def wrap (x : T (Option A)) : T A := lam (ren some (lam x))
theorem wrapRen (x : T (Option A)) (f : A → B) :
    ren f (wrap x) = wrap (ren (Option.map f) x) := by
  unfold wrap
  rw [ren,renRen]
  change lam (ren (fun z => some (f z)) (lam x)) = _
  rw [← renRen]
  rfl
theorem wrapSub (x : T (Option A)) (f : A → T B) :
    sub f (wrap x) = wrap (sub (up f) x) := by
  unfold wrap
  rw [sub,subRen]
  change lam (sub (fun z => ren some (f z)) (lam x)) = _
  rw [← renSub]
  rfl

theorem readWrap {s : T (Option A)} (h : Par (wrap s) y) :
    ∃ t, Par s t ∧ y = wrap t := by
  cases h with
  | lam a =>
    obtain ⟨_,u,rfl⟩ := Recurrence.unrenameStep (lam s) a
    cases u with
    | lam v => exact ⟨_,v,rfl⟩


def above (v : A → Prop) : Option A → Prop
 | none => True
 | some a => v a
def prior (v : A → Prop) : Option A → Prop
 | none => False
 | some a => v a

def Enough {A : Type} (v : A → Prop) : T A → Prop
 | var a => v a
 | app t u => Enough v t ∧ Enough v u
 | lam t => Enough (above v) t

variable {v c d : A → Prop} {w h : B → Prop}

theorem Enough.shift (e : Enough v x) (r : A → B) (k : ∀ a, v a → w (r a)) :
    Enough w (ren r x) := by
  induction x generalizing B with
  | var a => exact k _ e
  | app _ _ l m => exact ⟨l e.1 r k,m e.2 r k⟩
  | lam _ l =>
    change Enough (above w) _
    apply l e
    rintro (_|a)
    · exact fun _ => trivial
    · exact k a

theorem Enough.inst (e : Enough v x) (r : A → T B) (k : ∀ a, v a → Enough w (r a)) :
    Enough w (sub r x) := by
  induction x generalizing B with
  | var a => exact k _ e
  | app _ _ l m => exact ⟨l e.1 r k,m e.2 r k⟩
  | lam _ l =>
    change Enough (above w) _
    apply l e
    rintro (_|a)
    · exact fun _ => trivial
    · exact fun p => (k a p).shift some (fun _ q => q)

theorem Enough.further (e : Enough v x) (k : Par x y) : Enough v y := by
  induction k with
  | var => exact e
  | app _ _ l m => exact ⟨l e.1,m e.2⟩
  | lam _ l => exact l e
  | root _ _ l m =>
    refine (l (v:=above v) e.1).inst _ ?_
    rintro (_|a)
    · exact fun _ => m e.2
    · exact fun p => p

theorem Enough.wrap {x : T (Option A)} (e : Enough (above v) x) :
    Enough v (PowerTest.wrap x) := by
  exact Enough.shift (v:=v) (x:=lam x) e some (fun _ p => p)

-- A packet leaf below over-approximates every P(a) P(b).
-- The last argument of its lambda body must be x x.
inductive Form (marked : Bool) : {V : Type} → (V → Prop) → (V → Prop) → T V → Prop where
 | var {V} {v c : V → Prop} {a : V} : v a → Form marked v c (var a)
 | abs {V} {v c : V → Prop} {x : T (Option V)} :
     Form marked (above v) (prior c) x → Form marked v c (wrap x)
 | call {V} {v c : V → Prop} {x y s : T V} :
     Form marked v c x → Enough c s → Form marked v c y → Form marked v c (app (app x s) y)
 | pause {V} {v c : V → Prop} {x : T (Option V)} {y : T V} :
     Form marked (above v) (prior c) x → Form marked v c y → Form marked v c (app (lam x) y)
 | leaf {V} {v c : V → Prop} {x : T (Option V)} {y : T V} :
     marked = true → Form marked v c (app (lam (app x (app (var none) (var none)))) y)

theorem Form.shift (p : Form b v c x) (r : A → B)
    (k : ∀ a, v a → w (r a)) (j : ∀ a, c a → h (r a)) :
    Form b w h (ren r x) := by
  induction p generalizing B with
  | var e => exact .var (k _ e)
  | abs _ ih =>
    rw [wrapRen]
    refine .abs (ih _ ?_ ?_)
    · rintro (_|a) p
      · trivial
      · exact k a p
    · rintro (_|a) p
      · exact False.elim p
      · exact j a p
  | call _ e _ ih jh => exact .call (ih _ k j) (e.shift _ j) (jh _ k j)
  | pause _ _ ih jh =>
    refine .pause (ih _ ?_ ?_) (jh _ k j)
    · rintro (_|a) p
      · trivial
      · exact k a p
    · rintro (_|a) p
      · exact False.elim p
      · exact j a p
  | leaf e => exact .leaf e

theorem Form.inst (p : Form b v c x) (r : A → T B)
    (k : ∀ a, v a → Form b w h (r a)) (j : ∀ a, c a → Enough h (r a)) :
    Form b w h (sub r x) := by
  induction p generalizing B with
  | var e => exact k _ e
  | abs _ ih =>
    rw [wrapSub]
    refine .abs (ih _ ?_ ?_)
    · rintro (_|a) p
      · exact .var trivial
      · exact (k a p).shift some (fun _ q => q) (fun _ q => q)
    · rintro (_|a) p
      · exact False.elim p
      · exact (j a p).shift some (fun _ q => q)
  | call _ e _ ih jh => exact .call (ih _ k j) (e.inst _ j) (jh _ k j)
  | pause _ _ ih jh =>
    refine .pause (ih _ ?_ ?_) (jh _ k j)
    · rintro (_|a) p
      · exact .var trivial
      · exact (k a p).shift some (fun _ q => q) (fun _ q => q)
    · rintro (_|a) p
      · exact False.elim p
      · exact (j a p).shift some (fun _ q => q)
  | leaf e => exact .leaf e

theorem Form.plugAt {u : T (Option A)} (e : Form b (above v) (prior c) u)
    (a : Form b v c t) : Form b v c (sub (plug t) u) := by
  refine e.inst _ ?_ ?_
  · rintro (_|z) p
    · exact a
    · exact .var p
  · rintro (_|z) p
    · exact False.elim p
    · exact p

theorem Form.peel {x : T (Option A)} (h : Form b v c (wrap x)) :
    Form b (above v) (prior c) x := by
  unfold wrap at h
  generalize he : ren some (lam x) = z at h
  cases h with
  | @abs _ _ _ t e =>
    have q := congrArg (sub (plug (lam (T.var none)))) he
    rw [cancel,cancel] at q
    rw [T.lam.inj q]
    exact e

theorem Form.further (e : Form false v c x) (k : Par x y) : Form false v c y := by
  induction e with
  | var p => cases k; exact .var p
  | abs _ ih =>
    obtain ⟨_,u,rfl⟩ := readWrap k
    exact .abs (ih u)
  | pause _ _ ih jh =>
    cases k with
    | app a j =>
      cases a with
      | lam u => exact .pause (ih u) (jh j)
    | root u j => exact (ih u).plugAt (jh j)
  | @call V v c x y s a e _ ih jh =>
    cases k with
    | app u j =>
      cases u with
      | app u b => exact .call (ih u) (e.further b) (jh j)
      | root u _ =>
        cases a with
        | @abs _ _ _ l _ =>
          obtain ⟨_,p,rfl⟩ := Recurrence.unrenameStep (lam l) u
          rw [cancel]
          cases p with
          | lam _ =>
            have f := ih (Par.lam u)
            exact .pause f.peel (jh j)
  | leaf e => contradiction

theorem Form.down (p : Form false v c x) (k : Red x y) : Form false v c y := by
  induction k with
  | refl => exact p
  | step a _ ih => exact ih (p.further a)

theorem Form.tail (e : Form false v c (app x y)) : Form false v c y := by
  cases e with
  | call _ _ a => exact a
  | pause _ a => exact a
  | leaf h => contradiction

theorem Form.bare {u t : A} (e : Form b v c (app (T.var u) (T.var t))) : False := by
  cases e

theorem Form.noLeaf {a : T (Option A)}
    (e : Form false v c (app (lam (app a (app (T.var none) (T.var none)))) y)) : False := by
  cases e with
  | pause u _ => exact u.tail.bare
  | leaf h => contradiction

theorem Form.two {v' c' : A → Prop} (p : Form true v c x) (q : Form false v' c' x)
    (l : ∀ a, v a → d a) (r : ∀ a, c' a → d a) : Enough d x := by
  induction p with
  | var h => exact l _ h
  | abs _ ih =>
    refine Enough.wrap (ih q.peel ?_ ?_)
    · rintro (_|a) h
      · trivial
      · exact l a h
    · rintro (_|a) h
      · exact False.elim h
      · exact r a h
  | call _ _ _ ih jh =>
    cases q with
    | call a b c =>
      have s := b.inst T.var (w:=d) (fun a h => r a h)
      rw [subId] at s
      exact ⟨⟨ih a l r,s⟩,jh c l r⟩
  | pause _ _ ih jh =>
    cases q with
    | pause a s =>
      refine ⟨ih a ?_ ?_,jh s l r⟩
      · rintro (_|a) h
        · trivial
        · exact l a h
      · rintro (_|a) h
        · exact False.elim h
        · exact r a h
    | leaf h => contradiction
  | leaf => exact False.elim q.noLeaf

#print axioms Form.inst
#print axioms Form.down
#print axioms Form.two

end PowerTest


```
