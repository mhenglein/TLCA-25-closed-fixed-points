import FrontierResearch.AnchoredTags.Calls

/-! An escape computes the first slot indirectly, leaving the second one
literal for descent. Its operator passes neither branch of the unary test. -/
namespace FrontierResearch.AnchoredTags.Skew
open T Stages Slots Probe LiteralReturn
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {c : Stages.Data} {X Y P Q R u v x y : Closed}
local infixl:70 " ·ₗ " => T.app

open Calls (noId)
open Unary (Test)
open Factor (omegaTerm)
variable {B : Type}

def code (t : T A) := lam (var none ·ₗ ren some t)
def handler (V r : T A) := lam (ren some V ·ₗ (ren some r ·ₗ code (var none)))
def rhs (c : Data) (V r z : T A) :=
  enc (z ·ₗ handler V r) (sub (fun _ => r ·ₗ z) (template c 1))

theorem codeSub (s : A → T B) (t : T A) : sub s (code t) = code (sub s t) := by
  simp only [code,sub,Head.shift,up]

theorem handlerSub (s : A → T B) (V r : T A) :
    sub s (handler V r) = handler (sub s V) (sub s r) := by
  rw [handler,sub,sub,Head.shift,sub,Head.shift,codeSub]
  rfl

theorem rhsSub (s : A → T B) (c : Data) (V r z : T A) :
    sub s (rhs c V r z) = rhs c (sub s V) (sub s r) (sub s z) := by
  rw [rhs,encSub,sub,handlerSub,subSub]
  rfl

def body (c : Data) : Shorten.Template :=
  rhs c (ren some (ren some (op c 2))) (var (some none) ·ₗ var (some none)) (var none)

def K (c : Data) : Closed := lam (lam (body c))
def core (c : Data) := K c ·ₗ K c
def slot (c : Data) (z : Closed) := z ·ₗ handler (op c 2) (core c)
def pair (c : Data) (z : Closed) := enc (slot c z) (first c (core c ·ₗ z))
def point (c : Data) (i : Nat) := core c ·ₗ code (witness i)

theorem cut (c : Data) (z : Closed) :
    sub (plug z) (sub (up (plug (K c))) (body c)) = pair c z := by
  have compute (r V z : Closed) :
      sub (plug z) (sub (up (plug r)) (rhs c (ren some (ren some V))
        (var (some none) ·ₗ var (some none)) (var none))) = rhs c V (r ·ₗ r) z := by
    rw [rhsSub, Head.shift, cancel, rhsSub, cancel]
    change rhs c V (sub (plug z) (ren some r ·ₗ ren some r)) z = _
    rw [sub,cancel]
  rw [body,compute]
  change enc (slot c z) (sub (fun _ => core c ·ₗ z) (template c 1)) = _
  have e : (fun _ : Option Empty => core c ·ₗ z) = plug (core c ·ₗ z) := by
    funext x
    cases x with
    | none => rfl
    | some x => cases x
  rw [e,plugTemplate]
  rfl

theorem openK (c : Data) (z : Closed) :
    Red (core c ·ₗ z) (pair c z) := by
  rw [← cut]
  exact .step (WeakHead.Head.left WeakHead.Head.root).par (.step WeakHead.Head.root.par .refl)

theorem read (c : Data) (t : Closed) :
    Beta (slot c (code t)) (second c (core c ·ₗ code t)) := by
  apply Beta.trans Beta.root
  rw [sub,cancel]
  apply Beta.trans Beta.root
  rw [sub,cancel,sub,cancel,codeSub]
  exact applyOp c 2 _

theorem fixed (c : Data) (i : Nat) : Fixed (candidate c) (point c i) :=
  (candidateApply c _).trans ((encCongr (read c _).symm .refl).trans (openK c _).sound.symm)

theorem fails (c : Data) : ¬ Test c (core c) := by
  rintro (z | h)
  · exact z _ ((openK c omegaTerm).trans (Slots.unroll _ _))
  · obtain ⟨r,e⟩ := h (lam (ren some ident))
    have b := (openK c _).sound.symm.trans (e.trans (Slots.unroll _ _).sound.symm)
    have t : Beta (slot c (lam (ren some ident))) ident := by
      apply Beta.trans Beta.root
      rw [cancel]
      exact .refl
    exact noId ((recover b).1.symm.trans t)

theorem distinguish {z t : Closed} (h : Beta (code z) (code t)) : Beta z t := by
  have a (x : Closed) : Beta (code x ·ₗ ident) x := by
    apply Beta.trans Beta.root
    rw [sub,cancel]
    exact .root
  exact (a z).symm.trans ((Beta.app h .refl).trans (a t))

theorem avoids (x : Closed) (b : Beta (core c) (w ·ₗ w ·ₗ x)) : False := by
  have t : Beta (pair c ident) (enc x ident) :=
    (openK c ident).sound.symm.trans (.app b .refl)
  exact noId (recover t).2

theorem stops (r : Red (point c i) R) :
    Outer.Front (core c) (code (witness i)) R ∨ Red (pair c (code (witness i))) R := by
  rw [← cut]
  exact Outer.endStep (.step .root .refl) r

theorem noSlot (p : Outer.Front (core c) X R) (l : Red (enc u v) R) : False := by
  rcases Outer.data l with ⟨_,_,e,b,_⟩ | b
  · obtain ⟨_,_,rfl,d,_⟩ := p
    cases (T.app.inj e).1
    exact avoids _ (d.sound.trans b.sound.symm)
  exact Pool.mix p b

theorem noState (p : Outer.Front (core c) X R) (l : Calls.Before c R) : False := by
  obtain ⟨_,_,rfl,d,_⟩ := p
  obtain ⟨_,_,e,b⟩ := l
  cases (T.app.inj e).1
  exact fails c (Unary.stable b d.sound.symm)

theorem beforeSlot (p : Calls.Before c R) (l : Red (enc u v) R) : False := by
  obtain ⟨_,_,rfl,d⟩ := p
  rcases Outer.data l with ⟨_,_,e,b,_⟩ | b
  · cases (T.app.inj e).1
    exact Calls.avoids d _ b.sound.symm
  obtain ⟨_,_,e⟩ := Pool.drain b
  cases e

theorem apart {i j : Nat} (p : Outer.Front (core c) (code (witness i)) R)
    (q : Outer.Front (core c) (code (witness j)) R) : i = j := by
  obtain ⟨_,_,rfl,_,b⟩ := p
  obtain ⟨_,_,e,_,d⟩ := q
  cases (T.app.inj e).2
  exact witnessDistinct _ _ (distinguish (b.sound.trans d.sound.symm))

end FrontierResearch.AnchoredTags.Skew
