import FrontierResearch.AnchoredTags.Probe

/-! At an application endpoint the last argument is still pending. The
tag may be nonnormal, so distinguish the operators on two fresh probes. -/
namespace FrontierResearch.AnchoredTags.Outer
open T Stages LiteralReturn Slots WeakHead Probe
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {c : Stages.Data} {X Y P Q R u v x y : Closed}
local infixl:70 " ·ₗ " => T.app

def Front (m z R : Closed) :=
  ∃ p q, R = p ·ₗ q ∧ Red m p ∧ Red z q

theorem inside (h : Below (X ·ₗ Y) R) : Front X Y R := by
  cases h with
  | app u v => exact ⟨_,_,rfl,u.red,v⟩

theorem endStep {d : T (Option Empty)} (h : Path X (lam d)) (r : Red (X ·ₗ Y) R) :
    Front X Y R ∨ Red (sub (plug Y) d) R := by
  generalize e : lam d = t at h
  induction h with
  | refl =>
    cases e
    rcases Shorten.expose .root r with p | p
    · exact .inl (inside p)
    · exact .inr p
  | step s _ ih =>
    rcases Shorten.expose (.left s) r with p | p
    · exact .inl (inside p)
    rcases ih p e with ⟨_,_,q,b,a⟩ | q
    · exact .inl ⟨_,_,q,.step s.par b,a⟩
    · exact .inr q

theorem tagged (r : Red (family c X) R) :
    Front (driver c ·ₗ driver c) X R ∨ Red (step c (family c X)) R := by
  rw [← openSub]
  unfold family driver
  rw [← Head.compose]
  exact endStep (.step .root .refl) r

theorem data (r : Red (enc x y) R) :
    Front (w ·ₗ w ·ₗ x) y R ∨ Red (wrap (enc y x)) R := by
  have h : Red (w ·ₗ w ·ₗ x ·ₗ y) R := r
  rcases Shorten.expose (.left (.left .root)) h with p | p
  · exact .inl (inside p)
  rcases Shorten.expose (.left .root) p with q | q
  · obtain ⟨_,_,e,a,b⟩ := inside q
    exact .inl ⟨_,_,e,.step (.app (.root (.refl _) (.refl _)) (.refl _)) a,b⟩
  rcases Shorten.expose .root q with z | z
  · obtain ⟨_,_,e,a,b⟩ := inside z
    exact .inl ⟨_,_,e,.step (WeakHead.Head.left WeakHead.Head.root).par
      (.step WeakHead.Head.root.par a),b⟩
  right
  change Red (sub (plug y) (sub (up (plug x))
    (wrap (enc (var none) (var (some none)))))) R at z
  rw [wrapSub,encSub,wrapSub,encSub] at z
  change Red (wrap (enc y (sub (plug y) (ren some x)))) R at z
  rwa [cancel] at z

theorem noFront (h : Attached c) (f : Front (driver c ·ₗ driver c) X R)
    (g : Front (w ·ₗ w ·ₗ x) y R) : False := by
  obtain ⟨_,_,rfl,p,_⟩ := f
  obtain ⟨_,_,e,d,_⟩ := g
  cases (T.app.inj e).1
  have k : ∀ t : Closed, Beta (family c t) (enc x t) :=
    fun _ => .app (p.sound.trans d.sound.symm) .refl
  have bad := witnessDistinct 0 1 ((recover ((k _).symm.trans
    ((constAction h _ _).trans (k _)))).2)
  cases bad

end FrontierResearch.AnchoredTags.Outer
