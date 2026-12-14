import FrontierResearch.FixedTraces.Put

/-! A tagged recursive call with one extra payload.

    The operator in `r` is the literal classifier itself.  Thus the two
    outer contractions turn `z c u` into one classifier call while retaining
    the payload `u` under the call. -/
namespace FrontierResearch.FixedTraces.Tag
open T Stages Put Bohm Recurrence WeakHead
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app

variable {A B : Type} {c : Data}

def OutClosed (c : Data) : Prop :=
  ∀ {A : Type} {u : T A} {W : Closed},
    Red (Put.out (lam (body c)) u) (closedIn W) →
      ∃ V : Closed, Red u (closedIn V) ∧ nodes V < nodes W

def r (c : Data) : T A :=
  lam (lam (w (w (closedIn (classifier c))) ·ₗ
    ((var (some none) ·ₗ var (some none)) ·ₗ var none)))

def z (c : Data) (u : T A) : T A := r c ·ₗ r c ·ₗ u

theorem zSub (c : Data) (u : T A) (s : A → T B) :
    sub s (z c u) = z c (sub s u) := by
  simp only [z, r, sub, Bohm.closedSub, w, BohmSeed.shift, up, ren]

theorem zReduce (c : Data) (u : T A) :
    Red (z c u) (closedIn (classifier c) ·ₗ z c u) := by
  unfold z r
  let q : T (Option (Option A)) :=
    w (w (closedIn (classifier c))) ·ₗ
      ((var (some none) ·ₗ var (some none)) ·ₗ var none)
  let rr : T A := @lam A (@lam (Option A) q)
  change Red (rr ·ₗ rr ·ₗ u)
    (closedIn (classifier c) ·ₗ (rr ·ₗ rr ·ₗ u))
  apply Red.trans
  · exact Red.step (Par.app (Par.root (Par.refl _) (Par.refl _)) (Par.refl _))
      Red.refl
  · let b : T A := sub (plug rr) (@lam (Option A) q)
    change Red (b ·ₗ u) _
    have hb : b = @lam A (sub (up (plug rr)) q) := by
      rfl
    rw [hb]
    have h : Red
        ((@lam A (sub (up (plug rr)) q)) ·ₗ u)
        (sub (plug u) (sub (up (plug rr)) q)) :=
      Red.step (Par.root (Par.refl _) (Par.refl _)) Red.refl
    rw [show sub (plug u) (sub (up (plug rr)) q) =
        closedIn (classifier c) ·ₗ (rr ·ₗ rr ·ₗ u) by
      simp only [q, sub, plug, cancel, w, BohmSeed.shift, up]] at h
    exact h

theorem zStep (c : Data) (u : T A) :
    Beta (z c u) (closedIn (classifier c) ·ₗ z c u) :=
  (zReduce c u).sound

theorem zFixed (c : Data) (u : Closed) :
    Fixed (classifier c) (z c u) := by
  unfold Fixed
  rw [← Bohm.closedSelf (classifier c)]
  exact (zStep c u).symm

theorem belowArgClosed {p m : T A} {W : Closed}
    (h : Below (p ·ₗ m) (closedIn W)) :
    ∃ V : Closed, Red m (closedIn V) ∧ nodes V < nodes W := by
  cases W with
  | var x => cases h
  | app x y =>
    simp only [closedIn, ren] at h
    cases h with
    | app l r =>
      refine ⟨y, r, ?_⟩
      simp only [nodes]
      omega
  | lam b => cases h

theorem zPayload (persist : OutClosed c) {u : T A} {W : Closed}
    (h : Red (z c u) (Bohm.closedIn W)) :
    ∃ V : Closed, Red u (Bohm.closedIn V) := by
  generalize e : nodes W = n
  induction n using Nat.strongRecOn generalizing W with
  | ind n ih =>
    let q : T (Option (Option A)) :=
      w (w (closedIn (classifier c))) ·ₗ
        ((var (some none) ·ₗ var (some none)) ·ₗ var none)
    let rr : T A := @lam A (@lam (Option A) q)
    let m₁ : T A := sub (plug rr) (@lam (Option A) q) ·ₗ u
    let m₂ : T A := sub (plug u) (sub (up (plug rr)) q)
    have h₁ : WeakHead.Head (z c u) m₁ := by
      unfold z r m₁ rr
      exact .left .root
    rcases Shorten.expose h₁ h with pending | first
    · obtain ⟨V, hu, lt⟩ := belowArgClosed pending
      exact ⟨V, hu⟩
    have h₂ : WeakHead.Head m₁ m₂ := by
      unfold m₁ m₂
      rw [show sub (plug rr) (@lam (Option A) q) =
        @lam A (sub (up (plug rr)) q) by rfl]
      exact .root
    rcases Shorten.expose h₂ first with pending | second
    · obtain ⟨V, hu, lt⟩ := belowArgClosed pending
      exact ⟨V, hu⟩
    have hm₂ : m₂ = closedIn (classifier c) ·ₗ z c u := by
      unfold m₂ z r rr
      simp only [q, sub, plug, cancel, w, BohmSeed.shift, up]
    rw [hm₂] at second
    let m₃ : T A := sub (plug (z c u))
      (ren (Option.map Empty.elim) (lam (body c)))
    have h₃ : WeakHead.Head (closedIn (classifier c) ·ₗ z c u) m₃ := by
      unfold m₃ closedIn classifier Shorten.fn
      exact .root
    have e₃ : m₃ = Put.out (lam (body c)) (z c u) := by
      unfold m₃ Put.out Put.arg
      rw [subRen]
      congr 1
      funext x
      cases x with
      | none => rfl
      | some x => cases x
    rcases Shorten.expose h₃ second with pending | third
    · obtain ⟨V, hz, lt⟩ := belowArgClosed pending
      have lt' : nodes V < n := by omega
      exact ih (nodes V) lt' hz rfl
    rw [e₃] at third
    obtain ⟨V, hz, lt⟩ := persist third
    have lt' : nodes V < n := by omega
    exact ih (nodes V) lt' hz rfl

theorem zClosed (persist : OutClosed c) {u : T A} {W : Closed}
    (h : Beta (z c u) (Bohm.closedIn W)) :
    ∃ V : Closed, Beta u (Bohm.closedIn V) := by
  obtain ⟨q, l, r⟩ := churchRosser.mp h
  obtain ⟨V, hV, e⟩ := unrename W r
  rw [e] at l
  exact (zPayload persist l).imp (fun _ h => h.sound)

end FrontierResearch.FixedTraces.Tag
