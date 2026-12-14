import FrontierResearch.FiniteTemplates.Program

/-! A collision of differently tagged seeds, or one seed with a
    printed endpoint, leads to a smaller classifier comparison. -/
namespace FrontierResearch.FiniteTemplates.Descent
open T WeakHead Bohm BohmSeed Recurrence Address Guard Stages Term Program
open Injective (it itSub itCongr Periodic)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α δ : Type} {m n l v r : T α} {i j k : Nat} {X Y Z C R : Closed}

open Canonical (box boxJoin inner)
variable {m c : Stages.Data} {p : Guard.Body}

inductive Rival (m : Stages.Data) (i j : Nat) : Closed → Prop where
  | tag {k : Nat} : j ≠ k → Rival m i j (state (tied m i) i k)
  | base : Rival m i j (box ident)
  | low {p : Guard.Body} : Safe i p → Rival m i j (box (use (tied m i) i p))
  | pending {M N : Closed} : Beta M (key N) → Safe i (Guard.call (m.e ·ₗ strip M)) →
      Rival m i j ((tied m i).e ·ₗ M)

theorem apart (h : Rival m i j X) : X ≠ state (tied m i) i j := by
  intro e
  cases h with
  | tag ne => exact ne (tagInj _ _ (T.app.inj e.symm).2)
  | base | low => cases e
  | pending d _ => exact (Program.pending m d (i := i) .refl).1 j _ e

theorem two (h : j ≠ k) (l : Red (state c i j) R) (r : Red (state c i k) R) :
    Red (box (extra c i j)) R ∧ Red (box (extra c i k)) R := by
  rcases Term.split l with ⟨u,e⟩|d <;> rcases Term.split r with ⟨v,t⟩|g
  · exact (h (witnessDistinct _ _ (by rw [(T.app.inj (e.symm.trans t)).2]; exact .refl))).elim
  · obtain ⟨_,b,_⟩ := Shorten.binder g
    cases e.symm.trans b
  · obtain ⟨_,b,_⟩ := Shorten.binder d
    cases t.symm.trans b
  · exact ⟨d,g⟩

theorem smallerOut (l : Red (out c i X) R) (r : Red (out c i Y) R) :
    ∃ Q, Red (inner c X) Q ∧ Red (inner c Y) Q ∧ nodes Q < nodes R := by
  obtain ⟨Q,rfl,u⟩ := parts l
  obtain ⟨v,e,t⟩ := parts r
  cases (T.app.inj e).2
  exact ⟨_,u,t,by simp only [nodes]; omega⟩

def Smaller (m : Stages.Data) (i j : Nat) (R : Closed) :=
  ∃ Z Q, Rival m i j Z ∧ Red (inner (tied m i) (state (tied m i) i j)) Q ∧
    Red (inner (tied m i) Z) Q ∧ nodes Q < nodes R

theorem fromUse (s : Safe i p) (l : Red (extra (tied m i) i j) R)
    (r : Red (use (tied m i) i p) R) :
    ∃ X, Rival m i j X ∧ Red (out (tied m i) i X) R := by
  let c := tied m i
  obtain ⟨_,rfl,_⟩ := parts l
  rcases Expose.same s r with d|⟨q,t,k⟩
  · exact ⟨_,.base,d⟩
  · refine ⟨_,.low t,?_⟩
    change Red (sub (plug (use c i q)) (shell i (w c.e) (w c.s) (w c.d)
      (w c.t) (box (var none)))) _ at k
    simp only [subShell,w,cancel,Canonical.subBox,sub,plug,literal] at k
    exact k

theorem lower (s : Safe i p) (l : Red (state (tied m i) i j) R)
    (r : Red (box (use (tied m i) i p)) R) : Smaller m i j R := by
  rcases Term.split l with ⟨_,u⟩|v
  · obtain ⟨_,d,_⟩ := Shorten.binder r
    cases d.symm.trans u
  obtain ⟨Q,w,h,t⟩ := boxJoin v r
  obtain ⟨Z,a,b⟩ := fromUse s w h
  obtain ⟨_,a₁,a₂,d⟩ := smallerOut w b
  exact ⟨Z,_,a,a₁,a₂,Nat.lt_trans d t⟩

theorem smaller (h : Rival m i j X) (l : Red (state (tied m i) i j) R) (r : Red X R) :
    Smaller m i j R := by
  cases h with
  | tag ne =>
    obtain ⟨u,v⟩ := two ne l r
    obtain ⟨_,s,w,t⟩ := boxJoin u v
    obtain ⟨_,a,b,k⟩ := smallerOut s w
    exact ⟨_,_,.tag ne,a,b,Nat.lt_trans k t⟩
  | base =>
    rcases Term.split l with ⟨_,u⟩|v
    · obtain ⟨_,d,_⟩ := Shorten.binder r
      cases d.symm.trans u
    obtain ⟨_,s,w,_⟩ := boxJoin v r
    obtain ⟨_,rfl,_⟩ := parts s
    obtain ⟨_,d,_⟩ := Shorten.binder w
    cases d
  | low s => exact lower s l r
  | pending e s =>
    obtain ⟨n,t⟩ := Program.pending m e r
    rcases Term.split l with ⟨_,u⟩|v
    · exact (n _ _ u).elim
    obtain ⟨_,d,_⟩ := Shorten.binder v
    exact lower s l (t _ d)

end FrontierResearch.FiniteTemplates.Descent
