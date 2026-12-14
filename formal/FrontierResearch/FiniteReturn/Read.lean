import FrontierResearch.FiniteReturn.Table

/-! Smaller joins in the literal list read either an ordinary data pair
or a new call on a tagged loop. No choice of a preimage in beta is used. -/
namespace FrontierResearch.FiniteReturn.Read
open T Stages Slots LiteralReturn Table
open Injective (box)
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {a : Rows} {R : Rel} {X Y M N P u v x y : Closed}

inductive Input (c : Data) (a : Rows) : Closed → Closed → Closed → Prop where
  | data (u v : Closed) : Input c a (raw u v) u v
  | pos {t u v : Closed} {i : Nat} : Call c i t → a i u v →
      (Fixed (candidate c) t → a i v u) → Input c a (box t (witness 1)) u v
  | neg {t u v : Closed} {i : Nat} : Call c i t → a i v u →
      (Fixed (candidate c) t → a i u v) → Input c a (box t (witness 2)) u v

theorem inputTag (h : Input c a X u v) : Tag c a X u v := by
  cases h with
  | data => exact .data _ _
  | pos t r k => exact .pos (.call t r k)
  | neg t r k => exact .neg (.call t r k)

theorem loopKey {s t : Closed} {i j : Nat} (l : Call c i s)
    (r : Call c j t) (e : s = t) : i = j := by
  obtain ⟨_,_,rfl,k⟩ := l.initial
  obtain ⟨_,_,rfl,w⟩ := r.initial
  cases (app.inj e).2
  exact witnessDistinct _ _ (k.symm.trans w)

theorem sameInput (h : Respects a R) (l : Input c a X u v)
    (r : Input c a Y x y) (e : X = Y) : R u v x y := by
  cases l <;> cases r <;> obtain ⟨s,d⟩ := separateBox e <;> try cases d
  · obtain ⟨rfl,rfl⟩ := separateBox s
    exact h.base (.inl ⟨.refl,.refl⟩)
  · rename_i _ _ g p _ _ _ t q _
    cases loopKey g t s
    exact h.agree p q
  · rename_i _ _ g p _ _ _ t q _
    cases loopKey g t s
    exact h.rev (h.agree p q)

def Smaller (c : Data) (a : Rows) (R : Rel) (P : Closed) :=
  ∀ {X Y u v x y : Closed}, Input c a X u v → Input c a Y x y →
    Shorten.Smaller (J c X) (J c Y) P → R u v x y

inductive View (c : Data) (a : Rows) (P u v : Closed) : Prop where
  | pending {i : Nat} {f s : Closed} : P = f ·ₗ s → Beta s (witness i) →
      a i u v → View c a P u v
  | exposed {M N : Closed} : Input c a M u v →
      Red (enc (J c M) (J c N)) P → View c a P u v

theorem view (l : Node c a X u v) (d : Red X P) :
    View c a P u v := by
  cases l with
  | data => exact .exposed (.data _ _) d
  | call g r k =>
    rcases g.stops d with ⟨_,_,e,p⟩ | t
    · exact .pending e p r
    · have f := (candidateApply _ _).trans (t.sound.trans d.sound.symm)
      exact .exposed (.neg g (k f) (fun _ => r)) t

theorem nodesAgree (h : Respects a R) (l : Node c a X u v) (r : Node c a Y x y)
    (s : Shorten.Smaller X Y P) (ih : Smaller c a R P) : R u v x y := by
  obtain ⟨_,g,k,t⟩ := s
  cases view l g with
  | pending e b f =>
    cases e
    cases view r k with
    | pending e z p =>
      cases (app.inj e).2
      cases witnessDistinct _ _ (b.symm.trans z)
      exact h.agree f p
    | exposed _ j => exact (pending j b).elim
  | exposed z d =>
    cases view r k with
    | pending e b =>
      cases e
      exact (pending d b).elim
    | exposed w j =>
      exact ih z w (weaken (TwoClasses.Return.encSmaller d j) t)

theorem tagsAgree (h : Respects a R) (l : Tag c a X u v) (r : Tag c a Y x y)
    (p : Red X P) (q : Red Y P) (ih : Smaller c a R P) : R u v x y := by
  cases l <;> cases r <;> obtain ⟨e,t⟩ := joinBox p q <;> try contradiction
  · obtain ⟨_,g,k,_⟩ := t
    exact h.base (.inl (Injective.project (g.sound.trans k.sound.symm)))
  · exact nodesAgree h (by assumption) (by assumption) t ih
  · exact h.rev (nodesAgree h (by assumption) (by assumption) t ih)

end FrontierResearch.FiniteReturn.Read
