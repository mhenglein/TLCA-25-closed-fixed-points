# Payload.lean

Historical Lean input for hourly/20261227-0624/tile. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch

namespace PayloadTile
open FrontierResearch

variable {A B C : Type}

/- A payload keeps the actual operator lambda and operand in the same
   external context.  The lambda's own bound variable lives inside the
   `T A` value, so an outside substitution acts on both fields uniformly. -/
structure Payload (A : Type) where
  op : T A
  arg : T A

def renPayload (r : A → B) (p : Payload A) : Payload B :=
  ⟨ren r p.op, ren r p.arg⟩

def subPayload (s : A → T B) (p : Payload A) : Payload B :=
  ⟨sub s p.op, sub s p.arg⟩

theorem renPayloadRen (p : Payload A) (r : A → B) (s : B → C) :
    renPayload s (renPayload r p) =
      renPayload (fun x => s (r x)) p := by
  cases p
  simp only [renPayload, renRen]

theorem subPayloadSub (p : Payload A) (s : A → T B) (t : B → T C) :
    subPayload t (subPayload s p) =
      subPayload (fun x => sub t (s x)) p := by
  cases p
  simp only [subPayload, subSub]

theorem renPayloadSub (p : Payload A) (s : A → T B) (r : B → C) :
    renPayload r (subPayload s p) =
      subPayload (fun x => ren r (s x)) p := by
  cases p
  simp only [renPayload, subPayload, renSub]

theorem subPayloadRen (p : Payload A) (r : A → B) (s : B → T C) :
    subPayload s (renPayload r p) =
      subPayload (fun x => s (r x)) p := by
  cases p
  simp only [subPayload, renPayload, subRen]

def BetaPayload (p q : Payload A) : Prop :=
  Beta p.op q.op ∧ Beta p.arg q.arg

theorem betaSub {p q : Payload A} (h : BetaPayload p q)
    (s : A → T B) : BetaPayload (subPayload s p) (subPayload s q) := by
  have mapSub {m n : T A} (h : Par m n) :
      Par (sub s m) (sub s n) := h.subst (fun x => .refl (s x))
  have subBeta {m n : T A} (h : Beta m n) :
      Beta (sub s m) (sub s n) := by
    obtain ⟨u, hm, hn⟩ := (churchRosser.mp h)
    exact churchRosser.mpr ⟨sub s u, hm.map (f := sub s) mapSub,
      hn.map (f := sub s) mapSub⟩
  exact ⟨subBeta h.1, subBeta h.2⟩

theorem betaRen {p q : Payload A} (h : BetaPayload p q)
    (r : A → B) : BetaPayload (renPayload r p) (renPayload r q) := by
  have mapRen {m n : T A} (h : Par m n) :
      Par (ren r m) (ren r n) := h.rename r
  have renBeta {m n : T A} (h : Beta m n) :
      Beta (ren r m) (ren r n) := by
    obtain ⟨u, hm, hn⟩ := (churchRosser.mp h)
    exact churchRosser.mpr ⟨ren r u, hm.map (f := ren r) mapRen,
      hn.map (f := ren r) mapRen⟩
  exact ⟨renBeta h.1, renBeta h.2⟩

/- A tile may perform different internal reductions before firing a
   residual.  This is the exact payload conclusion needed there. -/
theorem payloadTile (p : Payload A) (left right : Payload A)
    (ll : BetaPayload p left)
    (lr : BetaPayload p right) : BetaPayload left right := by
  exact ⟨.trans (.symm ll.1) lr.1, .trans (.symm ll.2) lr.2⟩

#print axioms renPayloadRen
#print axioms subPayloadSub
#print axioms betaSub
#print axioms betaRen
#print axioms payloadTile

end PayloadTile

```
