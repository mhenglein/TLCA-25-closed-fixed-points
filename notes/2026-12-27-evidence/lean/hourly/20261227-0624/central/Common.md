# Common.lean

Historical Lean input for hourly/20261227-0624/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
-- Each source position has its own scope, one entire subterm, and two words.
structure Source where
  scope : Type
  term : T scope
  history : Bundle scope

def ledger (src : Nat → Source) : Ledger :=
  fun z v p => ∃ ρ : (src z).scope → Closed,
    v = val (sub ρ (src z).term) ∧ p = boxMap (sv ρ) (src z).history

theorem initSlot (src : Nat → Source) (z : Nat) :
    OK (ledger src) (val (src z).term) [.slot z (val (src z).term) (src z).history] :=
  slotOK (fun ρ => ⟨ρ,rfl,rfl⟩)

def label {A : Type} : Tree A → W A
 | var w _ | lam w _ | app w _ _ => w

inductive At : {A : Type} → Tree A → Q → W Empty → Prop
 | here {A : Type} (x : Tree A) (ρ : A → Closed) :
     At x (sv ρ (val (strip x))) (onW (sv ρ) (label x))
 | down {A : Type} {v : Q} {w : W Empty} {x : Tree (Option A)} (l : W A) :
     At x v w → At (lam l x) v w
 | fn {A : Type} {v : Q} {w : W Empty} {x : Tree A} (l : W A) (y : Tree A) :
     At x v w → At (app l x y) v w
 | arg {A : Type} {v : Q} {w : W Empty} {y : Tree A} (l : W A) (x : Tree A) :
     At y v w → At (app l x y) v w

theorem At.valid {v : Q} {w : W Empty} (a : At m v w) (h : Fit G m) :
    Read G [v] w [v] := by
  induction a with
  | here x ρ =>
    cases x with
    | var => exact h ρ []
    | lam | app => exact h.1 ρ []
  | down _ _ ih => exact ih h.2
  | fn _ _ _ ih => exact ih h.2.1
  | arg _ _ _ ih => exact ih h.2.2

-- The stack can be calculated from the prefix alone without any admissibility test.
def scan (s : List Q) : W Empty → List Q
 | [] => s
 | .mark _ f _ :: rest => scan (f::s) rest
 | .close :: rest => scan s.tail rest
 | _ :: rest => scan s rest

theorem Read.scanEq {s t : List Q} {w : W Empty} (h : Read G s w t) : scan s w = t := by
  induction h with
  | nil => rfl
  | leaf _ ih | bundle _ _ ih | start _ _ ih | stop _ ih => exact ih

theorem slotFound {s t : List Q} {w a b : W Empty} {z : Nat} {v : Q} {p : Bundle Empty}
    (h : Read G s w t) (split : w = a ++ .slot z v p :: b) :
    (∃ trail, scan s a = v::trail) ∧ G z v p := by
  subst w
  obtain ⟨_,l,r⟩ := h.cut
  cases r with
  | bundle g _ => exact ⟨⟨_,l.scanEq⟩,g⟩

-- A given surviving occurrence has a SINGLE closing substitution for both views.
theorem coupled (src : Nat → Source) (r : Run m n) (initial : Fit (ledger src) m)
    {q v : Q} {w a b : W Empty} {z : Nat} {p : Bundle Empty}
    (node : At n q w) (split : w = a ++ .slot z v p :: b) :
    ∃ (ρ : (src z).scope → Closed) (tail : List Q),
      v = val (sub ρ (src z).term) ∧ scan [q] a = v :: tail ∧
      ∀ bit, Run (view bit m) (view bit n) ∧
        showW bit w = showW bit a ++
          (((src z).history bit).map (plainMap (sv ρ))).map fromPlain ++ showW bit b := by
  obtain ⟨⟨tail,e⟩,ρ,g,rfl⟩ := slotFound (node.valid (r.keeps initial)) split
  refine ⟨ρ,tail,g,e,fun i => ⟨r.viewed i,?_⟩⟩
  rw [split,show_add,List.append_assoc]
  rfl

#print axioms initSlot
#print axioms coupled
end RecordCall

```
