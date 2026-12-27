# Parse.lean

Historical Lean input for hourly/20261227-0624/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
abbrev Q := V Empty
abbrev Ledger := Nat → Q → Bundle Empty → Prop

-- A stack checks the class at each nesting level, and the complete two words
-- of every slot occurrence in precisely the same closing environment.
def out (k : Bool) (f x : V A) := if k then x else applyV f x
inductive Read (G : Ledger) : List Q → W Empty → List Q → Prop
 | nil (s : List Q) : Read G s [] s
 | leaf {v : Q} {z : Nat} {s t : List Q} {w : W Empty} :
     Read G (v::s) w t → Read G (v::s) (.site z v :: w) t
 | bundle {v : Q} {z : Nat} {s t : List Q} {w : W Empty} {p : Bundle Empty} :
     G z v p → Read G (v::s) w t → Read G (v::s) (.slot z v p :: w) t
 | start {k : Bool} {v f x : Q} {s t : List Q} {w : W Empty} :
     out k f x = v → Read G (f::v::s) w t → Read G (v::s) (.mark k f x :: w) t
 | stop {v : Q} {s t : List Q} {w : W Empty} :
     Read G s w t → Read G (v::s) (.close :: w) t

variable {G : Ledger}
theorem Read.append {s t u : List Q} {w v : W Empty}
    (l : Read G s w t) (r : Read G t v u) : Read G s (w++v) u := by
  induction l with
  | nil => exact r
  | leaf _ h => exact .leaf (h r)
  | bundle g _ h => exact .bundle g (h r)
  | start g _ h => exact .start g (h r)
  | stop _ h => exact .stop (h r)

theorem Read.cut {s u : List Q} {w v : W Empty} (r : Read G s (w++v) u) :
    ∃ t, Read G s w t ∧ Read G t v u := by
  induction w generalizing s with
  | nil => exact ⟨_,.nil _,r⟩
  | cons a w ih =>
    rw [List.cons_append] at r
    cases r with
    | leaf h => obtain ⟨_,l,r⟩ := ih h; exact ⟨_,.leaf l,r⟩
    | bundle g h => obtain ⟨_,l,r⟩ := ih h; exact ⟨_,.bundle g l,r⟩
    | start e h => obtain ⟨_,l,r⟩ := ih h; exact ⟨_,.start e l,r⟩
    | stop h => obtain ⟨_,l,r⟩ := ih h; exact ⟨_,.stop l,r⟩

theorem Read.unique {s t t' : List Q} {w : W Empty} (h : Read G s w t)
    (k : Read G s w t') : t = t' := by
  induction h generalizing t' with
  | nil => cases k;rfl
  | leaf _ ih | bundle _ _ ih | start _ _ ih | stop _ ih => cases k;exact ih (by assumption)

def OK (G : Ledger) (v : V A) (w : W A) :=
  ∀ (ρ : A → Closed) (tail : List Q),
    Read G (sv ρ v :: tail) (onW (sv ρ) w) (sv ρ v :: tail)

theorem emptyOK (v : V A) : OK G v [] := fun _ _ => .nil _
theorem siteOK (v : V A) (i : Nat) : OK G v [.site i v] :=
  fun _ _ => .leaf (.nil _)
theorem slotOK {z : Nat} {v : V A} {p : Bundle A}
    (h : ∀ ρ : A → Closed, G z (sv ρ v) (boxMap (sv ρ) p)) :
    OK G v [.slot z v p] := fun ρ _ => .bundle (h ρ) (.nil _)

theorem OK.add {v : V A} {w u : W A} (a : OK G v w) (b : OK G v u) :
    OK G v (w++u) := by
  intro ρ t;rw [w_add];exact (a ρ t).append (b ρ t)

theorem OK.r {v : V A} {w : W A} (a : OK G v w) (r : A → B) :
    OK G (rv r v) (onW (rv r) w) := by
  intro ρ t
  rw [w_comp,sr]
  have e := congrFun (sr r ρ) v
  rw [show sv ρ (rv r v) = sv (fun i => ρ (r i)) v from e]
  exact a _ t

theorem OK.subs {v : V A} {w : W A} (a : OK G v w) (r : A → T B) :
    OK G (sv r v) (onW (sv r) w) := by
  intro ρ t
  rw [w_comp,ss]
  have e := congrFun (ss r ρ) v
  rw [show sv ρ (sv r v) = sv (fun i => sub ρ (r i)) v from e]
  exact a _ t

theorem outSub (f x : V A) (k : Bool) (ρ : A → T B) :
    out k (sv ρ f) (sv ρ x) = sv ρ (out k f x) := by
  induction f using Quotient.inductionOn with
  | _ y =>
    induction x using Quotient.inductionOn with
    | _ z => cases k <;> rfl

theorem OK.wrapped {v : V A} {w : W A} (h : OK G v w) (k : Bool) (x : V A) :
    OK G (out k v x) (wrap k v x w) := by
  intro ρ t
  rw [w_wrap,wrap]
  exact .start (outSub v x k ρ) ((h ρ _).append (.stop (.nil _)))

def Fit (G : Ledger) {A : Type} : Tree A → Prop
 | var w i => OK G (val (T.var i)) w
 | app w f x => OK G (val (T.app (strip f) (strip x))) w ∧ Fit G f ∧ Fit G x
 | lam w b => OK G (val (T.lam (strip b))) w ∧ Fit G b

theorem Fit.pref {w : W A} (h : Fit G m) (g : OK G (val (strip m)) w) : Fit G (pre w m) := by
  cases m with
  | var => exact g.add h
  | lam | app => exact ⟨g.add h.1,h.2⟩

theorem Fit.renamed (h : Fit G m) (r : A → B) : Fit G (rename r m) := by
  induction m generalizing B with
  | var => exact OK.r h r
  | lam _ _ ih => rw [rename,Fit,stripRen]; exact ⟨h.1.r r,ih h.2 _⟩
  | app _ _ _ l k => rw [rename,Fit,stripRen,stripRen]; exact ⟨h.1.r r,l h.2.1 _,k h.2.2 _⟩

theorem Fit.substituted (h : Fit G m) {r : A → Tree B} (e : ∀ i, Fit G (r i)) :
    Fit G (put r m) := by
  induction m generalizing B with
  | var _ i => exact (e i).pref (OK.subs h (base r))
  | lam _ _ ih =>
    rw [put,Fit,stripPut,baseInc]
    refine ⟨h.1.subs (base r),ih h.2 ?_⟩
    intro i
    cases i with
    | none => exact emptyOK _
    | some j => exact (e j).renamed some
  | app _ _ _ l k =>
    rw [put,Fit,stripPut,stripPut]
    exact ⟨h.1.subs (base r),l h.2.1 e,k h.2.2 e⟩

theorem goodFire {a b : W A} {f : Tree (Option A)} {x : Tree A}
    (h : Fit G (app a (lam b f) x)) : Fit G (fire a b f x) := by
  have g : OK G (val (T.lam (strip f))) b := h.2.1.1
  have ga : OK G (val (strip x)) (event true b f x) := g.wrapped true (val (strip x))
  have u := h.2.2.pref ga
  have good : ∀ i, Fit G (fill (pre (event true b f x) x) i) := by
    intro i
    cases i with
    | none => exact u
    | some => exact emptyOK _
  apply Fit.pref (Fit.substituted h.2.1.2 good)
  rw [stripPut,baseFill,stripPre,← val_eq Beta.root]
  exact h.1.add (g.wrapped false (val (strip x)))

theorem Step.keeps (s : Step m n) (h : Fit G m) : Fit G n := by
  induction s with
  | atom => exact h
  | under _ r ih =>
    refine ⟨?_,ih h.2⟩
    rw [← val_eq (Beta.lam r.plain.sound)]
    exact h.1
  | pair _ r t l k =>
    refine ⟨?_,l h.2.1,k h.2.2⟩
    rw [← val_eq (Beta.app r.plain.sound t.plain.sound)]
    exact h.1
  | root _ _ r t l k =>
    apply goodFire
    refine ⟨?_,⟨?_,l h.2.1.2⟩,k h.2.2⟩
    · rw [strip,← val_eq (Beta.app (.lam r.plain.sound) t.plain.sound)];exact h.1
    · rw [← val_eq (Beta.lam r.plain.sound)];exact h.2.1.1

theorem Run.keeps (s : Run m n) (h : Fit G m) : Fit G n := by
  induction s with
  | refl => exact h
  | cons r _ ih => exact ih (r.keeps h)
#print axioms goodFire
#print axioms Step.keeps
#print axioms Run.keeps

```
