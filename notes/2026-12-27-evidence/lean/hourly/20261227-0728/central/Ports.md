# Ports.lean

Historical Lean input for hourly/20261227-0728/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean

def ports {A B : Type} : D A B → List B
 | var _ | lam _ | app _ _ => []
 | tag i d => i :: ports d
 | box _ _ _ d => (ports d).filterMap id

def openCall (i : Nat) (f a : D A B) :=
   box i true (ports f) (app (tag none (rn id some f)) (rn id some a))

theorem fm (xs : List (Option B)) (g : B → E) :
    (xs.map (Option.map g)).filterMap id = (xs.filterMap id).map g := by
  induction xs with
  | nil => rfl
  | cons h t ih => cases h <;> simp [ih]

theorem portsRn (x : D A B) (f : A → C) (g : B → E) :
    ports (rn f g x) = (ports x).map g := by
  induction x generalizing C E <;> simp only [rn,ports,List.map_nil,List.map_cons, fm, *]

theorem portsPs (x : D A B) (e : drop x = T.lam z) (f : A → D C E) (g : B → E) :
    ports (ps f g x) = (ports x).map g := by
  induction x generalizing C E with
  | var | app => cases e
  | lam => rfl
  | tag _ _ ih => simp only [ps,ports,List.map_cons,ih e]
  | box _ _ _ _ ih => simp only [ps,ports,ih e,fm]

theorem fixed (s : Step m n) (e : drop m = T.lam z) : ports n = ports m := by
  induction s with
  | atom | pair | root => cases e
  | under => rfl
  | use _ _ ih => simp only [ports, ih e]
  | region _ _ _ _ ih => simp only [ports, ih e]

theorem openPlain (i : Nat) (x y : D A B) :
    drop (openCall i x y) = T.app (drop x) (drop y) := by
  simp only [openCall,drop,dropRn,trivialRen]

theorem openRn (i : Nat) (x y : D A B) (f : A → C) (g : B → E) :
    rn f g (openCall i x y) = openCall i (rn f g x) (rn f g y) := by
  simp only [openCall,rn,portsRn,rn_rn];rfl

theorem openPs (i : Nat) (x y : D A B) (e : drop x = T.lam z)
    (f : A → D C E) (g : B → E) :
    ps f g (openCall i x y) = openCall i (ps f g x) (ps f g y) := by
  simp only [openCall,ps,portsPs x e,ps_rn,rn_ps];rfl

theorem openSurvives (i : Nat) (s : Step m n) (e : drop m = T.lam z)
    (t : Step x y) : Step (openCall i m x) (openCall i n y) := by
  unfold openCall
  rw [fixed s e]
  exact .region _ _ _ (.pair (.use _ (s.renamed id some)) (t.renamed id some))

#print axioms openPs
#print axioms openSurvives

```
