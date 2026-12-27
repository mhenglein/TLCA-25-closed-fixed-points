# Meaning.lean

Historical Lean input for hourly/20261227-0524/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace Supply
open Reset DirectMeaning FrontierResearch
def hit {A : Type} (a : A) : T A → Prop
 | .var b => b = a
 | .lam t => hit (some a) t
 | .app u v => hit a u ∨ hit a v

theorem hitRead {A : Type} {a : A} {j : Nat} {env : Nat → T A} {t : Tree}
    (val : env j = T.var a) (n : ¬ Miss j t) : hit a (read env t) := by
  induction t generalizing A j with
  | v w i =>
    have e : i = j := Classical.byContradiction n
    rw [DirectMeaning.read,e,val]
    rfl
  | lam w b ih =>
    rw [DirectMeaning.read,hit]
    apply ih (j:=j+1) _ n
    rw [push,val]
    rfl
  | app w f x l r =>
    rw [DirectMeaning.read,hit]
    by_cases c : Miss j f
    · exact .inr (r val (fun h => n ⟨c,h⟩))
    · exact .inl (l val c)

def Can (s : Tree) (n : Nat) := ∃ (src : Nat → Closed) (l : List Closed)
    (b : T (Option Empty)), l.length=n ∧ hit none b ∧
    FrontierResearch.Red (feed (read src s) l) (T.lam b)

-- The word condition may hold anywhere, with any additional enclosing brackets.
def Meets (z n : Nat) (t : Tree) : Prop := ∃ p, Via (root t) (p ++ (true :: rs n)) z
theorem exposed {z n : Nat} {s x y : Tree} (tracked : Tracked z s x) (g : All (Flat z) x)
    (r : Star (fun _ => True) x y)
    (occ : ¬ AtNodes (fun t => ¬ Meets z n t) y) : Can s n := by
  have act := traceAll r (freshAll tracked g)
  have readAt {u : Tree} (a : AllAct s z u) (o : ¬ AtNodes (fun t => ¬ Meets z n t) u) :
      ∃ t, Acts s z t ∧ Meets z n t := by
    apply Classical.byContradiction
    intro deny
    apply o
    clear o
    induction u with
    | v => exact fun m => deny ⟨_,a,m⟩
    | lam _ _ ih => exact ⟨fun m => deny ⟨_,a.1,m⟩,ih a.2⟩
    | app _ _ _ l k => exact ⟨fun m => deny ⟨_,a.1,m⟩,l a.2.1,k a.2.2⟩
  obtain ⟨t,a,_,v⟩ := readAt act occ
  obtain ⟨src,l,w,f,sz,u,red⟩ := required a v
  refine ⟨src,l,read (push (fun _ => T.lam (T.var none) : Nat → Closed)) f,sz,?_,red⟩
  exact hitRead rfl u

#print axioms exposed
end Supply

```
