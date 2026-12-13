import FrontierResearch.FiniteIterates

/-! Affine terms may repeat free variables. Each abstraction binds at most
    one occurrence. A contraction preserves this and decreases size. -/
namespace FrontierResearch.Affine
open T Factor Recurrence
variable {A B : Type} {m n : T A} {b : T (Option A)} {s : A → T B}

/-- Use a weight function to count free occurrences without decidable equality. -/
def extend (k : Nat) (w : A → Nat) : Option A → Nat
  | none => k
  | some x => w x

def top : Option A → Nat := extend 1 (fun _ => 0)

def count {A : Type} (w : A → Nat) : T A → Nat
  | var x => w x
  | app l r => count w l + count w r
  | lam t => count (extend 0 w) t

def Body {A : Type} : T A → Prop
  | var _ => True
  | app l r => Body l ∧ Body r
  | lam t => count top t ≤ 1 ∧ Body t

theorem zero (m : T A) : count (fun _ => 0) m = 0 := by
  induction m with
  | var => rfl
  | app _ _ l r => rw [count,l,r]
  | @lam A t ih =>
    have h : extend 0 (fun _ : A => 0) = fun _ => 0 := by funext x; cases x <;> rfl
    rw [count,h,ih]

theorem countRen (m : T A) (f : A → B) (w : B → Nat) :
    count w (ren f m) = count (fun x => w (f x)) m := by
  induction m generalizing B with
  | var => rfl
  | app _ _ l r => rw [ren,count,count,l,r]
  | lam _ ih =>
    rw [ren,count,count,ih]
    congr 1
    funext x
    cases x <;> rfl

theorem fresh (m : T A) : count top (ren some m) = 0 := by
  rw [countRen]
  exact zero m

theorem countSub (m : T A) (s : A → T B) (w : B → Nat) :
    count w (sub s m) = count (fun x => count w (s x)) m := by
  induction m generalizing B with
  | var => rfl
  | app _ _ l r => rw [sub,count,count,l,r]
  | lam _ ih =>
    rw [sub,count,count,ih]
    congr 1
    funext x
    cases x with
    | none => rfl
    | some a => rw [up,countRen]; rfl

theorem Body.rename (h : Body m) (f : A → B) : Body (ren f m) := by
  induction m generalizing B with
  | var => trivial
  | app _ _ l r => exact ⟨l h.1 f,r h.2 f⟩
  | lam t ih =>
    refine ⟨?_,ih h.2 _⟩
    rw [countRen]
    have e : (fun x => top (Option.map f x)) = top := by funext x; cases x <;> rfl
    rw [e]
    exact h.1

theorem Body.subst (h : Body m) (k : ∀ a, Body (s a)) : Body (sub s m) := by
  induction m generalizing B with
  | var x => exact k x
  | app _ _ l r => exact ⟨l h.1 k,r h.2 k⟩
  | @lam A t ih =>
    refine ⟨?_,ih h.2 (s := up s) ?_⟩
    · rw [countSub]
      have e : (fun x => count top (up s x)) = top := by
        funext x
        cases x with
        | none => rfl
        | some a => exact fresh (s a)
      rw [e]
      exact h.1
    · rintro (_ | a)
      · trivial
      · exact (k a).rename some

theorem countBound (m : T A) (f g z : A → Nat) (k : Nat)
    (p : ∀ x, f x ≤ g x + z x * k) :
    count f m ≤ count g m + count z m * k := by
  induction m with
  | var a => exact p a
  | app _ _ l r =>
    rw [count,count,count,Nat.add_mul]
    have hl := l f g z p
    have hr := r f g z p
    omega
  | lam _ ih =>
    apply ih (extend 0 f) (extend 0 g) (extend 0 z)
    rintro (_ | a)
    · exact Nat.zero_le _
    · exact p a

theorem sizeSub (m : T A) (s : A → T B) (w : A → Nat) (k : Nat)
    (p : ∀ x, nodes (s x) ≤ 1 + w x * k) :
    nodes (sub s m) ≤ nodes m + count w m * k := by
  induction m generalizing B with
  | var x => exact p x
  | app _ _ l r =>
    rw [sub,nodes,nodes,count,Nat.add_mul]
    have hl := l s w p
    have hr := r s w p
    omega
  | lam _ ih =>
    have q : ∀ x, nodes (up s x) ≤ 1 + extend 0 w x * k := by
      rintro (_ | a)
      · exact Nat.le_add_right _ _
      · rw [up,nodesRen]; exact p a
    have h := ih (up s) (extend 0 w) q
    rw [sub,nodes,nodes,count]
    omega

theorem decrease (h : HasRedex m) (a : Body m) :
    ∃ v, Par m v ∧ Body v ∧ nodes v < nodes m ∧ ∀ w, count w v ≤ count w m := by
  induction h with
  | @root A b n =>
    refine ⟨_,.root (.refl b) (.refl n),a.1.2.subst (s := plug n) ?_,?_,?_⟩
    · rintro (_ | x)
      · exact a.2
      · trivial
    · have d := sizeSub b (plug n) top (nodes n) (by
        rintro (_ | x) <;> simp [plug,top,extend,nodes])
      have u := Nat.mul_le_mul_right (nodes n) a.1.1
      rw [Nat.one_mul] at u
      rw [nodes,nodes]
      omega
    · intro w
      rw [countSub,count,count]
      have d := countBound b (fun x => count w (plug n x)) (extend 0 w) top (count w n)
        (by rintro (_ | x) <;> simp [top,extend,plug,count])
      have u := Nat.mul_le_mul_right (count w n) a.1.1
      rw [Nat.one_mul] at u
      exact Nat.le_trans d (Nat.add_le_add_left u _)
  | left _ ih =>
    obtain ⟨v,p,u,d,w⟩ := ih a.1
    exact ⟨_,.app p (.refl _),⟨u,a.2⟩,by rw [nodes,nodes]; omega,
      fun k => Nat.add_le_add_right (w k) _⟩
  | right _ ih =>
    obtain ⟨v,p,u,d,w⟩ := ih a.2
    exact ⟨_,.app (.refl _) p,⟨a.1,u⟩,by rw [nodes,nodes]; omega,
      fun k => Nat.add_le_add_left (w k) _⟩
  | body _ ih =>
    obtain ⟨v,p,u,d,w⟩ := ih a.2
    exact ⟨_,.lam p,⟨Nat.le_trans (w top) a.1,u⟩,Nat.succ_lt_succ d,
      fun k => w (extend 0 k)⟩

theorem inspect (m : T A) : normal m = true ∨ HasRedex m := by
  induction m with
  | var => exact .inl rfl
  | lam _ ih => exact ih.imp id HasRedex.body
  | app l r il ir =>
    rcases il with u | h
    · rcases ir with v | h
      · cases l with
        | lam => exact .inr (.root _ _)
        | _ => exact .inl (by rw [normal,u,v]; rfl)
      · exact .inr (.right h)
    · exact .inr (.left h)

theorem normalize {m : T A} (a : Body m) :
    ∃ v, Red m v ∧ Body v ∧ normal v = true ∧ ∀ w, count w v ≤ count w m := by
  rcases inspect m with h | h
  · exact ⟨_,.refl,a,h,fun _ => Nat.le_refl _⟩
  · obtain ⟨v,p,u,d,w⟩ := decrease h a
    obtain ⟨t,r,b,k,c⟩ := normalize u
    exact ⟨t,.step p r,b,k,fun z => Nat.le_trans (c z) (w z)⟩
termination_by nodes m

end FrontierResearch.Affine
