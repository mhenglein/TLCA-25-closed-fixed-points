import FrontierResearch

/-! Weak head factorization to an exact endpoint. Adapted from the indexed
    parallel proof of Accattoli, Faggian and Guerrieri, arXiv:1908.11289,
    Lemma 9 and Proposition 10. We stop at the first exposed abstraction. -/
namespace FrontierResearch.WeakHead
open T
variable {A B : Type} {m n p q : T A} {i j : Nat}

def push (w : A → Nat) : Option A → Nat
  | none => 0
  | some x => w x

def fee (k : Nat) : Option A → Nat
  | none => k
  | some _ => 0

/-- Sum the weights of free occurrences. -/
def mass {A : Type} (w : A → Nat) : T A → Nat
  | var x => w x
  | app l r => mass w l + mass w r
  | lam b => mass (push w) b

theorem zeroMass (m : T A) : mass (fun _ => 0) m = 0 := by
  induction m with
  | var => rfl
  | app _ _ l r => rw [mass,l,r]
  | @lam A _ h =>
    have e : push (fun _ : A => 0) = (fun _ => 0) := by funext x; cases x <;> rfl
    rw [mass,e,h]

theorem sumMass (m : T A) (v w : A → Nat) :
    mass (fun x => v x + w x) m = mass v m + mass w m := by
  induction m with
  | var => rfl
  | app _ _ l r =>
    simp only [mass,l,r]
    omega
  | @lam A _ h =>
    have e : push (fun x => v x + w x) = (fun x => push v x + push w x) := by
      funext x; cases x <;> rfl
    rw [mass,e,h,mass,mass]

theorem renMass (m : T A) (f : A → B) (w : B → Nat) :
    mass w (ren f m) = mass (fun x => w (f x)) m := by
  induction m generalizing B with
  | var => rfl
  | app _ _ l r => rw [ren,mass,l,r,mass]
  | lam _ h =>
    rw [ren,mass,h,mass]
    congr 1
    funext x; cases x <;> rfl

theorem subMass (m : T A) (s : A → T B) (w : B → Nat) :
    mass w (sub s m) = mass (fun x => mass w (s x)) m := by
  induction m generalizing B with
  | var => rfl
  | app _ _ l r => rw [sub,mass,l,r,mass]
  | lam _ h =>
    rw [sub,mass,h,mass]
    congr 1
    funext x
    cases x with
    | none => rfl
    | some => rw [up,renMass]; rfl

theorem feeSub (b : T (Option A)) (s : A → T B) (k : Nat) :
    mass (fee k) (sub (up s) b) = mass (fee k) b := by
  rw [subMass]
  congr 1
  funext x
  cases x with
  | none => rfl
  | some a => rw [up,renMass]; exact zeroMass (s a)

theorem plugMass (b : T (Option A)) (m : T A) (w : A → Nat) :
    mass w (sub (plug m) b) = mass (fee (mass w m)) b + mass (push w) b := by
  rw [subMass,←sumMass]
  congr 1
  funext x; cases x <;> simp only [plug,mass,fee,push,Nat.zero_add,Nat.add_zero]

theorem feeSum (b : T (Option A)) (i j : Nat) :
    mass (fee (i+j)) b = mass (fee i) b + mass (fee j) b := by
  rw [←sumMass]
  congr 1
  funext x; cases x <;> rfl

/-- The argument is charged only for its copies in the target body. -/
inductive Cost : {A : Type} → T A → T A → Nat → Prop where
  | var {A : Type} (x : A) : Cost (var x) (var x) 0
  | app {A : Type} {m n p q : T A} {i j : Nat} :
      Cost m p i → Cost n q j → Cost (app m n) (app p q) (i+j)
  | lam {A : Type} {m p : T (Option A)} {i : Nat} :
      Cost m p i → Cost (lam m) (lam p) i
  | root {A : Type} {m p : T (Option A)} {n q : T A} {i j : Nat} :
      Cost m p i → Cost n q j →
        Cost (app (lam m) n) (sub (plug q) p) (i + mass (fee j) p + 1)

theorem Cost.erase (h : Cost m n i) : Par m n := by
  induction h with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ b => exact .lam b
  | root _ _ l r => exact .root l r

theorem measure (h : Par m n) : ∃ i, Cost m n i := by
  induction h with
  | var => exact ⟨_,.var _⟩
  | app _ _ l r =>
    obtain ⟨_,a⟩ := l
    obtain ⟨_,b⟩ := r
    exact ⟨_,.app a b⟩
  | lam _ b =>
    obtain ⟨_,a⟩ := b
    exact ⟨_,.lam a⟩
  | root _ _ l r =>
    obtain ⟨_,a⟩ := l
    obtain ⟨_,b⟩ := r
    exact ⟨_,.root a b⟩

theorem Cost.rename (h : Cost m n i) (f : A → B) : Cost (ren f m) (ren f n) i := by
  induction h generalizing B with
  | var => exact .var _
  | app _ _ l r => exact .app (l _) (r _)
  | lam _ b => exact .lam (b _)
  | @root A m p n q i j _ _ l r =>
    rw [contractRen]
    have e := Cost.root (l (Option.map f)) (r f)
    rw [renMass] at e
    have a : (fun x => fee j (Option.map f x)) = (fee j : Option A → Nat) := by
      funext x; cases x <;> rfl
    rw [a] at e
    exact e

theorem Cost.subst (h : Cost m n i) {s t : A → T B} {w : A → Nat}
    (k : ∀ x, Cost (s x) (t x) (w x)) :
    Cost (sub s m) (sub t n) (i + mass w n) := by
  have lift : ∀ {A B : Type} {s t : A → T B} {w : A → Nat},
      (∀ x, Cost (s x) (t x) (w x)) →
      ∀ x, Cost (up s x) (up t x) (push w x) := by
    intro _ _ _ _ _ d x
    cases x with
    | none => exact .var _
    | some x => exact (d x).rename some
  induction h generalizing B with
  | var => rw [Nat.zero_add]; exact k _
  | @app A m n p q i j _ _ l r =>
    rw [mass,show i+j+(mass w p+mass w q) = i+mass w p+(j+mass w q) by omega]
    exact .app (l k) (r k)
  | lam _ l => exact .lam (l (lift k))
  | @root A m p n q i j _ _ l r =>
    have d := Cost.root (l (lift k)) (r k)
    rw [feeSub,feeSum] at d
    rw [contractSub,plugMass]
    rw [show i + mass (fee j) p + 1 + (mass (fee (mass w q)) p + mass (push w) p) =
      i + mass (push w) p + (mass (fee j) p + mass (fee (mass w q)) p) + 1 by omega]
    exact d

theorem Cost.contract {a b : T (Option A)} (l : Cost a b i) (r : Cost m n j) :
    Cost (sub (plug m) a) (sub (plug n) b) (i + mass (fee j) b) := by
  apply l.subst
  intro x
  cases x with
  | none => exact r
  | some => exact .var _

/-- A single weak head contraction. -/
inductive Head : T A → T A → Prop where
  | root {b : T (Option A)} {x : T A} : Head (app (lam b) x) (sub (plug x) b)
  | left {m n x : T A} : Head m n → Head (app m x) (app n x)

inductive Path : T A → T A → Prop where
  | refl {m : T A} : Path m m
  | step {m n p : T A} : Head m n → Path n p → Path m p

/-- One parallel step reducing only the body and spine arguments. -/
inductive Inside : T A → T A → Prop where
  | var (x : A) : Inside (var x) (var x)
  | lam {a b : T (Option A)} : Par a b → Inside (lam a) (lam b)
  | app {m n p q : T A} : Inside m p → Par n q → Inside (app m n) (app p q)

/-- Same restriction, but arbitrary reductions in those positions. -/
inductive Below : T A → T A → Prop where
  | var (x : A) : Below (var x) (var x)
  | lam {a b : T (Option A)} : Red a b → Below (lam a) (lam b)
  | app {m n p q : T A} : Below m p → Red n q → Below (app m n) (app p q)

theorem Head.det (l : Head m n) (r : Head m p) : n = p := by
  induction l generalizing p with
  | root => cases r with
    | root => rfl
    | left g => cases g
  | left h ih =>
    cases r with
    | root => cases h
    | left g => rw [ih g]

theorem Head.par (h : Head m n) : Par m n := by
  induction h with
  | root => exact .root (.refl _) (.refl _)
  | left _ ih => exact .app ih (.refl _)

theorem Path.trans (h : Path m n) (k : Path n p) : Path m p := by
  induction h with
  | refl => exact k
  | step a _ ih => exact .step a (ih k)

theorem Path.red (h : Path m n) : Red m n := by
  induction h with
  | refl => exact .refl
  | step a _ ih => exact .step a.par ih

theorem Inside.par (h : Inside m n) : Par m n := by
  induction h with
  | var => exact .var _
  | lam a => exact .lam a
  | app _ b ih => exact .app ih b

theorem Below.red (h : Below m n) : Red m n := by
  induction h with
  | var => exact .refl
  | lam a => exact .lam a
  | app _ b ih => exact .app ih b

theorem Below.refl (m : T A) : Below m m := by
  induction m with
  | var => exact .var _
  | lam => exact .lam .refl
  | app _ _ ih _ => exact .app ih .refl

theorem Inside.thenBelow (h : Inside m n) (k : Below n p) : Below m p := by
  induction h generalizing p with
  | var => exact k
  | lam a => cases k with | lam b => exact .lam (.step a b)
  | app _ b ih => cases k with | app l r => exact .app (ih l) (.step b r)

/-- The cost drops by exactly one in the second alternative. -/
theorem Cost.split (h : Cost m n i) :
    Inside m n ∨ ∃ t k, i = k+1 ∧ Head m t ∧ Cost t n k := by
  induction h with
  | var => exact .inl (.var _)
  | lam h => exact .inl (.lam h.erase)
  | @app A m n p q i j _ r ih _ =>
    rcases ih with h | ⟨t,k,rfl,e,g⟩
    · exact .inl (.app h r.erase)
    · exact .inr ⟨_,k+j,by omega,.left e,.app g r⟩
  | root l r => exact .inr ⟨_,_,rfl,.root,l.contract r⟩

theorem Cost.factor (h : Cost m n i) : ∃ t, Path m t ∧ Inside t n := by
  induction i generalizing m with
  | zero =>
    rcases h.split with g | ⟨_,_,e,_⟩
    · exact ⟨_,.refl,g⟩
    · cases e
  | succ i ih =>
    rcases h.split with g | ⟨_,k,e,f,r⟩
    · exact ⟨_,.refl,g⟩
    · cases Nat.succ.inj e
      obtain ⟨_,p,u⟩ := ih r
      exact ⟨_,.step f p,u⟩

theorem split (h : Par m n) : ∃ t, Path m t ∧ Inside t n := by
  obtain ⟨_,d⟩ := measure h
  exact d.factor

theorem Inside.merge (h : Inside m n) (k : Head n p) : Par m p := by
  induction h generalizing p with
  | var => cases k
  | lam => cases k
  | app g r ih =>
    cases k with
    | root => cases g with | lam l => exact .root l r
    | left f => exact .app (ih f) r

theorem Inside.postpone (h : Inside m n) (k : Path n p) : ∃ t, Path m t ∧ Inside t p := by
  induction k generalizing m with
  | refl => exact ⟨_,.refl,h⟩
  | step e _ ih =>
    obtain ⟨_,a,b⟩ := split (h.merge e)
    obtain ⟨_,c,d⟩ := ih b
    exact ⟨_,a.trans c,d⟩

/-- The endpoint n is the original syntax, with no further joining step. -/
theorem factor (h : Red m n) : ∃ t, Path m t ∧ Below t n := by
  induction h with
  | refl => exact ⟨_,.refl,.refl _⟩
  | step e _ ih =>
    obtain ⟨_,a,b⟩ := split e
    obtain ⟨_,c,d⟩ := ih
    obtain ⟨_,p,q⟩ := b.postpone c
    exact ⟨_,a.trans p,q.thenBelow d⟩

theorem duplicate (h : Cost m n i) :
    Cost (app (lam (app (var none) (var none))) m) (app n n) (i + i + 1) := by
  have d := Cost.root (Cost.app (Cost.var (none : Option A)) (Cost.var none)) h
  rw [Nat.zero_add] at d
  exact d

theorem eraseArgument (h : Cost m n i) :
    Cost (app (lam (lam (var none))) m) (lam (var none)) 1 :=
  Cost.root (Cost.lam (Cost.var none)) h

end FrontierResearch.WeakHead
