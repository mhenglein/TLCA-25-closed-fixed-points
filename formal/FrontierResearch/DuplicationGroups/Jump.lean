import FrontierResearch.DuplicationGroups.Views

/-! Exact endpoint factorization with one extra edit. The cost calculation
    adapts FrontierResearch.WeakHead. A jump at a pending head may have to
    move past earlier steps which have not yet exposed its two normal halves.
    It suffices that those two operands normalize to the required half. -/
namespace FrontierResearch.DuplicationGroups.Jump
open T Bohm BohmSeed Views
open WeakHead (mass fee push feeSub feeSum plugMass renMass zeroMass)
variable {A B : Type} {m n p q : T A} {i j : Nat}

structure Rule where
  half : Closed
  value : Closed
  nf : Factor.normal half = true
  eq : Agree (app half half) value

variable {r : Rule}

def Fits (r : Rule) (m : T A) := Agree m (closedIn r.half)

theorem actual (k : Fits r m) : Red m (closedIn r.half) := by
  have nf : Factor.normal (closedIn r.half : T A) = true := by
    rw [closedIn,normalRen]; exact r.nf
  obtain ⟨_,l,v⟩ := churchRosser.mp (Views.normal k nf)
  have e := Rigid.eq (Factor.normalRigid nf) v
  exact e ▸ l

theorem fitsSub (k : Fits r m) (s : A → T B) : Fits r (sub s m) := by
  have a := Views.subst k s
  rw [closedSub] at a
  exact a

theorem fitsRen (k : Fits r m) (f : A → B) : Fits r (ren f m) := by
  rw [renAsSub]; exact fitsSub k _

theorem stable (d : Fits r m) (e : Fits r n) : Agree (app m n) (closedIn r.value) := by
  apply (Views.apply d e).trans
  have k := Views.subst r.eq (fun x : Empty => var (Empty.elim x : A))
  rw [← renAsSub,← renAsSub] at k
  exact k

inductive One (r : Rule) : {A : Type} → T A → T A → Nat → Prop where
  | var {A : Type} (x : A) : One r (var x) (var x) 0
  | app {A : Type} {m n p q : T A} {i j : Nat} :
      One r m p i → One r n q j → One r (app m n) (app p q) (i+j)
  | lam {A : Type} {m p : T (Option A)} {i : Nat} :
      One r m p i → One r (lam m) (lam p) i
  | root {A : Type} {m p : T (Option A)} {n q : T A} {i j : Nat} :
      One r m p i → One r n q j →
        One r (app (lam m) n) (sub (plug q) p) (i + mass (fee j) p + 1)
  | jump {A : Type} {b : T (Option A)} {x : T A} :
      Fits r (lam b) → Fits r x → One r (app (lam b) x) (closedIn r.value) 1

theorem agrees (h : One r m n i) : Agree m n := by
  induction h with
  | var => exact .beta .refl
  | app _ _ l k => exact Views.apply l k
  | lam _ k => exact Views.bind k
  | root _ _ l k => exact (Views.apply (Views.bind l) k).trans (.beta .root)
  | jump l k => exact stable l k

theorem rename (h : One r m n i) (f : A → B) : One r (ren f m) (ren f n) i := by
  induction h generalizing B with
  | var => exact .var _
  | app _ _ l k => exact .app (l _) (k _)
  | lam _ b => exact .lam (b _)
  | @root A m p n q i j _ _ l k =>
    rw [contractRen]
    have e := One.root (l (Option.map f)) (k f)
    rw [renMass] at e
    have a : (fun x => fee j (Option.map f x)) = (fee j : Option A → Nat) := by
      funext x; cases x <;> rfl
    rw [a] at e
    exact e
  | jump d e =>
    rw [renAsSub f (closedIn _),closedSub]
    exact .jump (fitsRen d f) (fitsRen e f)

theorem closedMass (z : Closed) (w : A → Nat) : mass w (closedIn z) = 0 := by
  rw [closedIn,renMass]
  have e : (fun x : Empty => w (Empty.elim x)) = fun _ => 0 := by funext x; cases x
  rw [e,zeroMass]

theorem subst (h : One r m n i) {s t : A → T B} {w : A → Nat}
    (k : ∀ x, One r (s x) (t x) (w x)) :
    One r (sub s m) (sub t n) (i + mass w n) := by
  have lift : ∀ {A B : Type} {s t : A → T B} {w : A → Nat},
      (∀ x, One r (s x) (t x) (w x)) →
      ∀ x, One r (up s x) (up t x) (push w x) := by
    intro _ _ _ _ _ d x
    cases x with
    | none => exact .var _
    | some x => exact rename (d x) some
  induction h generalizing B with
  | var => rw [Nat.zero_add]; exact k _
  | @app A m n p q i j _ _ l g =>
    rw [mass,show i+j+(mass w p+mass w q) = i+mass w p+(j+mass w q) by omega]
    exact .app (l k) (g k)
  | lam _ l => exact .lam (l (lift k))
  | @root A m p n q i j _ _ l g =>
    have d := One.root (l (lift k)) (g k)
    rw [feeSub,feeSum] at d
    rw [contractSub,plugMass]
    rw [show i + mass (fee j) p + 1 + (mass (fee (mass w q)) p + mass (push w) p) =
      i + mass (push w) p + (mass (fee j) p + mass (fee (mass w q)) p) + 1 by omega]
    exact d
  | jump d e =>
    rw [closedMass,closedSub]
    exact .jump (fitsSub d s) (fitsSub e s)

theorem contract {a b : T (Option A)} (l : One r a b i) (k : One r m n j) :
    One r (sub (plug m) a) (sub (plug n) b) (i + mass (fee j) b) := by
  apply subst l
  rintro (_|x)
  · exact k
  · exact .var _

theorem ordinary (r : Rule) (h : Par m n) : ∃ i, One r m n i := by
  induction h with
  | var => exact ⟨_,.var _⟩
  | lam _ ih =>
    obtain ⟨_,t⟩ := ih
    exact ⟨_,.lam t⟩
  | app _ _ ih jh =>
    obtain ⟨_,l⟩ := ih
    obtain ⟨_,k⟩ := jh
    exact ⟨_,.app l k⟩
  | root _ _ ih jh =>
    obtain ⟨_,l⟩ := ih
    obtain ⟨_,k⟩ := jh
    exact ⟨_,.root l k⟩

inductive Many (r : Rule) : T A → T A → Prop where
  | refl {m : T A} : Many r m m
  | step {m n p : T A} {i : Nat} : One r m n i → Many r n p → Many r m p

theorem beta (r : Rule) (h : Red m n) : Many r m n := by
  induction h with
  | refl => exact .refl
  | step l _ k =>
    obtain ⟨_,w⟩ := ordinary r l
    exact .step w k

theorem trans (l : Many r m n) (u : Many r n p) : Many r m p := by
  induction l with
  | refl => exact u
  | step l _ ih => exact .step l (ih u)

inductive Head (r : Rule) : T A → T A → Prop where
  | root {b : T (Option A)} {x : T A} : Head r (app (lam b) x) (sub (plug x) b)
  | jump {b : T (Option A)} {x : T A} :
      Fits r (lam b) → Fits r x → Head r (app (lam b) x) (closedIn r.value)
  | left {m n x : T A} : Head r m n → Head r (app m x) (app n x)

inductive Path (r : Rule) : T A → T A → Prop where
  | refl {m : T A} : Path r m m
  | step {m n p : T A} : Head r m n → Path r n p → Path r m p

inductive Inside (r : Rule) : T A → T A → Prop where
  | var (x : A) : Inside r (var x) (var x)
  | lam {a b : T (Option A)} {i : Nat} : One r a b i → Inside r (lam a) (lam b)
  | app {m n p q : T A} {i : Nat} : Inside r m p → One r n q i → Inside r (app m n) (app p q)

inductive Below (r : Rule) : T A → T A → Prop where
  | var (x : A) : Below r (var x) (var x)
  | lam {a b : T (Option A)} : Many r a b → Below r (lam a) (lam b)
  | app {m n p q : T A} : Below r m p → Many r n q → Below r (app m n) (app p q)

theorem chain (h : Path r m n) (k : Path r n p) : Path r m p := by
  induction h with
  | refl => exact k
  | step a _ ih => exact .step a (ih k)

theorem weak (h : Inside r m n) : ∃ i, One r m n i := by
  induction h with
  | var => exact ⟨_,.var _⟩
  | lam a => exact ⟨_,.lam a⟩
  | app _ b ih =>
    obtain ⟨_,l⟩ := ih
    exact ⟨_,.app l b⟩

theorem empty (r : Rule) (m : T A) : Below r m m := by
  induction m with
  | var => exact .var _
  | lam => exact .lam .refl
  | app _ _ ih _ => exact .app ih .refl

theorem thenBelow (h : Inside r m n) (k : Below r n p) : Below r m p := by
  induction h generalizing p with
  | var => exact k
  | lam a => cases k with | lam b => exact .lam (.step a b)
  | app _ b ih => cases k with | app l u => exact .app (ih l) (.step b u)

theorem zero (r : Rule) (v : T A) : One r v v 0 := by
  induction v with
  | var => exact .var _
  | app _ _ l k => exact .app l k
  | lam _ k => exact .lam k

theorem split (h : One r m n i) :
    Inside r m n ∨ ∃ t k, i = k+1 ∧ Head r m t ∧ One r t n k := by
  induction h with
  | var => exact .inl (.var _)
  | lam h => exact .inl (.lam h)
  | @app A m n p q i j _ u ih _ =>
    rcases ih with h | ⟨t,k,rfl,e,g⟩
    · exact .inl (.app h u)
    · exact .inr ⟨_,k+j,by omega,.left e,.app g u⟩
  | root l u => exact .inr ⟨_,_,rfl,.root,contract l u⟩
  | jump d e =>
    exact .inr ⟨_,0,rfl,.jump d e,zero _ _⟩

theorem first (h : One r m n i) : ∃ t, Path r m t ∧ Inside r t n := by
  induction i generalizing m with
  | zero =>
    rcases split h with g | ⟨_,_,e,_⟩
    · exact ⟨_,.refl,g⟩
    · cases e
  | succ i ih =>
    rcases split h with g | ⟨_,k,e,f,b⟩
    · exact ⟨_,.refl,g⟩
    · cases Nat.succ.inj e
      obtain ⟨_,p,u⟩ := ih b
      exact ⟨_,.step f p,u⟩

/-- Even if a head edit becomes possible only after internal steps,
    its two operands already have the right normal form. -/
theorem merge (h : Inside r m n) (k : Head r n p) : ∃ i, One r m p i := by
  induction h generalizing p with
  | var => cases k
  | lam => cases k
  | app g u ih =>
    cases k with
    | root => cases g with | lam l => exact ⟨_,.root l u⟩
    | jump a b =>
      cases g with
      | lam l => exact ⟨_,.jump ((Views.bind (agrees l)).trans a) ((agrees u).trans b)⟩
    | left f =>
      obtain ⟨_,l⟩ := ih f
      exact ⟨_,.app l u⟩

theorem postpone (h : Inside r m n) (k : Path r n p) :
    ∃ t, Path r m t ∧ Inside r t p := by
  induction k generalizing m with
  | refl => exact ⟨_,.refl,h⟩
  | step e _ ih =>
    obtain ⟨_,w⟩ := merge h e
    obtain ⟨_,a,b⟩ := first w
    obtain ⟨_,c,d⟩ := ih b
    exact ⟨_,chain a c,d⟩

theorem factor (h : Many r m n) : ∃ t, Path r m t ∧ Below r t n := by
  induction h with
  | refl => exact ⟨_,.refl,empty _ _⟩
  | step e _ ih =>
    obtain ⟨_,a,b⟩ := first e
    obtain ⟨_,c,d⟩ := ih
    obtain ⟨_,p,q⟩ := postpone b c
    exact ⟨_,chain a p,thenBelow q d⟩

end FrontierResearch.DuplicationGroups.Jump
