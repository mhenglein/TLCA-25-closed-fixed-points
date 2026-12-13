import FrontierResearch

/-! Nonerasing functions, with fixed points in the full closed calculus.
    Keep the argument open until the final marker comparison. -/
namespace FrontierResearch.Relevant
open T
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {x : A} {m n : T A} {s t : A → T B} {i j : Nat}

def Uses {A : Type} (x : A) : T A → Prop
  | var y => x = y
  | app l r => Uses x l ∨ Uses x r
  | lam b => Uses (some x) b

def LambdaI : {A : Type} → T A → Prop
  | _, var _ => True
  | _, app l r => LambdaI l ∧ LambdaI r
  | _, lam b => Uses none b ∧ LambdaI b

theorem Uses.rename (h : Uses x m) (f : A → B) : Uses (f x) (ren f m) := by
  induction m generalizing B with
  | var y => exact congrArg f (show x = y from h)
  | app _ _ l r => exact Or.imp (fun a => l a f) (fun a => r a f) h
  | lam _ ih => exact ih h (Option.map f)

theorem LambdaI.rename (h : LambdaI m) (f : A → B) : LambdaI (ren f m) := by
  induction m generalizing B with
  | var => trivial
  | app _ _ l r => exact ⟨l h.1 f,r h.2 f⟩
  | lam _ ih => exact ⟨h.1.rename (Option.map f),ih h.2 (Option.map f)⟩

theorem Uses.subst {y : B} (h : Uses x m) (k : Uses y (s x)) : Uses y (sub s m) := by
  induction m generalizing B with
  | var z => cases (show x = z from h); exact k
  | app _ _ l r => exact Or.imp (fun a => l a k) (fun a => r a k) h
  | lam _ ih => exact ih (x := some x) (s := up s) h (k.rename some)

theorem LambdaI.subst (h : LambdaI m) (k : ∀ x, LambdaI (s x)) : LambdaI (sub s m) := by
  induction m generalizing B with
  | var x => exact k x
  | app _ _ l r => exact ⟨l h.1 k,r h.2 k⟩
  | lam _ ih =>
    refine ⟨h.1.subst (s := up s) (y := none) rfl, ih h.2 ?_⟩
    rintro (_ | x)
    · trivial
    · exact (k x).rename some

/-- A contracted argument survives because the reduced body still uses its binder. -/
theorem preserve (p : Par m n) (h : LambdaI m) :
    LambdaI n ∧ ∀ x, Uses x m → Uses x n := by
  induction p with
  | var => exact ⟨h,fun _ a => a⟩
  | app _ _ l r =>
    obtain ⟨u,a⟩ := l h.1
    obtain ⟨v,b⟩ := r h.2
    exact ⟨⟨u,v⟩,fun x => Or.imp (a x) (b x)⟩
  | lam _ ih =>
    obtain ⟨u,a⟩ := ih h.2
    exact ⟨⟨a none h.1,u⟩,fun x => a (some x)⟩
  | @root _ _ _ _ q _ _ l r =>
    obtain ⟨u,a⟩ := l h.1.2
    obtain ⟨v,b⟩ := r h.2
    refine ⟨u.subst (s := plug q) ?_,?_⟩
    · rintro (_ | x)
      · exact v
      · trivial
    · intro x e
      rcases e with e | e
      · exact (a (some x) e).subst (s := plug q) rfl
      · exact (a none h.1.1).subst (s := plug q) (b x e)

theorem retained (r : Red m n) (h : LambdaI m) (a : Uses x m) :
    LambdaI n ∧ Uses x n := by
  induction r with
  | refl => exact ⟨h,a⟩
  | step p _ ih =>
    obtain ⟨k,d⟩ := preserve p h
    exact ih k (d x a)

def numeral (i : Nat) : T A := lam (spine none i)
def omega : T A := numeral 1 ·ₗ numeral 1
def mark (i : Nat) : T A := omega ·ₗ lam (numeral i)

theorem renSpine (f : A → B) (x : A) (i : Nat) :
    ren f (spine x i) = spine (f x) i := by
  induction i with
  | zero => rfl
  | succ _ ih => rw [spine,ren,ih]; rfl

theorem markRen (f : A → B) (i : Nat) : ren f (mark i) = mark i := by
  simp only [mark,omega,numeral,ren,renSpine,Option.map_none]

theorem markRigid (i : Nat) : Rigid (mark i : T A) := by
  have d : Rigid (numeral 1 : T A) := rigidLam (rigidSpine _ 1)
  have r : Rigid (omega : T A) := by
    intro n p
    cases p with
    | app l a => cases d l; cases d a; rfl
    | root l a => cases d a; cases rigidSpine none 1 l; rfl
  intro n p
  cases p with
  | app l a =>
    cases r l
    cases rigidLam (rigidLam (rigidSpine none i)) a
    rfl

/-- Under a binder the new variable stays a variable. -/
def Filling (i : Nat) (s : A → T B) := ∀ x, (∃ y, s x = var y) ∨ s x = mark i

theorem Filling.lift (a : Filling i s) : Filling i (up s) := by
  rintro (_ | x)
  · exact .inl ⟨_,rfl⟩
  rcases a x with ⟨y,p⟩ | p
  · exact .inl ⟨some y,by rw [up,p]; rfl⟩
  · exact .inr (by rw [up,p,markRen])

theorem Filling.rigid (a : Filling i s) (x : A) : Rigid (s x) := by
  rcases a x with ⟨y,p⟩ | p
  · rw [p]; exact rigidSpine _ 0
  · rw [p]; exact markRigid _

theorem Filling.head (a : Filling i s) {b : T (Option B)} (e : sub s m = lam b) :
    ∃ p, m = lam p := by
  cases m with
  | lam p => exact ⟨_,rfl⟩
  | app => cases e
  | var x =>
    rw [sub] at e
    rcases a x with ⟨_,p⟩ | p <;> rw [p] at e <;> cases e

/-- A contraction cannot straddle the boundary of an inserted marker. -/
theorem Filling.step (a : Filling i s) {z : T B} (p : Par (sub s m) z) :
    ∃ n, Par m n ∧ sub s n = z := by
  induction m generalizing B with
  | var x => exact ⟨_,.refl _,(a.rigid x p).symm⟩
  | lam _ ih =>
    cases p with
    | lam l =>
      obtain ⟨_,h,d⟩ := ih a.lift l
      exact ⟨_,.lam h,congrArg lam d⟩
  | app l r ih jh =>
    rw [sub] at p
    generalize eq : sub s l = u at p
    cases p with
    | app f g =>
      rw [← eq] at f
      obtain ⟨_,b,k⟩ := ih a f
      obtain ⟨_,c,d⟩ := jh a g
      exact ⟨_,.app b c,by rw [sub,k,d]⟩
    | root f g =>
      obtain ⟨_,rfl⟩ := a.head eq
      have y := Par.lam f
      rw [← eq] at y
      obtain ⟨_,b,k⟩ := ih a y
      obtain ⟨_,c,d⟩ := jh a g
      cases b with
      | lam b =>
        exact ⟨_,.root b c,by rw [contractSub,d,lam.inj k]⟩

theorem Filling.pull (a : Filling i s) {z : T B} (p : Red (sub s m) z) :
    ∃ n, Red m n ∧ sub s n = z := by
  generalize e : sub s m = y at p
  induction p generalizing m with
  | refl => exact ⟨_,.refl,e⟩
  | step p _ ih =>
    rw [← e] at p
    obtain ⟨_,b,k⟩ := a.step p
    obtain ⟨_,c,d⟩ := ih k
    exact ⟨_,.step b c,d⟩

theorem noOuter (i : Nat) : ¬ Uses (none : Option A) (numeral i) := by
  change ¬ Uses (some none : Option (Option A)) (spine none i)
  induction i with
  | zero => intro h; cases h
  | succ i ih =>
    rintro (h | h)
    · cases h
    · exact ih h

/-- The unused binder in a marker cannot come from the open λI context. -/
theorem Filling.noVacuous (a : Filling j s) (h : LambdaI m) :
    sub s m ≠ lam (numeral i) := by
  intro e
  obtain ⟨u,rfl⟩ := a.head e
  have w : Uses none (sub (up s) u) := h.1.subst (s := up s) rfl
  rw [lam.inj e] at w
  exact noOuter _ w

theorem Filling.read (a : Filling j s) (h : LambdaI m) (e : sub s m = mark i) :
    j = i := by
  cases m with
  | var x =>
    rw [sub] at e
    rcases a x with ⟨_,p⟩ | p <;> rw [p] at e
    · cases e
    · exact spineInj _ _ _ (lam.inj (lam.inj (app.inj e).2))
  | app => exact False.elim (a.noVacuous h.2 (app.inj e).2)
  | lam => cases e

theorem compare (a : Filling i s) (b : Filling j t) (h : LambdaI m) (k : LambdaI n)
    (u : Uses x m) (v : s x = mark i) (eq : sub s m = sub t n) : i = j := by
  induction m generalizing B with
  | var y =>
    cases (show x = y from u)
    exact (b.read k (eq.symm.trans v)).symm
  | lam l ih =>
    obtain ⟨_,rfl⟩ := b.head eq.symm
    exact ih a.lift b.lift h.2 k.2 u (by rw [up,v,markRen]) (lam.inj eq)
  | app l r ih jh =>
    cases n with
    | var y =>
      rw [sub] at eq
      rcases b y with ⟨_,p⟩ | p
      · rw [p] at eq; cases eq
      · exact a.read h (eq.trans p)
    | lam => cases eq
    | app =>
      rcases u with u | u
      · exact ih a b h.1 k.1 u v (app.inj eq).1
      · exact jh a b h.2 k.2 u v (app.inj eq).2

/-- One occurrence suffices, wherever the open argument moves. -/
theorem separate (h : LambdaI m) (u : Uses x m)
    (e : Beta (sub (fun _ => mark i) m : Closed) (sub (fun _ => mark j) m)) : i = j := by
  have a : Filling i (fun _ : A => (mark i : Closed)) := fun _ => .inr rfl
  have b : Filling j (fun _ : A => (mark j : Closed)) := fun _ => .inr rfl
  obtain ⟨_,p,q⟩ := churchRosser.mp e
  obtain ⟨_,r,d⟩ := a.pull p
  obtain ⟨_,w,f⟩ := b.pull q
  obtain ⟨l,y⟩ := retained r h u
  exact compare a b l (retained w h u).1 y rfl (d.trans f.symm)

variable {F G : Closed}

/-- λd p. G (d d p) -/
def seed (G : Closed) : Closed :=
  lam (lam (ren some (ren some G) ·ₗ (var (some none) ·ₗ var (some none) ·ₗ var none)))

def solution (G : Closed) (i : Nat) : Closed := seed G ·ₗ seed G ·ₗ mark i

theorem solutionFixed (G : Closed) (i : Nat) : Fixed G (solution G i) := by
  unfold Fixed solution
  apply Beta.symm
  apply Beta.trans (.app Beta.root .refl)
  rw [sub]
  apply Beta.trans Beta.root
  have shift : sub (up (plug (seed G))) (ren some (ren some G)) = ren some G := by
    rw [subRen]
    exact (renSub (ren some G) (plug (seed G)) some).symm.trans (by rw [cancel])
  simp only [sub,shift,up,plug,cancel]
  exact .refl

theorem seedI (h : LambdaI G) : LambdaI (seed G) :=
  ⟨.inr (.inl (.inl rfl)),.inr (.inr rfl),(h.rename some).rename some,
    ⟨True.intro,True.intro⟩,True.intro⟩

theorem solutionInj (h : LambdaI G) (i j : Nat)
    (e : Beta (solution G i) (solution G j)) : i = j := by
  let m : T (Option Empty) := ren some (seed G ·ₗ seed G) ·ₗ var none
  have hm : LambdaI m := ⟨⟨(seedI h).rename some,(seedI h).rename some⟩,True.intro⟩
  have q (k : Nat) : sub (fun _ => mark k) m = solution G k := by
    have f : (fun _ : Option Empty => (mark k : Closed)) = plug (mark k) := by
      funext x
      cases x with
      | none => rfl
      | some y => nomatch y
    rw [f]
    unfold m
    rw [sub,cancel]; rfl
  exact separate hm (x := none) (.inr rfl) (by rw [q,q]; exact e)

/-- Only the function needs a λI representative. The points are unrestricted. -/
theorem infiniteOfLambdaI (e : Beta F G) (h : LambdaI G) : Infinite F :=
  ⟨solution G,fun i => (Beta.app e .refl).trans (solutionFixed G i),solutionInj h⟩

theorem omegaExample : Infinite (omega : Closed) :=
  infiniteOfLambdaI .refl ⟨⟨.inl rfl,True.intro,True.intro⟩,
                           ⟨.inl rfl,True.intro,True.intro⟩⟩

theorem identityExample : Infinite ident :=
  infiniteOfLambdaI .refl ⟨rfl,True.intro⟩

theorem noErasingExample : ¬ ∃ G, Beta (const ident) G ∧ LambdaI G := by
  rintro ⟨G,e,h⟩
  obtain ⟨x,p,d⟩ := infiniteOfLambdaI e h
  obtain ⟨y,_,k⟩ := singleton ident
  exact Nat.zero_ne_one (d 0 1 ((k _ (p 0)).trans (k _ (p 1)).symm))

end FrontierResearch.Relevant
