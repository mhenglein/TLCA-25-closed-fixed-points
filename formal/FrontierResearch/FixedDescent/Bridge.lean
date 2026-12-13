import FrontierResearch.FiniteIterates

/-! A collision gives the same mixed value by changing selected subterms
    in two different fixed points. The changes are syntactic, not β steps. -/
namespace FrontierResearch.FixedDescent.Bridge
open T Factor BohmSeed Bohm Probes
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {F H X Y W Z R P Q : Closed} {i j : Nat}

/-- Choose any subset of literal seed occurrences. The new term at
    each chosen site is closed, including when the site is under λ. -/
inductive Change (F : Closed) (i : Nat) (Y : Closed) :
    {A : Type} → T A → T A → Prop where
  | site {A : Type} : Change F i Y (seed (compile F) i : T A) (closedIn (const (pack Y)))
  | sym {A : Type} (x : A) : Change F i Y (var x) (var x)
  | ap {A : Type} {l r u v : T A} :
      Change F i Y l u → Change F i Y r v → Change F i Y (app l r) (app u v)
  | abs {A : Type} {a b : T (Option A)} :
      Change F i Y a b → Change F i Y (lam a) (lam b)

theorem unchanged (F : Closed) (i : Nat) (Y : Closed) (m : T A) : Change F i Y m m := by
  induction m with
  | var => exact .sym _
  | app _ _ l r => exact .ap l r
  | lam _ b => exact .abs b

/-- The chosen sites are exactly the tokens from one history. -/
theorem changeTrack {m : T A} {l : T B} {f : A → B} {g : Nat → B}
    (h : Track (compile F) i f g m l) (s : B → T A)
    (a : ∀ x, s (f x) = var x) (b : ∀ d, s (g d) = closedIn (const (pack Y))) :
    Change F i Y m (sub s l) := by
  induction h with
  | token d => rw [sub,b]; exact .site
  | sym x => rw [sub,a]; exact .sym _
  | ap _ _ l r => exact .ap (l s a b) (r s a b)
  | abs _ ih =>
    apply Change.abs
    apply ih
    · intro x
      cases x with
      | none => rfl
      | some x => simp only [Option.map, up, a, ren]
    · intro d
      simp only [Function.comp_apply, up, b, closedIn, renRen]
      congr 1
      funext x
      cases x

/-- A stronger conclusion than a single successful replacement. One
    reduct works for every continuation, even if it later creates new seeds. -/
def CanReach (F : Closed) (i : Nat) (Y W Z : Closed) : Prop :=
  ∃ Q, Red W Q ∧ ∀ P, Red Q P → ∃ R, Change F i Y P R ∧ Beta R Z

theorem replay {v : T Bool} (hy : Fixed F Y)
    (h : Beta (sub (fill X (sol F j)) v) W) :
    CanReach F j Y W (sub (fill X Y) v) := by
  have t : Track (compile F) j Empty.elim id (sub (fill X (sol F j)) v)
      (sub (fill (closedIn X) (Tail.readSeed F j (var 0))) v) := by
    apply trackSub
    intro a
    cases a with
    | false => exact Track.plain _
    | true => exact Tail.tracked _ _
  obtain ⟨Q,l,r⟩ := churchRosser.mp h
  refine ⟨Q,r,?_⟩
  intro P d
  obtain ⟨u,w,k,z⟩ := t.red (l.trans d)
  let s : Nat → Closed := fun _ => const (pack Y)
  have b : ∀ a, s (id a) = closedIn (const (pack Y)) := fun _ => (closedSelf _).symm
  refine ⟨_,changeTrack w s (fun x => nomatch x) b,?_⟩
  have eq := z s (fun _ _ => fixedLayer (packFixed hy) _)
  rw [subFill,closedSub,closedSelf,Tail.readSeedSub,sub] at eq
  apply eq.symm.trans
  apply betaFill .refl
  change Beta (Tail.trunc F j 0 Y) Y
  exact (Tail.truncClosed F j 0 Y).trans hy

/-- Both sides have the same mixed value. No fixedness of that value
    and no bound on the cost of joining the changed terms are assumed. -/
def Bridge (F : Closed) (i j : Nat) (X Y P Q : Closed) : Prop :=
  ∃ Z, CanReach F j Y P Z ∧ CanReach F i X Q Z

theorem collision (h : Beta (sol F i) (sol F j)) (ne : i ≠ j)
    (hx : Fixed F X) (hy : Fixed F Y)
    (p : Beta (H ·ₗ X) P) (q : Beta (H ·ₗ Y) Q) :
    Bridge F i j X Y P Q := by
  obtain ⟨k,a⟩ := axes h ne
  obtain ⟨u,b⟩ := a k (Nat.le_refl _)
  let v : T Bool := closedIn H ·ₗ u
  have l : Beta (sub (fill X (sol F j)) v) P := by
    simp only [v,sub,closedSub,closedSelf]
    exact (Beta.app .refl ((b X).1.trans (Tail.fixedIter hx _))).trans p
  have r : Beta (sub (fill Y (sol F i)) (FiniteIterates.rev v)) Q := by
    rw [FiniteIterates.revSub]
    simp only [v,sub,closedSub,closedSelf]
    exact (Beta.app .refl ((b Y).2.trans (Tail.fixedIter hy _))).trans q
  have t := replay hx r
  rw [FiniteIterates.revSub] at t
  exact ⟨_,replay hy l,t⟩

/-- A single pair of closed points and representatives suffices.
    The indices may be an arbitrary subsequence. -/
theorem separate (hx : Fixed F X) (hy : Fixed F Y)
    (p : Beta (H ·ₗ X) P) (q : Beta (H ·ₗ Y) Q)
    (f : Nat → Nat) (inj : ∀ a b, f a = f b → a = b)
    (no : ∀ a b, a ≠ b → ¬ Bridge F (f a) (f b) X Y P Q) : Infinite F := by
  refine ⟨fun a => sol F (f a), fun _ => solFixed _ _, ?_⟩
  intro a b h
  by_cases eq : a = b
  · exact eq
  exact (no a b eq (collision h (fun e => eq (inj _ _ e)) hx hy p q)).elim

/-- If the observations coincide, both empty changes already work. -/
theorem same (F : Closed) (i j : Nat) (X Y : Closed) (h : Beta P Q) :
    Bridge F i j X Y P Q := by
  exact ⟨Q, ⟨P,.refl, fun R d => ⟨R,unchanged _ _ _ _,d.sound.symm.trans h⟩⟩,
    ⟨Q,.refl, fun R d => ⟨R,unchanged _ _ _ _,d.sound.symm⟩⟩⟩

theorem packUnder (Z : Closed) :
    const (openPack (closedIn Z : T A)) = closedIn (const (pack Z)) := by
  simp only [const,openPack,closedIn,pack,ren,renRen]
  rfl

/-- Replace exactly the chosen occurrences by an expression in a new
    variable. No test for equality of β-classes takes place in a term. -/
theorem abstractSites {m n : T A} (d : Change F i Y m n)
    {f : A → B} {x : B} {s t : B → T A}
    (a : ∀ z, s (f z) = var z) (b : ∀ z, t (f z) = var z)
    (l : s x = closedIn (sol F i)) (r : t x = closedIn Y) :
    ∃ v : T B, Beta (sub s v) m ∧ Beta (sub t v) n := by
  induction d generalizing B with
  | @site A =>
    refine ⟨const (openPack (var x)),?_,?_⟩
    · have h := weaken (seedBack F i 0) (Empty.elim : Empty → A)
      rw [seedRen] at h
      change Beta (closedIn (const (pack (sol F i)))) _ at h
      simp only [const,openPack,sub,shift,l,up]
      rw [←packUnder] at h
      exact h
    · rw [←packUnder]
      simp only [const,openPack,sub,shift,r,up]
      exact .refl
  | sym z =>
    refine ⟨var (f z),?_,?_⟩
    · rw [sub,a]; exact .refl
    · rw [sub,b]; exact .refl
  | ap _ _ ih jh =>
    obtain ⟨u,h,k⟩ := ih a b l r
    obtain ⟨v,p,q⟩ := jh a b l r
    exact ⟨app u v,.app h p,.app k q⟩
  | abs _ ih =>
    obtain ⟨w,h,k⟩ := ih (f := Option.map f) (x := some x) (s := up s) (t := up t)
      (by intro z; cases z <;> simp only [Option.map,up,a,ren])
      (by intro z; cases z <;> simp only [Option.map,up,b,ren])
      (by rw [up,l,closedIn,renRen]; congr 1; funext z; cases z)
      (by rw [up,r,closedIn,renRen]; congr 1; funext z; cases z)
    exact ⟨lam w,.lam h,.lam k⟩

/-- One successful change, anywhere in the forward cone, already
    implies eventual availability on every continuation. -/
theorem oneChange (hy : Fixed F Y) (a : Red W P) (d : Change F i Y P R)
    (b : Beta R Z) : CanReach F i Y W Z := by
  obtain ⟨v,h,g⟩ := abstractSites d (f := Empty.elim) (x := true)
    (s := fill ident (sol F i)) (t := fill ident Y)
    (fun x => nomatch x) (fun x => nomatch x) (closedSelf _).symm (closedSelf _).symm
  obtain ⟨q,e,u⟩ := replay hy (h.trans a.sound.symm)
  refine ⟨q,e,fun p k => ?_⟩
  obtain ⟨z,t,w⟩ := u p k
  exact ⟨z,t,w.trans (g.trans b)⟩

/-- Reformulation using ordinary common reducts after the two changes. -/
theorem endpointIff (hx : Fixed F X) (hy : Fixed F Y) :
    Bridge F i j X Y P Q ↔
    ∃ A B C D R, Red P A ∧ Red Q B ∧ Change F j Y A C ∧ Change F i X B D ∧
      Red C R ∧ Red D R := by
  constructor
  · rintro ⟨Z,⟨a,l,h⟩,⟨b,r,k⟩⟩
    obtain ⟨c,u,t⟩ := h a .refl
    obtain ⟨d,v,w⟩ := k b .refl
    obtain ⟨R,p,q⟩ := churchRosser.mp (t.trans w.symm)
    exact ⟨a,b,c,d,R,l,r,u,v,p,q⟩
  · rintro ⟨a,b,c,d,R,l,r,u,v,p,q⟩
    exact ⟨R,oneChange hy l u p.sound,oneChange hx r v q.sound⟩

/-- A tagged first point automatically passes its own change test. -/
theorem tagged (i j : Nat) (hy : Fixed F Y) :
    Bridge F i j (sol F j) Y (sol F j) Y := by
  have a : Beta (sub (fill ident (sol F j)) (var true)) (sol F j) := .refl
  exact ⟨Y,replay hy a,⟨Y,.refl,fun R d => ⟨R,unchanged _ _ _ _,d.sound.symm⟩⟩⟩

theorem rigidWitness {n : Nat} : Rigid (witness n) := rigidLam (rigidSpine none n)

theorem noChangeNormal {m n : T A} (h : normal m = true) (d : Change F i Y m n) :
    m = n := by
  induction d with
  | site => contradiction
  | sym => rfl
  | abs _ ih => exact congrArg lam (ih h)
  | ap _ _ l r =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    rw [l (Bool.and_eq_true_iff.mp a).2,r b]

theorem identityNoBridge (i j : Nat) :
    ¬ Bridge ident i j ident (witness 1) ident (witness 1) := by
  intro b
  obtain ⟨a,c,d,e,R,p,q,u,v,l,r⟩ :=
    (endpointIff (identFixed ident) (identFixed (witness 1))).mp b
  cases Rigid.eq (rigidWitness (n := 0)) p
  cases Rigid.eq (rigidWitness (n := 1)) q
  cases noChangeNormal rfl u
  cases noChangeNormal rfl v
  exact Nat.zero_ne_one (witnessDistinct _ _ (l.sound.trans r.sound.symm))

/-- Distinct points alone need not rule out a bridge, even for I. -/
theorem identityHasBridge (i j : Nat) :
    Fixed ident (sol ident j) ∧ Fixed ident ident ∧ ¬ Beta (sol ident j) ident ∧
      Bridge ident i j (sol ident j) ident (sol ident j) ident := by
  refine ⟨solFixed _ _,identFixed _,?_,tagged _ _ (identFixed _)⟩
  intro h
  have p : Beta (sub (fill ident (sol ident j)) (var true)) ident := h
  obtain ⟨q,d,w⟩ := replay (identFixed (witness 1)) p
  cases Rigid.eq (rigidWitness (n := 0)) d
  obtain ⟨r,t,b⟩ := w _ .refl
  cases noChangeNormal rfl t
  exact Nat.zero_ne_one (witnessDistinct 0 1 b)

end FrontierResearch.FixedDescent.Bridge
