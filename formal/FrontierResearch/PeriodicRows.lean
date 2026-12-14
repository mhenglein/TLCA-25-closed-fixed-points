import FrontierResearch.EquationHistories

/-! Independent prescriptions of periodic histories in the closed β calculus.
    The same source rows work for every period, including period one. -/
namespace FrontierResearch.PeriodicRows
open T Data D Histories Equations EquationStreams RawChange.Ground
open EquationHistories (row store Independent)
open Injective (box fst snd it itCongr itAdd Periodic)
local infixl:70 " ·ₗ " => T.app
variable {F G A B x y a b : Closed} {P U : Closed → Prop} {R : Rel}
variable {s : Nat → Closed} {w : Nat → Nat → Closed}

/-- The certificate is a positive exponent and a conversion, with no
    requirement that the exponent be least. -/
theorem periodSearch (F : Closed) : Search (Periodic F) := by
  let f := syntaxOf F
  let check := fun x s => comparison.verify (p (p (power f (ns (l s)) x) x) (r s))
  refine ⟨check,comparison.build.after (.pair (.pair
    ((powerBuild f).two (.pair (.fixed _) (.left (.right .input))) (.left .input))
    (.left .input)) (.right (.right .input))),?_⟩
  intro x
  constructor
  · rintro ⟨i,e⟩
    obtain ⟨t,b⟩ := (comparison.correct _ _).mp e
    refine ⟨p (unary i) t,?_⟩
    simp only [check,l,r,f,powerCode,ns,depth,depthUnary]
    exact b
  · rintro ⟨s,b⟩
    simp only [check,f,powerCode,ns,depth] at b
    exact ⟨_,(comparison.correct _ _).mpr ⟨_,b⟩⟩

def Bad (U P : Closed → Prop) (x : Closed) :=
  ∃ y a b : Closed, U y ∧ Extend x y a b ∧ P (a ·ₗ b)

/-- Allow any positively searchable, β-closed pool of right sides. -/
theorem searchBad (u₀ : Search U) (c : DeedBox.Missed.ClosedUnder U)
    (p₀ : Search P) (t : Stable P) : Search (Bad U P) := by
  obtain ⟨f,g,test⟩ := p₀
  obtain ⟨h,hb,q⟩ := checkedSearch g
  obtain ⟨v,vb,verified⟩ := u₀
  let code := fun s => syntaxOf (Interpret.term (l s))
  let run := fun x s => pick (v (code s) (l (r s))) (h (p x (code s)) (r (r s))) (p z z)
  have u : Build (fun d => code (r d)) := Interpret.codeBuild.after (.left (.right .input))
  refine ⟨run,.casesD (vb.two u (.left (.right (.right .input))))
    (hb.two (.pair (.left .input) u) (.right (.right (.right .input)))) (.fixed _),?_⟩
  intro x
  constructor
  · rintro ⟨y,a,b,m,e,d⟩
    obtain ⟨i,k⟩ := Interpret.covers y
    obtain ⟨s,bv⟩ := (verified _).mp (c k.symm m)
    obtain ⟨l₁,l₂,_,_,eq,m₁,m₂⟩ := Equations.complete (Equations.replace k.symm e)
    obtain ⟨r₁,e₁⟩ := (test _).mp (t m₁.symm m₂.symm d)
    have b₁ : Checked f (x ·ₗ Interpret.term i) := ⟨l₁,l₂,r₁,by rw [eq]; exact e₁⟩
    obtain ⟨r₂,e₂⟩ := (q _).mp b₁
    refine ⟨p i (p s r₂),?_⟩
    change pick (v (syntaxOf (Interpret.term i)) s) (h (syntaxOf (x ·ₗ Interpret.term i)) r₂) _ = z
    rw [bv,e₂]; rfl
  · rintro ⟨s,e⟩
    unfold run at e
    cases j : v (code s) (l (r s)) with
    | p _ _ => rw [j] at e; cases e
    | z =>
      rw [j] at e
      let y := Interpret.term (l s)
      obtain ⟨i,l,k,bh⟩ := (q (x ·ₗ y)).mpr ⟨r (r s),e⟩
      obtain ⟨a,b,m,rh⟩ := sound x y i l
      rw [m] at bh
      exact ⟨y,a,b,(verified _).mpr ⟨_,j⟩,rh,(test _).mpr ⟨_,bh⟩⟩

/-- To absorb a delay of n choose a preimage at that depth. The
    preimage need not be the initial right side or even belong to U. -/
theorem delayed (h : Beta x (it G n a)) (d : Beta (it G n b) y)
    (e : Extend x y A B) : Extend a b A B := by
  have k : Extend a b (it G n a) (it G n b) := by
    clear e h d
    induction n with
    | zero => exact .add ⟨rfl,rfl⟩
    | succ _ ih => exact .apply (.base .refl) ih
  refine least (generated _) ?_ e
  rintro _ _ ⟨rfl,rfl⟩
  exact .chain (.base h) (.chain k (.base d))

theorem history (G : Closed) (d : Detects R) (u : Search U)
    (c : DeedBox.Missed.ClosedUnder U) (deep : ∀ y, U y → Tail.deep G y) :
    ∃ s, Back G s ∧ ∀ t : Closed, U t → ∀ a b, R a b → ¬ Extend (s 0) t a b := by
  obtain ⟨P,v,t,dis,all⟩ := d
  obtain ⟨z,m⟩ := protect v dis
  have ok : Safe G z (Bad U P) := by
    rintro n x h ⟨y,a,b,f,e,bad⟩
    obtain ⟨pre,wit⟩ := deep y f n
    obtain ⟨_,_,l,j,avoid⟩ := m pre a b (delayed h wit e)
    exact avoid (t l.symm j.symm bad)
  obtain ⟨s,g,k,_⟩ := avoid listing (searchBad u c v t) emptySearch ok
    (A := z) (B := z) (fun _ _ _ b => b)
  exact ⟨s,g,fun y f a b i e => k ⟨y,a,b,f,e,all _ _ i⟩⟩

/-- Reading a stored column, or a single cell, commutes with iteration. -/
theorem firstIter (G t : Closed) (n : Nat) :
    Beta (fst (it (StreamGap.step G) n t)) (it G n (fst t)) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    exact (Beta.app (StreamGap.run _ _) .refl).trans
      ((Injective.fstBox _ _).trans (.app .refl ih))

theorem coordIter (F t : Closed) (i n : Nat) :
    Beta (coord i (it (mapper F) n t)) (it F n (coord i t)) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact (coordMap _ _ _).trans (.app .refl ih)

theorem pairIter (F x y : Closed) (n : Nat) :
    Beta (it (mapper F) n (box x y)) (box (it F n x) (it (mapper F) n y)) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    exact (Beta.app .refl ih).trans ((unfoldMap _ _).trans
      (Injective.boxCongr (.app .refl (Injective.fstBox _ _))
        (.app .refl (Injective.sndBox _ _))))

/-- A finite list of periodic entries has a common positive period.
    No bound is required for the other entries of w. -/
theorem column (F : Closed) (n : Nat) (w : Nat → Closed) (p : ∀ i, Periodic F (w i)) :
    Periodic (mapper F) (fill (point (mapper F)) n w) := by
  induction n generalizing w with
  | zero => exact ⟨0,pointFixed _⟩
  | succ n ih =>
    obtain ⟨i,f⟩ := p 0
    obtain ⟨j,g⟩ := ih (fun k => w (k+1)) (fun k => p (k+1))
    have l := Injective.times f (j+1)
    have r := Injective.times g (i+1)
    rw [Nat.mul_comm] at r
    obtain ⟨k,d⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos i) (Nat.succ_pos j)))
    rw [d] at l r
    exact ⟨k,(pairIter _ _ _ _).trans (Injective.boxCongr l r)⟩

/-- Close the storage loop by one finite fixed point construction.
    Equality of all observations alone would not imply β-conversion. -/
theorem pack (p : Periodic G x) :
    ∃ t, Periodic (StreamGap.step G) t ∧ Beta (fst t) x := by
  obtain ⟨n,h⟩ := p
  let H := StreamGap.step G
  let f := lam (box (ren some x) (it (ren some H) n (var none)))
  let t := point f
  have loop : Beta t (box x (it H n t)) := by
    apply (pointFixed f).symm.trans
    apply Beta.trans Beta.root
    rw [Injective.subBox,cancel,Injective.itSub,cancel]
    exact .refl
  have a : Beta (fst t) x := (Beta.app loop .refl).trans (Injective.fstBox _ _)
  refine ⟨t,⟨n,(StreamGap.run G (it H n t)).trans
    ((Injective.boxCongr ?_ .refl).trans loop.symm)⟩,a⟩
  exact (Beta.app .refl (firstIter G t n)).trans ((itCongr .refl (n+1) a).trans h)

theorem cell (p : Periodic (store F) x) (i : Nat) : Periodic F (coord i (fst x)) := by
  obtain ⟨k,h⟩ := p
  exact ⟨k,(coordIter _ _ _ _).symm.trans (under betaTheory
    ((firstIter _ _ _).symm.trans (.app h .refl)) i)⟩

theorem previous (p : Periodic G x) : ∃ y, Periodic G y ∧ Beta (G ·ₗ y) x := by
  obtain ⟨k,h⟩ := p
  have l := itCongr (.refl (m := G)) k h
  rw [← itAdd,Nat.add_comm,itAdd] at l
  exact ⟨it G k x,⟨k,l⟩,h⟩

def Cycles (F : Closed) (w : Nat → Nat → Closed) :=
  ∀ i, Back F (w i) ∧ ∀ j, Periodic F (w i j)

def assign (x w : Nat → Nat → Closed) (a b : Closed) :=
  ∃ i j, a = x i j ∧ b = w i j

def SafeRows (F : Closed) (x : Nat → Nat → Closed) (R : Rel) :=
  ∀ w, Cycles F w → ∀ a b, R a b → ¬ Gen (assign x w) a b

/-- Pull an equation at the start down one stored tail per time.
    Cancellation uses only the two periodic values in β, never the
    source row or a cancellation law in the extended congruence. -/
theorem matchTime (g : Back (store F) s) (p : Periodic (store F) x)
    (c : Cycles F w) (start : Beta (coord i (fst x)) (w i 0)) (j : Nat) :
    Extend (s 0) x (row s i j) (w i j) := by
  have aux (k : Nat) : ∃ t, Periodic (store F) t ∧ Extend (s 0) x (s k) t ∧
      Beta (coord i (fst t)) (w i k) := by
    induction k with
    | zero => exact ⟨x,p,.add ⟨rfl,rfl⟩,start⟩
    | succ k ih =>
      obtain ⟨t,u,h,v⟩ := ih
      obtain ⟨r,a,b⟩ := previous u
      have l : Extend (s 0) x (store F ·ₗ s (k+1)) (store F ·ₗ r) :=
        .chain (.base (g k)) (.chain h (.base b.symm))
      have tail (z : Closed) : Beta (snd (store F ·ₗ z)) z :=
        (Beta.app (StreamGap.run _ _) .refl).trans (Injective.sndBox _ _)
      refine ⟨r,a,along (generated _) (.apply l (.base .refl)) (tail _) (tail _),
        Injective.cancelPeriodic (cell a i) ((c i).2 (k+1)) ?_⟩
      have head : Beta (mapper F ·ₗ fst r) (fst t) :=
        (firstIter (mapper F) r 1).symm.trans (.app b .refl)
      exact (coordMap F i (fst r)).symm.trans
        ((under betaTheory head i).trans (v.trans ((c i).1 k).symm))
  obtain ⟨_,_,h,v⟩ := aux j
  exact .chain (under (generated _) (.apply h (.base .refl)) i) (.base v)

theorem realize (g : Back (store F) s) (c : Cycles F w)
    (e : Gen (assign (row s) w) a b) :
    ∃ t, Periodic (store F) t ∧ Extend (s 0) t a b := by
  let P := fun i (r : Rel) => ∀ j, r (row s i j) (w i j)
  have req : ∀ a b, assign (row s) w a b → ∃ i, ∀ r : Rel, Theory r → P i r → r a b := by
    rintro _ _ ⟨i,j,rfl,rfl⟩
    exact ⟨i,fun _ _ h => h j⟩
  obtain ⟨n,h⟩ := finiteUse e P req
  let z := fun i => w i 0
  obtain ⟨t,u,v⟩ := pack (column F n z (fun i => (c i).2 0))
  exact ⟨t,u,h _ (generated _) (fun i l =>
    matchTime g u c ((under betaTheory v i).trans (reads _ z l)))⟩

/-- One array works both for moving phases without the extra equation
    and for the earlier fixed assignments with the equation. -/
theorem independent (F : Closed) (d : Detects R) :
    ∃ s, Back (store F) s ∧ Independent F s R ∧ SafeRows F (row s) R := by
  obtain ⟨s,g,h⟩ := history (store F) d (periodSearch _)
    (fun e p => Injective.periodicCongr .refl e p) (fun _ p => Tail.once (Tail.periodDeep p))
  refine ⟨s,g,?_,?_⟩
  · intro w all a b r e
    obtain ⟨t,k,l⟩ := EquationHistories.realize g all e
    exact h t ⟨0,k⟩ a b r l
  · intro w c a b r e
    obtain ⟨t,k,l⟩ := realize g c e
    exact h t k a b r l

theorem prescribed (F : Closed) (D : List (Closed × Closed))
    (h : ∀ ab ∈ D, ¬ Beta ab.1 ab.2) :
    ∃ x, (∀ i, Back F (x i)) ∧ SafeRows F x (fun a b => (a,b) ∈ D) := by
  obtain ⟨s,g,_,t⟩ := independent F (pairsTest _ h)
  exact ⟨row s,EquationHistories.backward g,t⟩

/-- When the original fixed set is finite, even the choice of which
    original pair to identify can be made after the assignment. -/
theorem finite (fin : ¬ Infinite F) (p : Fixed F A) (q : Fixed F B) (n : ¬ Beta A B) :
    ∃ x, (∀ i, Back F (x i)) ∧ (∀ i, ¬ Ends F (x i 0)) ∧
      (∀ i j, Meet F (x i 0) (x j 0) → i = j) ∧ SafeRows F x (Different F) := by
  obtain ⟨s,g,h,t⟩ := independent F (finiteTest fin)
  exact ⟨row s,EquationHistories.backward g,EquationHistories.noEnd g h p q n,
    EquationHistories.components g h p q ⟨p,q,n⟩,t⟩

def Collision (F : Closed) (x : Nat → Nat → Closed) :=
  ∃ w, Cycles F w ∧ ∃ a b, Different F a b ∧ Gen (assign x w) a b

theorem infinite (p : Fixed F A) (q : Fixed F B) (n : ¬ Beta A B)
    (h : ∀ x : Nat → Nat → Closed, (∀ i, Back F (x i)) →
      (∀ i, ¬ Ends F (x i 0)) → (∀ i j, Meet F (x i 0) (x j 0) → i = j) →
      Collision F x) : Infinite F := by
  apply Classical.byContradiction
  intro fin
  obtain ⟨x,g,k,l,t⟩ := finite fin p q n
  obtain ⟨w,c,a,b,d,e⟩ := h x g k l
  exact t w c a b d e

/-- The earlier test is a special case, with constant target histories. -/
theorem stationary {x : Nat → Nat → Closed} (u : EquationHistories.Collision F x) :
    Collision F x := by
  obtain ⟨w,f,a,b,d,e⟩ := u
  refine ⟨fun i _ => w i,fun i => ⟨fun _ => f i,fun _ => ⟨0,f i⟩⟩,a,b,d,?_⟩
  exact least (generated _) (fun h => .add h) e

/-- A finite union of cycles is covered by finitely many representatives.
    The period supplied for a term need not be its least one. -/
def Orbit (F : Closed) (l : List Closed) (x : Closed) :=
  ∃ z ∈ l, ∃ n, Beta (it F n z) x

theorem cover {l : List Closed} (h : ∀ z ∈ l, Periodic F z) :
    ∃ L : List Closed, ∀ x, Orbit F l x → ∃ a ∈ L, Beta a x := by
  induction l with
  | nil =>
    refine ⟨[],?_⟩
    rintro _ ⟨_,h,_⟩
    cases h
  | cons v l ih =>
    obtain ⟨k,f⟩ := h v (.head _)
    obtain ⟨L,g⟩ := ih (fun z m => h z (.tail _ m))
    refine ⟨((List.range (k+1)).map fun i => it F i v) ++ L,?_⟩
    rintro x ⟨z,m,n,e⟩
    rcases List.mem_cons.mp m with rfl | r
    · have t := itCongr (.refl (m := F)) (n % (k+1)) (Injective.times f (n / (k+1)))
      rw [← itAdd,Nat.add_comm,Nat.mod_add_div] at t
      exact ⟨_,List.mem_append.mpr (.inl (List.mem_map.mpr
        ⟨_,List.mem_range.mpr (Nat.mod_lt n (Nat.succ_pos k)),rfl⟩)),t.symm.trans e⟩
    · obtain ⟨a,b,c⟩ := g x ⟨z,r,n,e⟩
      exact ⟨a,List.mem_append.mpr (.inr b),c⟩

/-- Only the finite choice of the table uses classical logic.
    The search never attempts to decide inequivalence of arbitrary terms. -/
theorem protectOrbit {l : List Closed} (h : ∀ z ∈ l, Periodic F z) :
    ∃ x, (∀ i, Back F (x i)) ∧ ∀ w, Cycles F w → ∀ a b,
      Orbit F l a → Orbit F l b → Gen (assign x w) a b → Beta a b := by
  classical
  obtain ⟨L,c⟩ := cover h
  let D := L.flatMap fun a =>
    (L.filter fun b => decide (¬ Beta a b)).map (fun b => (a,b))
  have ok : ∀ ab ∈ D, ¬ Beta ab.1 ab.2 := by
    intro ab m
    obtain ⟨a,_,k⟩ := List.mem_flatMap.mp m
    obtain ⟨b,g,rfl⟩ := List.mem_map.mp k
    exact of_decide_eq_true (List.mem_filter.mp g).2
  obtain ⟨x,g,t⟩ := prescribed F D ok
  refine ⟨x,g,?_⟩
  intro w p a b u v e
  obtain ⟨a',ma,ra⟩ := c a u
  obtain ⟨b',mb,rb⟩ := c b v
  apply Classical.byContradiction
  intro ne
  have n : ¬ Beta a' b' := fun s => ne (ra.symm.trans (s.trans rb))
  have m : (a',b') ∈ D := List.mem_flatMap.mpr ⟨a',ma,List.mem_map.mpr
    ⟨b',List.mem_filter.mpr ⟨mb,decide_eq_true n⟩,rfl⟩⟩
  exact t w p _ _ m (.chain (.base ra) (.chain e (.base rb.symm)))

/-- The phase read after any prescribed forward offset can be selected in advance. -/
theorem phase (h : Periodic F a) (m : Nat) :
    ∃ v, Back F v ∧ (∀ j, Periodic F (v j)) ∧ Beta (it F m (v 0)) a := by
  let S := {z : Closed // Periodic F z}
  let next (z : S) : S := ⟨Classical.choose (previous z.2),
    (Classical.choose_spec (previous z.2)).1⟩
  let u : Nat → S := Nat.rec ⟨a,h⟩ (fun _ z => next z)
  have g : Back F (fun j => (u j).1) := fun j => (Classical.choose_spec (previous (u j).2)).2
  have k := g.history 0 m
  rw [Nat.zero_add] at k
  exact ⟨fun j => (u (m+j)).1,fun j => g (m+j),fun j => (u (m+j)).2,k⟩

theorem atTime (x : Nat → Nat → Closed) (w : Nat → Nat → Closed) (i m : Nat)
    (e : Beta (it F m (w i 0)) a) :
    Gen (assign x w) (it F m (x i 0)) a := by
  have h (n : Nat) : Gen (assign x w) (it F n (x i 0)) (it F n (w i 0)) := by
    induction n with
    | zero => exact .add ⟨i,0,rfl,rfl⟩
    | succ _ ih => exact .apply (.base .refl) ih
  exact .chain (h m) (.base e)

/-- Beyond any specified finite collection of cycles, find disjoint
    complete orbits. Every repetition on any one of them must give
    a return time common to the entire collection. Pure β throughout. -/
theorem beyond {l : List Closed} (h : ∀ z ∈ l, Periodic F z)
    (a : A ∈ l) (b : B ∈ l) (ne : ¬ Beta A B) :
    ∃ x : Nat → Nat → Closed, (∀ i, Back F (x i)) ∧
      (∀ i j, Meet F (x i 0) (x j 0) → i = j) ∧
      (∀ i z, z ∈ l → ¬ Meet F (x i 0) z) ∧
      ∀ i m d, Beta (it F m (x i 0)) (it F (m+d) (x i 0)) →
        ∀ z ∈ l, Beta (it F d z) z := by
  obtain ⟨x,g,t⟩ := protectOrbit h
  have mem {z} (p : z ∈ l) : Orbit F l z := ⟨z,p,0,.refl⟩
  refine ⟨x,g,?_,?_,?_⟩
  · rintro i j ⟨m,n,e⟩
    apply Classical.byContradiction
    intro ij
    obtain ⟨u,r,s,c⟩ := phase (h A a) m
    obtain ⟨v,r',s',c'⟩ := phase (h B b) n
    let w := fun k : Nat => if k = i then u else v
    have p : Cycles F w := by
      intro k
      unfold w
      split
      · exact ⟨r,s⟩
      · exact ⟨r',s'⟩
    have l₁ := atTime x w i m (F := F) (a := A) (by simpa only [w,if_true] using c)
    have l₂ := atTime x w j n (F := F) (a := B) (by
      simpa only [w,if_neg (Ne.symm ij)] using c')
    exact ne (t w p _ _ (mem a) (mem b) (.chain (.flip l₁) (.chain (.base e) l₂)))
  · rintro i z r ⟨m,n,e⟩
    have same (u) (k : u ∈ l) : Beta u (it F n z) := by
      obtain ⟨v,p,q,c⟩ := phase (h u k) m
      exact t (fun _ => v) (fun _ => ⟨p,q⟩) _ _ (mem k) ⟨z,r,n,.refl⟩
        (.chain (.flip (atTime x (fun _ => v) i m c)) (.base e))
    exact ne ((same A a).trans (same B b).symm)
  · intro i m d e z r
    obtain ⟨v,p,q,c⟩ := phase (h z r) m
    have f := itCongr (.refl (m := F)) d c
    rw [← itAdd] at f
    let w := fun _ : Nat => v
    exact t w (fun _ => ⟨p,q⟩) _ _ ⟨z,r,d,.refl⟩ (mem r)
      (.chain (.flip (atTime x w i (m+d) f)) (.chain (.base e.symm) (atTime x w i m c)))

/-- A finite cover of all periodic classes turns the first exclusion
    into nonrepetition, even if only one of those classes is fixed. -/
theorem finitePeriodic {l : List Closed} (h : ∀ z ∈ l, Periodic F z)
    (a : A ∈ l) (b : B ∈ l) (ne : ¬ Beta A B)
    (all : ∀ z, Periodic F z → ∃ u ∈ l, Beta z u) : Family F (Repeats F) := by
  obtain ⟨x,g,k,out,_⟩ := beyond h a b ne
  refine ⟨x,g,?_,k⟩
  rintro i ⟨m,d,e⟩
  rw [itAdd] at e
  obtain ⟨u,r,t⟩ := all _ ⟨d,e.symm⟩
  exact out i u r ⟨m,0,t⟩

/-- For any chosen subset of rows insist that they be fixed. -/
def locks (F : Closed) (x : Nat → Nat → Closed) (P : Nat → Prop) (a b : Closed) :=
  ∃ i j, P i ∧ a = F ·ₗ x i j ∧ b = x i j

/-- A proper cycle suffices to distinguish the effect of every one of
    these equations. All the generated theories live on the same rows. -/
theorem selectable (p : Periodic F A) (d : ¬ Fixed F A) :
    ∃ x, (∀ i, Back F (x i)) ∧ ∀ P : Nat → Prop,
      ¬ Gen (locks F x P) (F ·ₗ A) A ∧
      ∀ i, Gen (locks F x P) (F ·ₗ x i 0) (x i 0) ↔ P i := by
  classical
  have n : ∀ ab ∈ [(F ·ₗ A,A)], ¬ Beta ab.1 ab.2 := by
    intro ab k
    obtain rfl := List.mem_singleton.mp k
    exact d
  obtain ⟨x,h,t⟩ := prescribed F _ n
  obtain ⟨v,r,m,f⟩ := phase p 0
  change Beta (v 0) A at f
  let z := point F
  refine ⟨x,h,?_⟩
  intro P
  let w := fun i : Nat => if P i then (fun _ : Nat => z) else v
  have u : Cycles F w := by
    intro i
    unfold w
    split
    · exact ⟨fun _ => pointFixed _,fun _ => ⟨0,pointFixed _⟩⟩
    · exact ⟨r,m⟩
  have no := t w u _ _ (List.Mem.head _ : (F ·ₗ A,A) ∈ [(F ·ₗ A,A)])
  have e (i j) : Gen (assign x w) (x i j) (w i j) := .add ⟨i,j,rfl,rfl⟩
  have inc {a b} (l : locks F x P a b) : Gen (assign x w) a b := by
    obtain ⟨i,j,k,rfl,rfl⟩ := l
    have g : Gen (assign x w) (x i j) z := by simpa only [w,if_pos k] using e i j
    exact .chain (.apply (.base .refl) g) (.chain (.base (pointFixed _)) (.flip g))
  refine ⟨fun l => no (least (generated _) inc l),fun i =>
    ⟨fun l => Classical.byContradiction fun q => no ?_,fun k => .add ⟨i,0,k,rfl,rfl⟩⟩⟩
  have g : Gen (assign x w) (x i 0) A :=
    .chain (by simpa only [w,if_neg q] using e i 0) (.base f)
  exact .chain (.apply (.base .refl) (.flip g)) (.chain (least (generated _) inc l) g)

theorem swapControl :
    ∃ x, (∀ i, Back Injective.swap (x i)) ∧ ∀ P : Nat → Prop,
      ¬ Gen (locks Injective.swap x P) (Injective.swap ·ₗ box (witness 0) (witness 1))
        (box (witness 0) (witness 1)) ∧
      ∀ i, Gen (locks Injective.swap x P) (Injective.swap ·ₗ x i 0) (x i 0) ↔ P i := by
  apply selectable
  · exact ⟨1,(Beta.app .refl (Injective.swapBox _ _)).trans (Injective.swapBox _ _)⟩
  · intro e
    cases witnessDistinct _ _ (Injective.project (e.symm.trans (Injective.swapBox _ _))).1

/-- A fixed source equation cannot be included for the moving assignment. -/
theorem incompatible {r : Rel} (k : Theory r) (l : r (F ·ₗ x) x) (e : r x A) :
    r (F ·ₗ A) A := k.chain (context k F (k.flip e)) (k.chain l e)

end FrontierResearch.PeriodicRows
