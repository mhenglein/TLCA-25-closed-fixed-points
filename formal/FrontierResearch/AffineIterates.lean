import FrontierResearch.Affine
import FrontierResearch.Order

/-! One distinguished argument in an affine body. The parameters between
    the first binder and the body can be used any number of times. -/
namespace FrontierResearch.AffineIterates
open T Factor Recurrence Bohm Affine FiniteIterates
open Injective (it)
variable {A B : Type} {m n : T A} {s : A → T B} {w : A → Nat}
variable {F X : Closed} {xs : List (T A)}

def applyAll (m : T A) : List (T A) → T A
  | [] => m
  | a :: rest => applyAll (app m a) rest

def Resolves (m : T A) := ∃ v, Beta m v ∧ Rigid v

/-- The list is arbitrary, including under further binders. -/
def Accepts (m : T A) :=
  ∀ us, (∀ t ∈ us, Body t) → Resolves (applyAll m us)

def AcceptsClosed (X : Closed) := ∀ {A : Type}, Accepts (closedIn X : T A)

theorem Accepts.now (h : Accepts m) : Resolves m := h [] (by simp)

theorem Accepts.next (h : Accepts m) (u : Body n) : Accepts (app m n) := by
  intro us p
  apply h (n :: us)
  intro t i
  rcases List.mem_cons.mp i with rfl | e
  · exact u
  · exact p _ e

theorem Resolves.back (r : Resolves n) (e : Beta m n) : Resolves m := by
  obtain ⟨v,a,b⟩ := r
  exact ⟨v,e.trans a,b⟩

theorem Resolves.under {t : T (Option A)} (h : Resolves t) : Resolves (lam t) := by
  obtain ⟨v,a,b⟩ := h
  exact ⟨_,.lam a,rigidLam b⟩

theorem applyBeta (h : Beta m n) (us : List (T A)) :
    Beta (applyAll m us) (applyAll n us) := by
  induction us generalizing m n with
  | nil => exact h
  | cons a _ ih => exact ih (.app h .refl)

theorem rigidPair (h : Rigid m) (u : absHead m = false) (v : Rigid n) :
    Rigid (app m n) := by
  intro z d
  cases d with
  | app l r => rw [h l,v r]
  | root => contradiction

theorem neutral (h : Rigid m) (u : absHead m = false) : Accepts m := by
  intro us q
  induction us generalizing m with
  | nil => exact ⟨_,.refl,h⟩
  | cons a tail ih =>
    obtain ⟨b,r,_,nf,_⟩ := normalize (q a (.head _))
    exact (ih (m := app m b) (rigidPair h u (normalRigid nf)) rfl
      (fun x k => q x (.tail _ k))).back (applyBeta (.app .refl r.sound) tail)

theorem omegaAccepts : AcceptsClosed omegaTerm := by
  intro A
  apply neutral _ rfl
  unfold closedIn
  intro z r
  obtain ⟨u,p,rfl⟩ := unrenameStep _ r
  rw [omegaRigid p]

theorem liftClosed (X : Closed) (f : A → B) :
    ren f (closedIn X) = closedIn X := by
  rw [closedIn,renRen,closedIn]
  congr 1
  funext x
  nomatch x

/-- At a variable the substitution either relabels it or spends one
    occurrence to install X. -/
def Mark (X : Closed) (w : A → Nat) (s : A → T B) :=
  ∀ a, (∃ b, s a = var b) ∨ (s a = closedIn X ∧ 0 < w a)

theorem Mark.upward (h : Mark X w s) : Mark X (Affine.extend 0 w) (up s) := by
  rintro (_ | a)
  · exact .inl ⟨_,rfl⟩
  rw [up]
  rcases h a with ⟨b,e⟩ | ⟨e,k⟩
  · rw [e]; exact .inl ⟨_,rfl⟩
  · rw [e,liftClosed]; exact .inr ⟨rfl,k⟩

theorem unchanged (h : Mark X w s) (a : Body m) (nf : normal m = true)
    (z : count w m = 0) :
    Body (sub s m) ∧ normal (sub s m) = true ∧ absHead (sub s m) = absHead m := by
  induction m generalizing B with
  | var x =>
    rcases h x with ⟨b,e⟩ | ⟨_,k⟩
    · rw [sub,e]; exact ⟨True.intro,rfl,rfl⟩
    · exact (Nat.ne_of_gt k z).elim
  | app _ _ l r =>
    simp only [normal,Bool.and_eq_true,Bool.not_eq_true'] at nf
    rw [count,Nat.add_eq_zero_iff] at z
    obtain ⟨u,p,d⟩ := l h a.1 nf.1.2 z.1
    obtain ⟨v,q,_⟩ := r h a.2 nf.2 z.2
    exact ⟨⟨u,v⟩,by rw [sub,normal,d,nf.1.1,p,q]; rfl,rfl⟩
  | lam t ih =>
    obtain ⟨u,p,_⟩ := ih h.upward a.2 nf z
    refine ⟨⟨?_,u⟩,p,rfl⟩
    rw [countSub]
    have e : (fun x => count top (up s x)) = top := by
      funext x
      cases x with
      | none => rfl
      | some b => exact fresh (s b)
    rw [e]
    exact a.1

/-- In a normal application either the operand contains no mark, or the
    operator stays neutral and only its operand needs to resolve. -/
theorem fillNormal (d : AcceptsClosed X) (h : Mark X w s) (a : Body m)
    (nf : normal m = true) (one : count w m ≤ 1) :
    Resolves (sub s m) ∧ (absHead m = false → Accepts (sub s m)) := by
  induction m generalizing B with
  | var x =>
    have u : Accepts (s x) := by
      rcases h x with ⟨b,e⟩ | ⟨e,_⟩
      · rw [e]; exact neutral (normalRigid rfl) rfl
      · rw [e]; exact d
    exact ⟨u.now,fun _ => u⟩
  | app t u l r =>
    simp only [normal,Bool.and_eq_true,Bool.not_eq_true'] at nf
    rw [count] at one
    have p : Accepts (sub s (app t u)) := by
      by_cases z : count w u = 0
      · exact ((l h a.1 nf.1.2 (by omega)).2 nf.1.1).next (unchanged h a.2 nf.2 z).1
      obtain ⟨_,ft,et⟩ := unchanged h a.1 nf.1.2 (by omega)
      obtain ⟨v,b,k⟩ := (r h a.2 nf.2 (by omega)).1
      intro us q
      exact (neutral (rigidPair (normalRigid ft) (et.trans nf.1.1) k) rfl us q).back
        (applyBeta (.app .refl b) us)
    exact ⟨p.now,fun _ => p⟩
  | lam t ih =>
    exact ⟨(ih h.upward a.2 nf one).1.under, by intro h; cases h⟩

theorem fillBody {b : T (Option A)} (d : AcceptsClosed X) (a : Body b)
    (one : count top b ≤ 1) : Accepts (sub (plug (closedIn X)) b) := by
  intro us q
  induction us generalizing b with
  | nil =>
    obtain ⟨v,p,u,nf,k⟩ := normalize a
    have h : Mark X top (plug (closedIn X : T A)) := by
      rintro (_ | x)
      · exact .inr ⟨rfl,Nat.le_refl _⟩
      · exact .inl ⟨_,rfl⟩
    exact (fillNormal d h u nf (Nat.le_trans (k _) one)).1.back (Probes.subRed _ p).sound
  | cons t tail ih =>
    have c : Body (app b (ren some t)) := ⟨a,(q t (.head _)).rename some⟩
    have h := ih c (by rw [count,fresh,Nat.add_zero]; exact one)
      (fun x k => q x (.tail _ k))
    rw [sub,cancel] at h
    exact h

/-- The length of the parameter prefix is unrestricted. -/
inductive Outer : {A : Type} → T A → Prop where
  | body {A : Type} {t : T A} : Body t → Outer t
  | more {A : Type} {t : T (Option A)} : Outer t → Outer (lam t)

def swap : Option (Option A) → Option (Option A)
  | none => some none
  | some none => none
  | some (some x) => some (some x)

/-- With no incoming argument, pass under the binder, interchanging
    its index with the distinguished index. -/
theorem pass (t : T (Option (Option A))) (X : Closed) :
    sub (plug (closedIn X)) (ren swap t) =
      sub (up (plug (closedIn X : T A))) t := by
  rw [subRen]
  congr 1
  funext x
  rcases x with _ | (_ | x)
  · rfl
  · exact (liftClosed X some).symm
  · rfl

theorem fillOuter (d : AcceptsClosed X) (h : Outer m)
    (s : A → T (Option B)) (a : ∀ x, Body (s x))
    (one : count top (sub s m) ≤ 1) :
    Accepts (sub (plug (closedIn X)) (sub s m)) := by
  induction h generalizing B with
  | body u => exact fillBody d (u.subst a) one
  | @more A t _ ih =>
    have lift : ∀ x, Body (up s x) := by
      rintro (_ | y)
      · trivial
      · exact (a y).rename _
    rw [sub,count] at one
    rw [sub,sub]
    intro us q
    cases us with
    | nil =>
      have k := ih (fun x => ren swap (up s x)) (fun x => (lift x).rename _) (by
        rw [← renSub,countRen]
        have e : (fun x : Option (Option B) => top (swap x)) = Affine.extend 0 top := by
          funext x; rcases x with _ | (_ | x) <;> rfl
        rw [e]; exact one)
      rw [← renSub,pass] at k
      exact k.now.under
    | cons y ys =>
      have u : ∀ x, Body (plug (ren some y) x) := by
        rintro (_ | z)
        · exact (q y (.head _)).rename _
        · trivial
      have k := ih (fun x => sub (plug (ren some y)) (up s x))
        (fun x => (lift x).subst u) (by
          rw [← subSub,countSub]
          have e : (fun x => count top (plug (ren some y) x)) = Affine.extend 0 top := by
            funext x
            cases x with
            | none => exact fresh y
            | some => rfl
          rw [e]; exact one)
      rw [← subSub,contractSub,cancel] at k
      exact (k ys (fun x i => q x (.tail _ i))).back (applyBeta .root ys)

/-- The condition is on the input syntax alone. -/
def Within : Closed → Prop
  | lam t => count top t ≤ 1 ∧ Outer t
  | _ => False

theorem advance (h : Within F) (d : AcceptsClosed X) : AcceptsClosed (app F X) := by
  cases F with
  | var a => nomatch a
  | app => contradiction
  | lam t =>
    intro A us q
    let f := Option.map (Empty.elim : Empty → A)
    have k := fillOuter d h.2 (fun a => var (f a)) (fun _ => True.intro) (by
      rw [← BohmSeed.renAsSub,countRen]
      have e : (fun a => top (f a)) = top := by funext a; cases a <;> rfl
      rw [e]; exact h.1)
    rw [← BohmSeed.renAsSub] at k
    exact (k us q).back (applyBeta .root us)

theorem iterate (h : Within F) (n : Nat) : Resolves (it F n omegaTerm) := by
  have step : AcceptsClosed (it F n omegaTerm) := by
    induction n with
    | zero => exact omegaAccepts
    | succ _ ih => exact advance h ih
  have w := step (A := Empty)
  rw [closedSelf] at w
  exact w.now

theorem classify (h : Within F) : Unique F ∨ Infinite F := by
  by_cases u : Unique F
  · exact .inl u
  right
  apply unbounded
  intro k
  obtain ⟨v,b,r⟩ := iterate h k
  exact ⟨k,Nat.le_refl _,ident,identityVaries u,
    fun full => notFullRigid r (full v ((identFixed _).trans b))⟩

open Relevant

def probe (F : Closed) (n : Nat) : T Unit :=
  it (closedIn F) n (var ())

/-- Some finite reduction of an open iterate discards its argument. -/
def Erases (F : Closed) :=
  ∃ n v, Red (probe F n) v ∧ ¬ Uses () v

theorem specialize (F X : Closed) (n : Nat) :
    sub (fun _ => X) (probe F n) = it F n X := by
  unfold probe
  induction n with
  | zero => rfl
  | succ k ih => rw [it,it,sub,ih,closedSub,closedSelf]

theorem erasureUnique (h : Erases F) : Unique F := by
  obtain ⟨n,v,r,z⟩ := h
  apply Tail.constantUnique (Z := sub (fun _ => ident) v)
  refine ⟨n,fun Y => ?_⟩
  have a := Probes.subRed (fun _ => Y) r
  have e : sub (fun _ => Y) v = sub (fun _ => ident) v :=
    Order.subAgree (fun _ u => (z u).elim)
  rw [specialize,e] at a
  exact a.sound

theorem fits {x : A} (u : Uses x m) (s : A → T B) :
    nodes (s x) ≤ nodes (sub s m) := by
  induction m generalizing B with
  | var y =>
    cases (show x = y from u)
    exact Nat.le_refl _
  | app _ _ l r =>
    rw [sub,nodes]
    rcases u with h | h
    · have := l h s; omega
    · have := r h s; omega
  | lam _ ih =>
    have h := ih u (up s)
    rw [up,nodesRen] at h
    rw [sub,nodes]; omega

/-- If an iterate equates Ω with a marker larger than a rigid representative,
    lift the conversion to a reduction that actually erases the open input. -/
theorem largeProbe {v : Closed} {n : Nat} (a : Beta (it F n omegaTerm) v)
    (r : Rigid v) (e : Beta (it F n omegaTerm) (it F n (mark (nodes v)))) : Erases F := by
  have d := e.symm.trans a
  rw [← specialize] at d
  obtain ⟨t,p,q⟩ := churchRosser.mp d
  have f : Filling (nodes v) (fun _ : Unit => (mark (nodes v) : Closed)) := fun _ => .inr rfl
  obtain ⟨u,b,c⟩ := f.pull p
  refine ⟨n,u,b,fun w => ?_⟩
  have k := fits w (fun _ => (mark (nodes v) : Closed))
  rw [c,r.eq q] at k
  have l : nodes v < nodes (numeral (nodes v) : T (Option Empty)) :=
    tagLarge (nodes v)
  rw [mark,nodes,nodes] at k
  omega

theorem separated (h : Within F) (q : ¬ Erases F) : ¬ eventual F := by
  have m : varies F ident := by
    intro n
    obtain ⟨v,a,r⟩ := iterate h n
    exact ⟨omegaTerm,mark (nodes v),fun d => q (largeProbe a r
      (((identFixed _).symm.trans d).trans (identFixed _)))⟩
  rintro ⟨n,k⟩
  obtain ⟨v,a,r⟩ := iterate h n
  exact notFullRigid r (k n (Nat.le_refl _) ident m v ((identFixed _).trans a))

theorem survivalInfinite (h : Within F) (q : ¬ Erases F) : Infinite F :=
  ⟨candidate F,fixedCandidate F,fun _ _ e => separate (separated h q) e⟩

theorem exclusive (u : Unique F) (i : Infinite F) : False := by
  obtain ⟨_,_,k⟩ := u
  obtain ⟨p,f,j⟩ := i
  exact Nat.zero_ne_one (j 0 1 ((k _ (f 0)).trans (k _ (f 1)).symm))

theorem uniqueIff (h : Within F) : Unique F ↔ Erases F :=
  ⟨fun u => Classical.byContradiction fun a => exclusive u (survivalInfinite h a), erasureUnique⟩

theorem infiniteIff (h : Within F) : Infinite F ↔ ¬ Erases F :=
  ⟨fun i a => exclusive (erasureUnique a) i, survivalInfinite h⟩

/-! Positive and negative controls. -/
local infixl:70 " ·ₗ " => T.app

theorem identityTest : Within ident ∧ ¬ Erases ident := by
  have h : Within ident := ⟨Nat.le_refl _,.body True.intro⟩
  exact ⟨h,(infiniteIff h).mp identityInfinite⟩

theorem constantTest : Within (const ident) ∧ Erases (const ident) := by
  have h : Within (const ident) := ⟨Nat.zero_le _,.more (.body True.intro)⟩
  exact ⟨h,(uniqueIff h).mp (singleton ident)⟩

/-- λx y. y I (x K). Erasure first occurs after a second application. -/
def delay : Closed := lam (lam (var none ·ₗ I ·ₗ (var (some none) ·ₗ K)))

theorem delayTest : Within delay ∧ Uses none (lam (var none ·ₗ I ·ₗ
    (var (some none) ·ₗ K)) : T (Option Empty)) ∧ Erases delay := by
  have h : Within delay := by
    constructor
    · exact Nat.le_refl _
    apply Outer.more
    apply Outer.body
    simp [Body,count,I,K,Affine.extend,top]
  refine ⟨h,Or.inr (Or.inl rfl),?_⟩
  apply (uniqueIff h).mp
  apply Tail.constantUnique (Z := lam (var none ·ₗ I ·ₗ I))
  refine ⟨2,fun Y => ?_⟩
  apply Beta.trans Beta.root
  apply Beta.lam
  apply Beta.app Beta.refl
  apply Beta.trans (.app Beta.root Beta.refl)
  apply Beta.trans Beta.root
  apply Beta.trans (.app Beta.root Beta.refl)
  exact Beta.root

/-- λx y. y y (λz. x z) is admitted even with the duplicate y. -/
def repeatParameter : Closed := lam (lam
  (var none ·ₗ var none ·ₗ lam (var (some (some none)) ·ₗ var none)))

theorem repeatedTest : Within repeatParameter ∧ ¬ Body repeatParameter := by
  constructor
  · exact ⟨Nat.le_refl _,.more (.body ⟨⟨True.intro,True.intro⟩,
      Nat.le_refl _,True.intro,True.intro⟩)⟩
  · intro h
    exact absurd h.2.1 (by decide)

/-- Reject both a repeated input and a repeated inner binder. -/
theorem outside : ¬ Within self ∧
    ¬ Within (lam (lam (var none ·ₗ var none ·ₗ
      (var (some none) ·ₗ lam (var none ·ₗ var none))))) := by
  constructor
  · intro h
    exact absurd h.1 (by decide)
  · intro h
    cases h.2 with
    | body h => exact absurd h.1 (by decide)
    | more q =>
      cases q with
      | body h => exact absurd h.2.2.1 (by decide)

end FrontierResearch.AffineIterates
