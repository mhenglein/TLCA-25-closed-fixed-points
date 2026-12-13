import FrontierResearch.Bohm
import FrontierResearch.Injective

/-! Two closed tests for a left inverse. A collision of the encoded
    solutions records two independent copies of any sufficiently long
    iterate, with one input fixed on each axis. -/
namespace FrontierResearch.Probes
open T Factor BohmView BohmSeed Bohm
open Injective (it itCongr itSub)
local infixl:70 " ·ₗ " => T.app
variable {A B D : Type} {m n : T A} {s t : A → T B} {e : Program} {i j : Nat}
variable {X Y F G J : Closed}

/-- Substituting Ω cannot expose a new operator at a boundary. -/
def loopZero : T A := tag 1 ·ₗ tag 1

def inert (s : A → T B) : Prop := ∀ a, (∃ x, s a = var x) ∨ s a = loopZero

theorem inertUp (h : inert s) : inert (up s) := by
  intro x
  cases x with
  | none => exact .inl ⟨_,rfl⟩
  | some x =>
    rcases h x with ⟨y,r⟩ | r
    · exact .inl ⟨some y,by rw [up,r]; rfl⟩
    · right; rw [up,r]; rfl

theorem inertRigid (h : inert s) (a : A) : Rigid (s a) := by
  rcases h a with ⟨y,r⟩ | r
  · rw [r]; exact rigidSpine y 0
  rw [r]
  have d : Rigid (tag 1 : T B) := rigidLam (rigidSpine none 1)
  intro n p
  cases p with
  | app l f => rw [d l,d f]; rfl
  | root l f =>
    cases d f
    cases rigidSpine none 1 l
    rfl

theorem inertOp (h : inert s) {b : T (Option B)} (p : sub s m = lam b) :
    ∃ a, m = lam a := by
  cases m with
  | lam a => exact ⟨a,rfl⟩
  | app => cases p
  | var x =>
    rw [sub] at p
    rcases h x with ⟨y,r⟩ | r <;> rw [r] at p <;> cases p

theorem pullPar (h : inert s) {z : T B} (p : Par (sub s m) z) :
    ∃ n, Par m n ∧ sub s n = z := by
  induction m generalizing B with
  | var x => exact ⟨_,.refl _,(inertRigid h x p).symm⟩
  | lam b ih =>
    cases p with
    | lam a =>
      obtain ⟨u,v,w⟩ := ih (inertUp h) a
      exact ⟨_,.lam v,congrArg lam w⟩
  | app l r ih jh =>
    rw [sub] at p
    generalize eq : sub s l = u at p
    cases p with
    | app a b =>
      rw [← eq] at a
      obtain ⟨_,d,v⟩ := ih h a
      obtain ⟨_,f,w⟩ := jh h b
      exact ⟨_,.app d f,by rw [sub,v,w]⟩
    | root a b =>
      obtain ⟨u,rfl⟩ := inertOp h eq
      have lp := Par.lam a
      rw [← eq] at lp
      obtain ⟨_,d,v⟩ := ih h lp
      obtain ⟨_,f,w⟩ := jh h b
      cases d with
      | lam dl =>
        have t := T.lam.inj v
        exact ⟨_,.root dl f,by rw [contractSub,w,t]⟩

theorem pullRed (h : inert s) {z : T B} (p : Red (sub s m) z) :
    ∃ n, Red m n ∧ sub s n = z := by
  generalize e : sub s m = u at p
  induction p generalizing m with
  | refl => exact ⟨_,.refl,e⟩
  | step p _ ih =>
    rw [← e] at p
    obtain ⟨_,d,v⟩ := pullPar h p
    obtain ⟨_,f,w⟩ := ih v
    exact ⟨_,.step d f,w⟩

theorem normalUnchanged (p : normal (sub s m) = true)
    (h : ∀ a, normal (s a) = true → t a = s a) : sub t m = sub s m := by
  induction m generalizing B with
  | var x => exact h x p
  | app _ _ ih jh =>
    simp only [sub,normal,Bool.and_eq_true] at p
    rw [sub,sub,ih p.1.2 h,jh p.2 h]
  | lam a ih =>
    apply congrArg lam
    apply ih p
    intro x q
    cases x with
    | none => rfl
    | some x =>
      rw [up] at q
      exact congrArg (ren some) (h x (by rw [← normalRen some (s x)]; exact q))

theorem omegaNotI : ¬ Beta omegaTerm ident := by
  intro h
  obtain ⟨_,p,q⟩ := churchRosser.mp h
  have e := (omegaControl.2.1 _ p).symm.trans (Rigid.eq (rigidLam (rigidSpine none 0)) q)
  cases e

theorem subRed (s : A → T B) (h : Red m n) : Red (sub s m) (sub s n) :=
  h.map (fun p => p.subst (fun _ => .refl _))

/-- Exact recovery of the two probes gives an open identity. -/
theorem openProbe (m : T Unit)
    (p : Beta (sub (fun _ => omegaTerm) m) omegaTerm)
    (q : Beta (sub (fun _ => ident) m) ident) : Red m (var ()) := by
  obtain ⟨_,a,b⟩ := churchRosser.mp p
  rw [omegaControl.2.1 _ b] at a
  obtain ⟨u,h,e⟩ := pullRed (s := fun _ : Unit => omegaTerm) (fun _ => .inr rfl) a
  cases u with
  | var x => exact h
  | lam => cases e
  | app l r =>
    obtain ⟨d,f⟩ := T.app.inj e
    have same {t : T Unit} (ht : sub (fun _ => omegaTerm) t = Factor.self) :
        sub (fun _ => ident) t = Factor.self :=
      (normalUnchanged (s := fun _ => omegaTerm) (m := t)
        (by rw [ht]; rfl) (by intro _ k; cases k)).trans ht
    have w := subRed (fun _ => ident) h
    rw [sub,same d,same f] at w
    exact False.elim (omegaNotI (w.sound.symm.trans q))

theorem headRed {x : A} (h : Head x m) (p : Red m n) : Head x n := by
  induction p with
  | refl => exact h
  | step r _ ih => exact ih (h.par r)

theorem uniqueHead {x y : A} (a : Head x m) (b : Head y m) : x = y := by
  induction a with
  | var => cases b; rfl
  | app _ ih => cases b with | app d => exact ih d

theorem forcedHead {x y : A} (h : Mask y m (var x)) (p : Red m n) :
    n = var x ∨ Head y n := by
  cases h with
  | var => exact .inl (Rigid.eq (rigidSpine _ 0) p)
  | hide a => exact .inr (headRed a p)

theorem closedNotVar (x : A) (X : Closed) : ¬ Beta (closedIn X) (var x) := by
  intro h
  obtain ⟨_,p,q⟩ := churchRosser.mp h
  rw [Rigid.eq (rigidSpine _ 0) q] at p
  have aux (U : Closed) := subRed (fun _ => U) p
  have d := aux omegaTerm
  have f := aux ident
  simp only [closedSub,closedSelf,spine,sub] at d f
  exact omegaNotI (d.sound.symm.trans f.sound)

theorem noAxes (v : T Bool) (X Y : Closed)
    (l : Red (sub (fill (var false) (closedIn Y)) v) (var false))
    (r : Red (sub (fill (closedIn X) (var true)) v) (var true)) : False := by
  have a : Mask true v (sub (fill (var false) (closedIn Y)) v) :=
    Mask.inst _ _ _ (by intro w h; cases w <;> first | contradiction | rfl)
  have b : Mask false v (sub (fill (closedIn X) (var true)) v) :=
    Mask.inst _ _ _ (by intro w h; cases w <;> first | contradiction | rfl)
  obtain ⟨_,d,u⟩ := a.pullRed l
  obtain ⟨_,f,w⟩ := b.pullRed r
  obtain ⟨z,g,h⟩ := d.confluent f
  rcases forcedHead u g with hz | k
  · rw [hz] at g
    have e := subRed (fill (closedIn X) (var true)) (d.trans g)
    exact closedNotVar true X (e.sound.symm.trans r.sound)
  rcases forcedHead w h with hz | t
  · rw [hz] at h
    have e := subRed (fill (var false) (closedIn Y)) (f.trans h)
    exact closedNotVar false Y (e.sound.symm.trans l.sound)
  cases uniqueHead k t

theorem noClosedAxes (v : T Bool) (X Y : Closed)
    (l : ∀ Z : Closed, Beta (sub (fill Z Y) v) Z)
    (r : ∀ Z : Closed, Beta (sub (fill X Z) v) Z) : False := by
  have a : Red (sub (fill (var ()) (closedIn Y)) v) (var ()) := by
    apply openProbe <;> rw [subFill,sub,closedSub,closedSelf] <;> exact l _
  have b : Red (sub (fill (closedIn X) (var ())) v) (var ()) := by
    apply openProbe <;> rw [subFill,sub,closedSub,closedSelf] <;> exact r _
  have u := subRed (fun _ => var false) a
  have w := subRed (fun _ => var true) b
  simp only [subFill,sub,closedSub] at u w
  exact noAxes v X Y u w

/- Unlike Together, each side has a separate slot for every generation. -/
variable {f : A → B} {g : Nat → B} {l r : T B}
def ByDepth (e : Program) (i j : Nat) (f : A → B) (g : Nat → B)
    (u : A → D) (x y : Nat → D) (l r : T B) (t : T D) : Prop :=
  ∀ {C : Type} (s : D → T C) (z : B → T C), (∀ a, s (u a) = z (f a)) →
    ((∀ d, s (y d) = seed e j) → (∀ d, z (g d) = s (x d)) → sub s t = sub z l) ∧
    ((∀ d, s (x d) = seed e i) → (∀ d, z (g d) = s (y d)) → sub s t = sub z r)

theorem byDepth (a : Track e i f g m l) (b : Track e j f g m r)
    (ne : i ≠ j) (u : A → D) (x y : Nat → D) :
    ∃ t, ByDepth e i j f g u x y l r t := by
  induction a generalizing D with
  | token d =>
    rw [b.other rfl (Ne.symm ne)]
    refine ⟨var (x d), ?_⟩
    intro C s z _
    rw [seedSub,sub,sub]
    exact ⟨fun _ h => (h d).symm, fun h _ => h d⟩
  | sym w =>
    cases b
    refine ⟨var (u w), ?_⟩
    intro C s z hs
    exact ⟨fun _ _ => hs w, fun _ _ => hs w⟩
  | ap l r ih jh =>
    cases b with
    | token d =>
      have eq := (Track.ap l r).other (j := j) rfl ne
      rw [eq]
      refine ⟨var (y d), ?_⟩
      intro C s z _
      rw [seedSub,sub,sub]
      exact ⟨fun h _ => h d,fun _ h => (h d).symm⟩
    | ap l' r' =>
      obtain ⟨a, ha⟩ := ih l' u x y
      obtain ⟨b, hb⟩ := jh r' u x y
      refine ⟨app a b, ?_⟩
      intro C s z hs
      obtain ⟨p,q⟩ := ha s z hs
      obtain ⟨w,t⟩ := hb s z hs
      constructor
      · intro e h; rw [sub,sub,p e h,w e h]
      · intro e h; rw [sub,sub,q e h,t e h]
  | abs _ ih =>
    cases b with
    | abs v =>
      obtain ⟨a, ha⟩ := ih v (Option.map u) (some ∘ x) (some ∘ y)
      refine ⟨lam a, ?_⟩
      intro C s z hs
      obtain ⟨p,q⟩ := ha (up s) (up z) (by
        intro w
        cases w with
        | none => rfl
        | some w => exact congrArg (ren some) (hs w))
      constructor
      · intro e h
        apply congrArg lam
        apply p
        · intro d; simp only [Function.comp_apply,up,e,seedRen]
        · exact fun d => congrArg (ren some) (h d)
      · intro e h
        apply congrArg lam
        apply q
        · intro d; simp only [Function.comp_apply,up,e,seedRen]
        · exact fun d => congrArg (ren some) (h d)


/-- The n-th tagged solution of the original equation. -/
def sol (F : Closed) (n : Nat) := read (compile F) (loop (compile F) n)

theorem solFixed (F : Closed) (n : Nat) : Fixed F (sol F n) :=
  readFixed (loopFixed _ _)

theorem packSol (F : Closed) (n : Nat) :
    Beta (pack (sol F n)) (loop (compile F) n) :=
  (packRead _ _).trans (loopFixed _ _)

theorem nestCongr (e : Program) (i k : Nat) (b : Beta m n) :
    Beta (nest e i m k) (nest e i n k) := by
  induction k with
  | zero => exact constCongr b
  | succ _ ih => exact constCongr (emitCongr e (.app ih .refl))

theorem seedBack (F : Closed) (i k : Nat) :
    Beta (nest (compile F) i (pack (sol F i)) k) (seed (compile F) i) :=
  (nestCongr _ _ _ (packSol _ _)).trans
    ((nestFixed (loopFixed _ _) _ _).trans (seedConst _ _).symm)

theorem nestIter (F X : Closed) (i N : Nat) :
    Beta (nest (compile F) i (pack X) N ·ₗ tag i) (pack (it F N X)) := by
  induction N with
  | zero => exact constApply _ _
  | succ k ih =>
    apply Beta.trans (constApply _ _)
    exact packCongr ((readCongr _ ih).trans (readPack _ _))

abbrev Slot := Bool × Nat

def onSide (p q : Nat → T A) : Slot → T A
  | (false,d) => p d
  | (true,d) => q d

def layers (F : Closed) (i N : Nat) (X : Closed) (d : Nat) :=
  nest (compile F) i (pack X) (N - d)

/-- What a marked common reduct computes, before unifying the two inputs. -/
theorem histories (eq : Beta (sol F i) (sol F j)) (ne : i ≠ j) :
    ∃ (k : Nat) (t : T Slot), ∀ N, k ≤ N → ∀ X : Closed,
      Beta (sub (onSide (layers F i N X) (fun _ => seed (compile F) j)) t)
        (pack (it F N X)) ∧
      Beta (sub (onSide (fun _ => seed (compile F) i) (layers F j N X)) t)
        (pack (it F N X)) := by
  have same := (packSol F i).symm.trans ((packCongr eq).trans (packSol F j))
  obtain ⟨_,u,v⟩ := churchRosser.mp same
  obtain ⟨_,l,k,r⟩ := (loopTrack _ _).red u
  obtain ⟨_,w,h,z⟩ := (loopTrack _ _).red v
  obtain ⟨t,a⟩ := byDepth l w ne Empty.elim (fun d => (false,d)) (fun d => (true,d))
  refine ⟨max k h,t,?_⟩
  intro N b X
  constructor
  · rw [(a (onSide (layers F i N X) (fun _ => seed (compile F) j)) (layers F i N X)
        (fun x => nomatch x)).1 (fun _ => rfl) (fun _ => rfl)]
    have d := r (layers F i N X) (nestChain _ _ _ (Nat.le_trans (Nat.le_max_left ..) b))
    rw [sub,tagSub,sub] at d
    exact d.symm.trans (nestIter _ _ _ _)
  · rw [(a (onSide (fun _ => seed (compile F) i) (layers F j N X)) (layers F j N X)
        (fun x => nomatch x)).2 (fun _ => rfl) (fun _ => rfl)]
    have d := z (layers F j N X) (nestChain _ _ _ (Nat.le_trans (Nat.le_max_right ..) b))
    rw [sub,tagSub,sub] at d
    exact d.symm.trans (nestIter _ _ _ _)

def openPack (x : T A) : T A := lam (var none ·ₗ ren some x)

def insert (F : Closed) (i N : Nat) (x : T Bool) (d : Nat) : T Bool :=
  nest (compile F) i (openPack x) (N-d)

def joint (F : Closed) (i j N : Nat) (t : T Slot) : T Bool :=
  sub (onSide (insert F i N (var false)) (insert F j N (var true))) t
    ·ₗ closedIn run ·ₗ closedIn (dataTerm (compile F))

theorem jointSub (F X Y : Closed) (i j N : Nat) (t : T Slot) :
    sub (fill X Y) (joint F i j N t) =
      read (compile F) (sub (onSide (layers F i N X) (layers F j N Y)) t) := by
  rw [joint,sub,sub,closedSub,closedSub,closedSelf,closedSelf,subSub]
  unfold Factor.read
  congr 3
  funext s
  rcases s with ⟨b,d⟩
  cases b <;> simp only [onSide,insert,nestSub,openPack,sub,shift] <;> rfl

/-- A single context acts as the same iterate along both axes. -/
theorem axes (eq : Beta (sol F i) (sol F j)) (ne : i ≠ j) :
    ∃ k, ∀ N, k ≤ N → ∃ v : T Bool, ∀ X : Closed,
      Beta (sub (fill X (sol F j)) v) (it F (N+1) X) ∧
      Beta (sub (fill (sol F i) X) v) (it F (N+1) X) := by
  obtain ⟨k,t,h⟩ := histories eq ne
  refine ⟨k,fun N b => ⟨joint F i j N t,?_⟩⟩
  intro X
  obtain ⟨l,r⟩ := h N b X
  rw [jointSub,jointSub]
  constructor
  · refine (readCongr _ ((betaSub ?_ t).trans l)).trans (readPack _ _)
    rintro ⟨w,d⟩
    cases w with
    | false => exact .refl
    | true => exact seedBack F j (N-d)
  · refine (readCongr _ ((betaSub ?_ t).trans r)).trans (readPack _ _)
    rintro ⟨w,d⟩
    cases w with
    | false => exact seedBack F i (N-d)
    | true => exact .refl

/-- Two tests on a positive iterate. No general ω-rule is used. -/
def tests (J F : Closed) (n : Nat) : Prop :=
  Beta (J ·ₗ it F n omegaTerm) omegaTerm ∧ Beta (J ·ₗ it F n ident) ident

def undoes (J F : Closed) : Prop := ∀ X : Closed, Beta (J ·ₗ (F ·ₗ X)) X

theorem recover (p : tests J F i) (X : Closed) : Beta (J ·ₗ it F i X) X := by
  let u : T Unit := closedIn J ·ₗ it (closedIn F) i (var ())
  have eq (Z : Closed) : sub (fun _ => Z) u = J ·ₗ it F i Z := by
    rw [sub,itSub,closedSub,closedSub,closedSelf,closedSelf,sub]
  have a : Red u (var ()) := openProbe _ (by rw [eq]; exact p.1) (by rw [eq]; exact p.2)
  rw [← eq]
  exact (subRed _ a).sound

theorem oneTest : tests J F 1 ↔ undoes J F :=
  ⟨fun p X => recover p X,fun h => ⟨h _,h _⟩⟩

theorem shorter (p : tests J F (i+1)) : ∃ L, undoes L F := by
  refine ⟨lam (ren some J ·ₗ it (ren some F) i (var none)),?_⟩
  intro X
  apply Beta.trans Beta.root
  rw [sub,cancel,itSub,cancel,sub]
  have h := recover p X
  rw [Nat.add_comm i 1,Injective.itAdd] at h
  exact h

theorem powers (p : undoes J F) (X : Closed) (k : Nat) :
    Beta (it J k (it F k X)) X := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    rw [Nat.add_comm k 1,Injective.itAdd J,Nat.add_comm 1 k]
    exact (itCongr .refl k (p (it F k X))).trans ih

theorem longTests (p : undoes J F) (k : Nat) : ∃ W, tests W F k := by
  let W : Closed := lam (it (ren some J) k (var none))
  have d (X : Closed) : Beta (W ·ₗ it F k X) X := by
    apply Beta.trans Beta.root
    rw [itSub,cancel,sub]
    exact powers p X k
  exact ⟨W,d _,d _⟩

theorem testSeparation
    (p : ∀ k : Nat, ∃ N, k ≤ N ∧ ∃ J, tests J F (N+1))
    (h : Beta (sol F i) (sol F j)) : i = j := by
  by_cases b : i = j
  · exact b
  obtain ⟨k,a⟩ := axes h b
  obtain ⟨N,d,J,w⟩ := p k
  obtain ⟨v,s⟩ := a N d
  apply False.elim
  apply noClosedAxes (closedIn J ·ₗ v) (sol F i) (sol F j)
  · intro X
    rw [sub,closedSub,closedSelf]
    exact (Beta.app .refl (s X).1).trans (recover w X)
  · intro X
    rw [sub,closedSub,closedSelf]
    exact (Beta.app .refl (s X).2).trans (recover w X)

theorem separation (p : undoes J F) (h : Beta (sol F i) (sol F j)) : i = j :=
  testSeparation (fun k => ⟨k,Nat.le_refl _,longTests p _⟩) h

theorem leftInverse (p : undoes J F) : Infinite F :=
  ⟨sol F,solFixed F,fun _ _ h => separation p h⟩

theorem twoProbes (p : tests J F (i+1)) : Infinite F := by
  obtain ⟨_,h⟩ := shorter p
  exact leftInverse h

/-- Church packing is undone by applying the pack to I. -/
def wrap : Closed := lam (lam (var none ·ₗ var (some none)))
def unwrap : Closed := lam (var none ·ₗ I)

theorem wrapping : undoes unwrap wrap := by
  intro X
  apply Beta.trans Beta.root
  apply Beta.trans (Beta.app Beta.root .refl)
  apply Beta.trans Beta.root
  simp only [sub,up,plug,cancel]
  exact Beta.root

theorem wrapInfinite : Infinite wrap := leftInverse wrapping

theorem noConstantTests (J Z : Closed) (n : Nat) : ¬ tests J (const Z) (n+1) := by
  rintro ⟨p,q⟩
  exact omegaNotI (p.symm.trans ((Beta.app .refl
    ((constApply _ _).trans (constApply _ _).symm)).trans q))

end FrontierResearch.Probes
