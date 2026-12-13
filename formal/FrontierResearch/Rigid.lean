import FrontierResearch.Pointwise
import FrontierResearch.Contexts
import FrontierResearch.Relevant

/-! An exact return test at one fixed point of Ω.  A marked copy of the
    input can reduce internally, but can never act as an abstraction. -/
namespace FrontierResearch.Rigid.Return
open T Factor Contexts Recurrence Bohm
open Injective (it)
open DeedBox.Missed (transport)
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {x : A} {m n p : T A} {H X Y Z : Closed}

/-- Each reduct of the first solution is a string of Ω's ending at first. -/
theorem shape (h : Red first X) : ∃ i, X = it omegaTerm i first := by
  have paths {b : Bool} (q : Path b X) : b = false → ∃ i, X = it omegaTerm i first := by
    clear h
    induction q with
    | one => exact fun _ => ⟨0,rfl⟩
    | two | mid => intro e; cases e
    | more _ ih =>
      intro e
      obtain ⟨i,rfl⟩ := ih e
      exact ⟨i+1,rfl⟩
  exact paths (pathRed .one h) rfl

def Token (m : T A) := ∃ U : Closed, Red first U ∧ m = closedIn U

theorem Token.subst (h : Token m) (s : A → T B) : Token (sub s m) := by
  obtain ⟨u,d,rfl⟩ := h
  exact ⟨u,d,closedSub _ _⟩

theorem Token.step (h : Token m) (e : Par m p) : Token p := by
  obtain ⟨u,d,rfl⟩ := h
  obtain ⟨v,g,rfl⟩ := unrenameStep u e
  exact ⟨v,d.trans (.step g .refl),rfl⟩

theorem Token.passive {u : T (Option A)} (h : Token (lam u)) : False := by
  obtain ⟨w,g,e⟩ := h
  obtain ⟨i,rfl⟩ := shape g
  cases i <;> cases e

theorem Token.large (h : Token m) : nodes first ≤ nodes m := by
  obtain ⟨w,g,rfl⟩ := h
  obtain ⟨i,rfl⟩ := shape g
  rw [closedIn,nodesRen]
  clear g
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => rw [it,nodes]; omega

/-- On the right, each surviving marked copy is replaced by one variable.
    An unmarked occurrence of the same syntax is left alone. -/
inductive Mark : {A : Type} → A → T A → T A → Prop where
  | token {A : Type} {x : A} {m : T A} : Token m → Mark x m (var x)
  | sym {A : Type} {x y : A} : Mark x (var y) (var y)
  | ap {A : Type} {x : A} {a b c d : T A} :
      Mark x a c → Mark x b d → Mark x (app a b) (app c d)
  | abs {A : Type} {x : A} {a b : T (Option A)} :
      Mark (some x) a b → Mark x (lam a) (lam b)

theorem Mark.same (x : A) (m : T A) : Mark x m m := by
  induction m with
  | var => exact .sym
  | app _ _ l r => exact .ap (l x) (r x)
  | lam _ i => exact .abs (i _)

theorem Mark.rename (h : Mark x m n) (f : A → B) : Mark (f x) (ren f m) (ren f n) := by
  induction h generalizing B with
  | token a => rw [BohmSeed.renAsSub f]; exact .token (a.subst _)
  | sym => exact .sym
  | ap _ _ l r => exact .ap (l _) (r _)
  | abs _ i => exact .abs (i (Option.map f))

theorem Mark.subst (h : Mark x m n) {s t : A → T B} {y : B}
    (e : t x = var y) (k : ∀ i, Mark y (s i) (t i)) : Mark y (sub s m) (sub t n) := by
  induction h generalizing B with
  | token a => rw [sub,e]; exact .token (a.subst _)
  | sym => exact k _
  | ap _ _ l r => exact .ap (l e k) (r e k)
  | abs _ ih =>
    apply Mark.abs
    apply ih
    · rw [up,e]; rfl
    · intro i
      cases i with
      | none => exact .sym
      | some j => exact (k j).rename some

theorem Mark.step (h : Mark x m n) (a : Par m p) : ∃ q, Par n q ∧ Mark x p q := by
  induction a with
  | var => exact ⟨_,.refl _,h⟩
  | lam b ih =>
    cases h with
    | token t => exact t.passive.elim
    | abs d =>
      obtain ⟨_,e,f⟩ := ih d
      exact ⟨_,.lam e,.abs f⟩
  | app b c l r =>
    cases h with
    | token t => exact ⟨_,.refl _,.token (t.step (.app b c))⟩
    | ap d e =>
      obtain ⟨_,u,v⟩ := l d
      obtain ⟨_,w,z⟩ := r e
      exact ⟨_,.app u w,.ap v z⟩
  | root b c l r =>
    cases h with
    | token t => exact ⟨_,.refl _,.token (t.step (.root b c))⟩
    | ap d e =>
      cases d with
      | token t => exact t.passive.elim
      | abs g =>
        obtain ⟨_,u,v⟩ := l g
        obtain ⟨_,w,z⟩ := r e
        refine ⟨_,.root u w,v.subst rfl ?_⟩
        intro i
        cases i with
        | none => exact z
        | some => exact .sym

theorem Mark.red (h : Mark x m n) (a : Red m p) : ∃ q, Red n q ∧ Mark x p q := by
  induction a generalizing n with
  | refl => exact ⟨_,.refl,h⟩
  | step u _ ih =>
    obtain ⟨_,v,k⟩ := h.step u
    obtain ⟨_,w,z⟩ := ih k
    exact ⟨_,.step v w,z⟩

theorem Mark.small (h : Mark x m n) (e : nodes m < nodes first) : n = m := by
  induction h with
  | token t => exact (Nat.not_lt_of_le t.large e).elim
  | sym => rfl
  | ap _ _ l r => rw [nodes] at e; rw [l (by omega),r (by omega)]
  | abs _ i => rw [nodes] at e; rw [i (by omega)]

/-- The only possible marked subterm is one suffix, including depth zero. -/
theorem suffix (x : A) (k : Nat) {q : T A}
    (g : Mark x (closedIn (it omegaTerm k first)) q) :
    q = closedIn (it omegaTerm k first) ∨ ∃ j, q = it (closedIn omegaTerm) j (var x) := by
  induction k generalizing q with
  | zero =>
    change Mark x (closedIn (delta omegaTerm) ·ₗ closedIn (delta omegaTerm)) q at g
    cases g with
    | token => exact .inr ⟨0,rfl⟩
    | ap a b =>
      have sm : nodes (closedIn (delta omegaTerm) : T A) < nodes first := by
        rw [closedIn,nodesRen]; decide
      rw [a.small sm,b.small sm]
      exact .inl rfl
  | succ k ih =>
    change Mark x (closedIn omegaTerm ·ₗ closedIn (it omegaTerm k first)) q at g
    cases g with
    | token => exact .inr ⟨0,rfl⟩
    | ap a b =>
      have sm : nodes (closedIn omegaTerm : T A) < nodes first := by
        rw [closedIn,nodesRen]; decide
      rw [a.small sm]
      rcases ih b with rfl | ⟨j,rfl⟩
      · exact .inl rfl
      · exact .inr ⟨j+1,rfl⟩

def openAt (H : Closed) : T (Option Empty) := closedIn H ·ₗ var none

theorem specialize {q : T (Option Empty)} (r : Red (openAt H) q) (t : Closed) :
    Red (H ·ₗ t) (sub (plug t) q) := by
  have u := r.map (f := sub (plug t)) (fun h => h.subst (fun _ => .refl _))
  rw [openAt,sub,closedSub,closedSelf] at u
  exact u

/-- A single reduction on a free variable. No extensional principle. -/
theorem classify (e : Fixed H first) :
    (∀ t : Closed, Beta (H ·ₗ t) first) ∨
      ∃ k, Red (openAt H) (it (closedIn omegaTerm) k (var none)) := by
  obtain ⟨w,u,v⟩ := churchRosser.mp e
  have l : Mark none (closedIn (H ·ₗ first)) (openAt H) :=
    .ap (.same _ _) (.token ⟨first,.refl,rfl⟩)
  obtain ⟨_,r,g⟩ := l.red (u.map (f := closedIn) (fun p => p.rename _))
  obtain ⟨k,rfl⟩ := shape v
  rcases suffix _ k g with rfl | ⟨j,rfl⟩
  · left
    intro t
    have h := specialize r t
    rw [closedSub,closedSelf] at h
    exact h.sound.trans v.sound.symm
  · exact .inr ⟨j,r⟩

/-- The same exponent works on all inputs when a second value is preserved. -/
theorem powers (e : Fixed H first) (b : Fixed H Y) (d : ¬ Beta first Y) :
    ∃ k, ∀ t : Closed, Red (H ·ₗ t) (it omegaTerm k t) := by
  rcases classify e with l | ⟨k,r⟩
  · exact (d ((l Y).symm.trans b)).elim
  refine ⟨k,fun t => ?_⟩
  have subIt (j : Nat) :
      sub (plug t) (it (closedIn omegaTerm) j (var none)) = it omegaTerm j t := by
    induction j with
    | zero => rfl
    | succ n ih => rw [it,sub,closedSub,closedSelf,ih,it]
  rw [← subIt]
  exact specialize r t

theorem tailRed (h : Red (omegaTerm ·ₗ X) Y) :
    ∃ t, Y = omegaTerm ·ₗ t ∧ Red X t := by
  generalize e : omegaTerm ·ₗ X = s at h
  induction h generalizing X with
  | refl => exact ⟨_,e.symm,.refl⟩
  | step p _ ih =>
    cases e
    cases p with
    | app d f =>
      rw [omegaRigid d] at ih
      obtain ⟨_,rfl,g⟩ := ih rfl
      exact ⟨_,rfl,.step f g⟩

theorem cancelOmega (e : Beta (omegaTerm ·ₗ X) (omegaTerm ·ₗ Y)) : Beta X Y := by
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨_,rfl,u⟩ := tailRed l
  obtain ⟨_,a,v⟩ := tailRed r
  cases (T.app.inj a).2
  exact u.sound.trans v.sound.symm

theorem fixedPower (k : Nat) : Fixed omegaTerm (it omegaTerm k X) ↔ Fixed omegaTerm X := by
  induction k with
  | zero => exact Iff.rfl
  | succ i ih => exact ⟨fun h => ih.mp (cancelOmega h),fun h => .app .refl (ih.mpr h)⟩

/-- Even an observer chosen after seeing X cannot turn a nonfixed X into
    a fixed point. The second anchor Y need only differ from first. -/
theorem exactTest (e : Fixed H first) (b : Fixed H Y) (d : ¬ Beta first Y) (X : Closed) :
    Fixed omegaTerm (H ·ₗ X) ↔ Fixed omegaTerm X := by
  obtain ⟨k,r⟩ := powers e b d
  exact ⟨fun h => (fixedPower k).mp (transport (r X).sound h),
    fun h => transport (r X).sound.symm ((fixedPower k).mpr h)⟩

theorem noReturn (d : ¬ Beta first Y) : ¬ Pointwise.Returns omegaTerm first Y := by
  intro r
  obtain ⟨H,a,b,h⟩ := r omegaTerm
  exact sameViewsNotBeta.2.2.2 (((exactTest a b d _).mp h).symm)

theorem negative :
    Infinite omegaTerm ∧ Fixed omegaTerm first ∧ Fixed omegaTerm second ∧
    ¬ Beta first second ∧ ¬ Pointwise.Returns omegaTerm first second :=
  ⟨Relevant.omegaExample,pointFixed _,secondFixed,twoPaths,noReturn twoPaths⟩

/-- With only one anchor a constant observer can always succeed. -/
theorem coincident : Pointwise.Returns omegaTerm first first :=
  fun t => ⟨const first,constApply _ _,constApply _ _,
    transport (constApply first t).symm (pointFixed omegaTerm)⟩

/-! The same Ω admits infinitely many other anchors that work together.
    In fact this holds for every function with a λI representative. -/

def family (G : Closed) := Relevant.seed G ·ₗ Relevant.seed G

theorem familyFixed (G t : Closed) : Fixed G (family G ·ₗ t) := by
  unfold Fixed family
  apply Beta.symm
  apply Beta.trans (.app Beta.root .refl)
  rw [sub]
  apply Beta.trans Beta.root
  have shift : sub (up (plug (Relevant.seed G))) (ren some (ren some G)) = ren some G := by
    rw [subRen]
    exact (renSub (ren some G) (plug (Relevant.seed G)) some).symm.trans (by rw [cancel])
  simp only [sub,shift,up,plug,cancel]
  exact .refl

theorem manyGood {F G : Closed} (e : Beta F G) (l : Relevant.LambdaI G) :
    ∃ u : Nat → Closed, (∀ i, Fixed F (u i)) ∧
      (∀ i j, Beta (u i) (u j) → i = j) ∧
      (∀ i j, Pointwise.Returns F (u i) (u j)) := by
  have w : Relevant.LambdaI (family G) := ⟨Relevant.seedI l,Relevant.seedI l⟩
  obtain ⟨u,f,d⟩ := Relevant.infiniteOfLambdaI .refl w
  have hit (t : Closed) : Fixed F (family G ·ₗ t) :=
    (Beta.app e .refl).trans (familyFixed _ _)
  exact ⟨u,fun i => transport (f i) (hit _),d,fun i j t => ⟨_,f i,f j,hit t⟩⟩

theorem positive :
    ∃ u : Nat → Closed, (∀ i, Fixed omegaTerm (u i)) ∧
      (∀ i j, Beta (u i) (u j) → i = j) ∧
      (∀ i j, Pointwise.Returns omegaTerm (u i) (u j)) :=
  manyGood .refl ⟨⟨.inl rfl,True.intro,True.intro⟩,⟨.inl rfl,True.intro,True.intro⟩⟩

open Generator AllPoints
open DeedBox.Missed (Hit hitClosed)

/-- This counterexample also fits the hit and miss version. A common
    reduct with the first solution cannot hide the padded seed. -/
theorem firstIsMissed : ¬ Hit omegaTerm first := by
  rintro ⟨i,e⟩
  let G := pad omegaTerm U
  have avoid : Avoids (compile G) i first := by
    intro y b
    refine ⟨_,.refl,?_⟩
    apply Classical.byContradiction
    intro present
    apply firstMisses
    intro D
    have g := throughTerm (seedGenerates omegaTerm U i) (universalU D)
    exact generatesBack b (Classical.byContradiction fun h => present (lacksFromMissing g h))
  obtain ⟨k,w⟩ := exactTransfer (Tail.tracked G i) e.symm avoid
  have u := w _ (nestChain _ _ (Probes.openPack second) (Nat.le_refl k))
  rw [Tail.readSeedSub,sub,Nat.sub_zero,closedSelf] at u
  have f : Fixed G second := padFixed _ secondFixed
  have q := (Tail.truncClosed G i k second).trans (Tail.fixedIter f _)
  exact twoPaths (u.symm.trans q)

theorem hitMissFailure (h : Hit omegaTerm X) :
    ¬ Pointwise.Returns omegaTerm X first := by
  intro r
  apply noReturn (Y := X) (fun e => firstIsMissed (hitClosed _ e.symm h))
  intro t
  obtain ⟨h,a,b,c⟩ := r t
  exact ⟨h,b,a,c⟩

/-- Keeping a final inertly applied argument gives a checkable nonfixed
    input. The head-divergence premise is separate from the certificate search. -/
theorem lastArgument {P : Closed} (h : ∀ b, ¬ Red P (lam b))
    (r : Red (P ·ₗ X) Z) : ∃ u v, Z = u ·ₗ v ∧ Red X v := by
  generalize e : P ·ₗ X = s at r
  induction r generalizing P X with
  | refl => exact ⟨_,_,e.symm,.refl⟩
  | step p _ ih =>
    cases e
    cases p with
    | root => exact (h _ .refl).elim
    | app f g =>
      obtain ⟨_,_,a,w⟩ := ih (fun _ t => h _ (.step f t)) rfl
      exact ⟨_,_,a,.step g w⟩

theorem trailing {P : Closed} (h : ∀ b, ¬ Red P (lam b)) :
    ¬ Fixed omegaTerm (P ·ₗ omegaTerm) := by
  intro a
  obtain ⟨_,l,r⟩ := churchRosser.mp a
  obtain ⟨_,rfl,t⟩ := tailRed l
  obtain ⟨_,_,g,k⟩ := lastArgument h r
  cases (T.app.inj g).2
  exact sameViewsNotBeta.2.2.2
    (transport (t.sound.trans k.sound.symm) a).symm

theorem listFailure {P : Closed} (h : ∀ b, ¬ Red P (lam b))
    (a : Fixed H first) (b : Fixed H Y) (d : ¬ Beta first Y) :
    ¬ Fixed omegaTerm (H ·ₗ (P ·ₗ omegaTerm)) :=
  fun g => trailing h ((exactTest a b d _).mp g)

end FrontierResearch.Rigid.Return
