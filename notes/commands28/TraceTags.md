# Universal steps and exact positions · Lean input

28 December 2026 · [Reproduction](late-replay.md)

Append to GrantEdge as specified by the [runner](../../experiments/commands28/latechecks.py). [Argument](late.md) and [hostile review](../../reviews/commands28/late.md).

SHA-256 `9cd6e0e8d0f0f4905847fa65efb181ef09b6be4ffbea816e4bd2346e0604eb09`

```lean
namespace FrontierResearch.Trap28.Call
open T MeterProject Histories
open FrontierResearch.Data FrontierResearch.Data.D
open OpenLabels.Wait (Zero)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {F x y t u g : Closed} {c : Stages.Data} {P : Closed → Prop}

structure Envs (A : Type) where
  env : Data.D → A → Closed
  built : ∀ a, Build (fun d => syntaxOf (env d a))
  covers : ∀ σ : A → Closed, ∃ d, ∀ a, Beta (env d a) (σ a)

def firstEnv : Envs Empty where
  env := fun _ => Empty.elim
  built := fun a => nomatch a
  covers := fun _ => ⟨z,fun a => nomatch a⟩

def Envs.more (e : Envs A) : Envs (Option A) where
  env := fun d a => match a with
    | none => Interpret.term (l d)
    | some b => e.env (r d) b
  built := by
    rintro (_|a)
    · exact Interpret.codeBuild.after (.left .input)
    · exact (e.built a).after (.right .input)
  covers := by
    intro σ
    obtain ⟨d,h⟩ := Interpret.covers (σ none)
    obtain ⟨q,k⟩ := e.covers (fun a => σ (some a))
    refine ⟨p d q,?_⟩
    rintro (_|a)
    · exact h
    · exact k a

theorem subBuild (m : T A) (σ : Data.D → A → T B)
    (h : ∀ f : B → Data.D, ∀ a, Build (fun d => enc f (σ d a))) :
    ∀ f : B → Data.D, Build (fun d => enc f (sub (σ d) m)) := by
  induction m generalizing B with
  | var x => exact fun f => h f x
  | app _ _ l r => exact fun f => .pair (l σ h f) (r σ h f)
  | lam m ih =>
    intro f
    refine .pair (.fixed _) (ih (fun d => up (σ d)) ?_ (liftD f))
    intro g a
    cases a with
    | none => exact .fixed _
    | some x =>
      simp only [up,Moves.encRen (fun i => g (some i)) g some (fun _ => rfl)]
      exact h (fun i => g (some i)) x

theorem codeSub (e : Envs A) (m : T A) : Build (fun d => syntaxOf (sub (e.env d) m)) := by
  refine subBuild m e.env ?_ Empty.elim
  intro f a
  have eq : f = Empty.elim := funext (fun x => nomatch x)
  rw [eq]
  exact e.built a

def serves (F : Closed) (m n : T A) (t : Closed) :=
  @Paired A (protect F t) m n

theorem servesSat (F : Closed) (m n : T A) : Sat (serves F m n) := by
  rintro t u k ⟨σ,l,r⟩
  exact ⟨σ,l.trans (changed k),r.trans (changed k)⟩

theorem servesSearch (F : Closed) (e : Envs A) (m n : T A) :
    Histories.Search (serves F m n) := by
  have b (v) : Build (pack2 (fun t d =>
      comparison.verify (p (p (syntaxOf (sub (e.env (l d)) v)) (HalfCode F t)) (r d)))) :=
    comparison.build.after (.pair (.pair ((codeSub e v).after (.left (.right .input)))
      ((buildHalf F).after (.left .input))) (.right (.right .input)))
  let test := fun t d => pick
    (comparison.verify (p (p (syntaxOf (sub (e.env (l d)) m)) (HalfCode F t)) (l (r d))))
    (comparison.verify (p (p (syntaxOf (sub (e.env (l d)) n)) (HalfCode F t)) (r (r d)))) (p z z)
  refine ⟨test, .casesD ((b m).two (.left .input) (.pair (.left (.right .input))
    (.left (.right (.right .input))))) ((b n).two (.left .input) (.pair (.left (.right .input))
    (.right (.right (.right .input))))) (.fixed _),?_⟩
  intro t
  constructor
  · rintro ⟨σ,s,v⟩
    obtain ⟨d,h⟩ := e.covers σ
    obtain ⟨a,u⟩ := (comparison.correct _ (W F t)).mp ((Bohm.betaSub h m).trans s)
    obtain ⟨b,w⟩ := (comparison.correct _ (W F t)).mp ((Bohm.betaSub h n).trans v)
    refine ⟨p d (p a b),?_⟩
    simp only [test,l,r,halfCode,u,w,pick]
  · rintro ⟨d,h⟩
    unfold test at h
    rw [halfCode] at h
    cases q : comparison.verify (p (p (syntaxOf (sub (e.env (l d)) m))
      (syntaxOf (W F t))) (l (r d))) with
    | z =>
      rw [q] at h
      exact ⟨_,(comparison.correct _ _).mpr ⟨_,q⟩,(comparison.correct _ _).mpr ⟨_,h⟩⟩
    | p a b => rw [q] at h; cases h

end FrontierResearch.Trap28.Call
#print axioms FrontierResearch.Trap28.Call.servesSearch

namespace FrontierResearch.Trap28.Call
open T MeterProject Histories
open FrontierResearch.Data FrontierResearch.Data.D
open OpenLabels.Wait (Zero)
open ZeroReturn.Search (Avoid avoidable weakenTest union finite zeroMiss)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {F x y t u g : Closed} {c : Stages.Data} {P Q : Closed → Prop}

def Typical (P : Closed → Prop) : Prop :=
  Avoid (fun g => ∃ x : Closed, ¬ P (g ·ₗ x))

theorem Typical.ofAll (d : ∀ t, P t) : Typical P := by
  refine weakenTest ZeroReturn.Search.testBinder ?_
  rintro _ ⟨x,h⟩
  exact (h (d _)).elim

theorem Typical.mono (a : Typical P) (d : ∀ t, P t → Q t) : Typical Q := by
  refine weakenTest a ?_
  rintro _ ⟨x,h⟩
  exact ⟨x,fun u => h (d _ u)⟩

theorem Typical.and (a : Typical P) (b : Typical Q) :
    Typical (fun t => P t ∧ Q t) := by
  refine weakenTest (union a b) ?_
  rintro g ⟨x,h⟩
  by_cases k : P (g ·ₗ x)
  · exact .inr ⟨x,fun e => h ⟨k,e⟩⟩
  · exact .inl ⟨x,k⟩

theorem Typical.negative (s : Histories.Search P) (a : Sat P) (h : ¬ P t) :
    Typical (fun u => ¬ P u) := by
  have b : Avoid (fun g => ∃ x : Closed, P (g ·ₗ x)) := by
    refine avoidable (argumentSearch s a) (const t) ?_
    rintro g e ⟨x,v⟩
    exact h (a ((Beta.app e .refl).trans (constApply _ _)) v)
  refine weakenTest b ?_
  rintro _ ⟨x,k⟩
  exact ⟨x,Classical.byContradiction k⟩

theorem Typical.find (a : Typical P) :
    ∃ g : Closed, Zero g ∧ ∀ x : Closed, P (g ·ₗ x) := by
  obtain ⟨g,q,v⟩ := zeroMiss a
  exact ⟨g,q,fun x => Classical.byContradiction (fun h => v ⟨x,h⟩)⟩

theorem Typical.finiteList {ι : Type _} {R : ι → Closed → Prop} (l : List ι)
    (d : ∀ i ∈ l, Typical (R i)) : Typical (fun t => ∀ i ∈ l, R i t) := by
  refine weakenTest (finite (Tst := fun i g => ∃ x : Closed, ¬ R i (g ·ₗ x)) l d) ?_
  rintro g ⟨x,h⟩
  obtain ⟨i,u⟩ := Classical.not_forall.mp h
  obtain ⟨b,v⟩ := Classical.not_forall.mp u
  exact ⟨i,b,x,v⟩

inductive Sparse (F : Closed) : {A : Type} → T A → T A → Prop where
  | var {A : Type} (x : A) : Sparse F (var x) (var x)
  | app {A : Type} {m n p q : T A} :
      Sparse F m p → Sparse F n q → Sparse F (app m n) (app p q)
  | lam {A : Type} {m n : T (Option A)} : Sparse F m n → Sparse F (lam m) (lam n)
  | root {A : Type} {m p : T (Option A)} {n q : T A} :
      (¬ ∀ t, serves F (lam m) n t) → Sparse F m p → Sparse F n q →
        Sparse F (app (lam m) n) (sub (plug q) p)

theorem sparseTypical {m n : T A} (d : Sparse F m n) (e : Envs A) :
    Typical (fun t => @Pulse (protect F t) false A m n) := by
  induction d with
  | var => exact .ofAll fun t => by letI := protect F t; exact .var _
  | app _ _ l r => exact ((l e).and (r e)).mono fun t h => by letI := protect F t; exact .app h.1 h.2
  | lam _ i => exact (i e.more).mono fun t h => by letI := protect F t; exact .lam h
  | @root _ m p n q b _ _ l r =>
    obtain ⟨u,h⟩ := Classical.not_forall.mp b
    have a := Typical.negative (servesSearch F e (lam m) n) (servesSat _ _ _) h
    exact (a.and ((l e.more).and (r e))).mono fun t k => by
      letI := protect F t
      exact .root (.inr k.1) k.2.1 k.2.2

inductive Chain (F : Closed) : Closed → Closed → Prop where
  | done {x : Closed} : Chain F x x
  | step {x y z : Closed} : Sparse F x y → Chain F y z → Chain F x z

def Thin (F y : Closed) := ∃ z, Chain F y z ∧ Red (F ·ₗ y) z

theorem thinTypical (d : Thin F y) : Typical (fun t => easy F t y) := by
  obtain ⟨z,k,h⟩ := d
  suffices Typical (fun t => @Rounds Empty (protect F t) 0 y z) from
    this.mono fun _ r => ⟨_,r,h⟩
  clear h
  induction k with
  | done => exact .ofAll fun _ => .done
  | step a _ ih =>
    refine ((sparseTypical a firstEnv).and ih).mono ?_
    intro t d
    letI := protect F t
    exact Steps.more (ℓ := false) (i := 0) d.1 d.2

end FrontierResearch.Trap28.Call
#print axioms FrontierResearch.Trap28.Call.thinTypical

namespace FrontierResearch.Trap28.Call
open T MeterProject Histories
open FrontierResearch.Data FrontierResearch.Data.D
open OpenLabels.Wait (Zero)
open ZeroReturn.Search (Avoid avoidable weakenTest union finite zeroMiss)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {F x y t u g : Closed} {c : Stages.Data} {P Q : Closed → Prop}

theorem toSparse {m n : T A} {b : Bool} (k : @Pulse (protect F t) b A m n)
    (u : b = false) : Sparse F m n := by
  induction k with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ i => exact .lam i
  | root a _ _ l r =>
    rcases a with s|s
    · cases u.symm.trans s
    exact .root (fun v => s (v t)) l r

theorem toChain {i : Nat} (d : @Rounds Empty (protect F t) i x y) (a : i = 0) :
    Chain F x y := by
  induction d with
  | done => exact .done
  | @more b i x y z k _ ih =>
    cases b with
    | false => exact .step (toSparse k rfl) (ih a)
    | true => simp at a

theorem thinIff (F y : Closed) : Thin F y ↔ ∃ t, easy F t y := by
  constructor
  · intro h
    obtain ⟨g,_,e⟩ := (thinTypical h).find
    exact ⟨_,e F⟩
  · rintro ⟨t,z,d,r⟩
    exact ⟨z,toChain d rfl,r⟩

theorem contactSearch (F y : Closed) :
    Histories.Search (fun t => Beta (X F t) y) := by
  let check := fun v d => comparison.verify (p (p (p (HalfCode F v) (HalfCode F v))
    (syntaxOf y)) d)
  have h := (buildHalf F).after (.left .input)
  refine ⟨check,comparison.build.after (.pair (.pair (.pair h h) (.fixed _)) (.right .input)),?_⟩
  intro t
  simp only [check,halfCode]
  exact comparison.correct _ _

def Service (F y t : Closed) := Beta (X F t) y ∧ ¬ easy F t y
def AllTags (F y : Closed) := (∀ t, Beta (X F t) y) ∧ ¬ Thin F y

theorem allIff (F y : Closed) : AllTags F y ↔ ∀ t, Service F y t := by
  constructor
  · rintro ⟨h,n⟩ t
    exact ⟨h t,fun d => n ((thinIff F y).mpr ⟨t,d⟩)⟩
  intro k
  refine ⟨fun t => (k t).1,fun v => ?_⟩
  obtain ⟨t,e⟩ := (thinIff F y).mp v
  exact (k t).2 e

theorem skip (a : ¬ AllTags F y) : Typical (fun t => ¬ Service F y t) := by
  by_cases h : ∀ t, Beta (X F t) y
  · have s : Thin F y := Classical.byContradiction fun n => a ⟨h,n⟩
    exact (thinTypical s).mono fun _ e p => p.2 e
  obtain ⟨t,w⟩ := Classical.not_forall.mp h
  have b : Sat (fun t => Beta (X F t) y) := fun k e => (same k).symm.trans e
  exact (Typical.negative (contactSearch F y) b w).mono fun _ n d => n d.1

theorem skipList (l : List Closed) (a : ∀ y ∈ l, ¬ AllTags F y) :
    Typical (fun t => ∀ y ∈ l, ¬ Service F y t) :=
  Typical.finiteList (R := fun y t => ¬ Service F y t) l (fun y b => skip (a y b))

theorem common (l : List Closed) (h : ∀ t, ∃ y ∈ l, Service F y t) :
    ∃ y ∈ l, AllTags F y := by
  apply Classical.byContradiction
  intro w
  obtain ⟨g,_,v⟩ := (skipList (F := F) l (fun y m k => w ⟨y,m,k⟩)).find
  obtain ⟨y,m,k⟩ := h (g ·ₗ F)
  exact v _ y m k

end FrontierResearch.Trap28.Call
#print axioms FrontierResearch.Trap28.Call.thinIff
#print axioms FrontierResearch.Trap28.Call.common

namespace FrontierResearch.Trap28.Call
open T MeterProject Histories
open FrontierResearch.Data FrontierResearch.Data.D
open OpenLabels.Wait (Zero)
open ZeroReturn.Search (Avoid avoidable weakenTest union finite zeroMiss)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {F x y t u g : Closed} {c : Stages.Data} {P Q : Closed → Prop}

def segment (c : Stages.Data) : Nat → List Closed
  | 0 => []
  | k+1 => Stages.entry c k :: Stages.twice c k :: segment c k

theorem memSegment (c : Stages.Data) (k : Nat) (y : Closed) :
    y ∈ segment c k ↔ ∃ j, j < k ∧ (y = Stages.entry c j ∨ y = Stages.twice c j) := by
  induction k with
  | zero => simp [segment]
  | succ k ih =>
    rw [segment,List.mem_cons,List.mem_cons,ih]
    constructor
    · rintro (a|a|⟨j,h,d⟩)
      · exact ⟨k,Nat.lt_succ_self k,.inl a⟩
      · exact ⟨k,Nat.lt_succ_self k,.inr a⟩
      · exact ⟨j,by omega,d⟩
    rintro ⟨j,b,e⟩
    by_cases v : j = k
    · subst j
      exact e.imp_right Or.inl
    exact .inr (.inr ⟨j,by omega,e⟩)

def Late (c : Stages.Data) (F : Closed) (k : Nat) (t : Closed) :=
  ∃ j, k ≤ j ∧ (Service F (Stages.entry c j) t ∨ Service F (Stages.twice c j) t)

theorem lateTypical (f : Frame F (End c)) (d : ¬ Infinite F) (k : Nat)
    (b : ∀ y ∈ segment c k, ¬ AllTags F y) : Typical (Late c F k) := by
  apply (skipList (segment c k) b).mono
  intro t a
  obtain ⟨y,⟨j,e⟩,s,p⟩ := required f d t
  have v : k ≤ j := by
    apply Classical.byContradiction
    intro h
    exact a y ((memSegment c k y).mpr ⟨j,by omega,e⟩) ⟨s,p⟩
  refine ⟨j,v,?_⟩
  rcases e with rfl|rfl
  · exact .inl ⟨s,p⟩
  · exact .inr ⟨s,p⟩

theorem eitherLate (c : Stages.Data) (F : Closed)
    (a : F = Stages.classifier c ∨ F = coat (Stages.classifier c))
    (d : ¬ Infinite F) (k : Nat) :
    (∃ y ∈ segment c k, AllTags F y) ∨
      ∃ g : Closed, Zero g ∧ (∀ x y : Closed, Beta (g ·ₗ x) (g ·ₗ y) ↔ Beta x y) ∧
        ∀ x : Closed, Late c F k (g ·ₗ x) := by
  have f : Frame F (End c) := by
    rcases a with rfl|rfl
    · exact plain c
    · exact rigid c
  by_cases b : ∃ y ∈ segment c k, AllTags F y
  · exact .inl b
  obtain ⟨g,z,q⟩ := (lateTypical f d k (fun y m s => b ⟨y,m,s⟩)).find
  exact .inr ⟨g,z,fun _ _ => ⟨fun v => (ZeroReturn.Sequence.cancelBoth z z v).2,
    fun v => .app .refl v⟩,q⟩

theorem closedProper (F m n : Closed) : ¬ ∀ t, serves F m n t := by
  intro r
  have h (t) : Beta m (W F t) := by
    obtain ⟨σ,l,_⟩ := r t
    rw [onClosed] at l
    exact l
  exact Nat.zero_ne_one (witnessDistinct _ _
    (detects ((h (witness 0)).symm.trans (h (witness 1)))))

end FrontierResearch.Trap28.Call
#print axioms FrontierResearch.Trap28.Call.eitherLate
#print axioms FrontierResearch.Trap28.Call.closedProper

namespace FrontierResearch.Trap28.Call.Mark
open T MeterProject Histories Stages Factor Recurrence
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F x y t u g : Closed} {c : Stages.Data} {V : Stages.Body} {k : Nat}

def clean : Closed := lam (lam (var (some none) ·ₗ var none))
def betaBody : T (Option (Option (Option Empty))) := var (some (some none)) ·ₗ var none
def ink : Closed := lam (lam (lam betaBody ·ₗ var none))

theorem markStep : Red ink clean := by
  exact .step (.lam (.lam (.root (.refl _) (.refl _)))) .refl

theorem universal (F t : Closed) :
    serves F (lam betaBody) (var none) t := by
  refine ⟨fun _ => W F t,?_,.refl⟩
  change Beta (lam (ren some (W F t) ·ₗ var none)) (W F t)
  exact .lam (Factor.openBinder .refl)

theorem immobile (d : @Pulse (protect F t) false Empty ink x) : x = ink := by
  cases d with | lam d =>
    cases d with | lam d =>
      cases d with
      | root a _ _ =>
        rcases a with h|h
        · cases h
        exact (h (universal F t)).elim
      | app a b =>
        cases b
        cases a with | lam d =>
          cases d with | app a b =>
            cases a; cases b
            rfl

theorem stuck {i : Nat} (d : @Rounds Empty (protect F t) i ink x) (h : i = 0) :
    x = ink := by
  generalize e : ink = m at d
  induction d with
  | done => rfl
  | @more b i x y z k _ ih =>
    cases b with
    | false =>
      cases e
      exact (ih h (immobile k).symm).trans (immobile k)
    | true => simp at h

theorem normalClean : Rigid clean := by
  intro _ d
  cases d with | lam d =>
    cases d with | lam d =>
      cases d with | app a b =>
        cases a; cases b
        rfl

theorem neverInk (q : WeakHead.Path x clean) : ¬ Red x ink := by
  intro r
  generalize e : clean = m at q
  induction q with
  | refl => cases e; cases normalClean.eq r
  | step a _ ih =>
    rcases Shorten.expose a r with v|v
    · cases a <;> cases v
    exact ih v e

def leaf (c : Stages.Data) (x : Closed) :=
  lam (stage c 0 ink (item c 1 x ·ₗ gAt c 0))

theorem read (h : @Compare Empty (protect F t) 0 (leaf c x) (classifier c ·ₗ y)) :
    ∃ z, Source c y z ∧ Red z ink := by
  letI := protect F t
  obtain ⟨_,l,r⟩ := h
  obtain ⟨u,rfl,d⟩ := binder l
  rcases Shorten.expose (n := Shorten.out (Stages.body c) y) .root r with v|v
  · cases v
  rw [outBody] at v
  obtain ⟨_,e,q⟩ := Shorten.binder v
  cases lam.inj e
  obtain ⟨z,s,_,a,w⟩ := (descend c 0 ink y u).1 (.inl rfl) (.inl rfl) .nil d q
  exact ⟨z,s,(stuck a rfl) ▸ w⟩

end FrontierResearch.Trap28.Call.Mark
#print axioms FrontierResearch.Trap28.Call.Mark.read

namespace FrontierResearch.Trap28.Call.Mark
open T MeterProject Histories Stages Factor Recurrence
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F x y t u g : Closed} {c : Stages.Data} {V : Stages.Body} {k : Nat}

theorem leftClass (c : Stages.Data) (x : Closed) (v : Beta (entry c 0) clean) :
    Beta (classifier c ·ₗ x) (leaf c x) := by
  refine (Links.applyBody c x).trans (.lam ((Links.advance c 0 x).sound.trans ?_))
  exact .app (.app .refl (.app .refl (Factor.weaken (v.trans markStep.sound.symm) some))) .refl

def wrapped (c : Stages.Data) (x : Closed) := omegaTerm ·ₗ leaf c x

structure Shape (c : Stages.Data) (F : Closed) (paint : Closed → Closed) : Prop where
  writes : ∀ x, Beta (entry c 0) clean → Beta (F ·ₗ x) (paint x)
  gets : ∀ x y t, @Compare Empty (protect F t) 0 (paint x) (F ·ₗ y) →
    ∃ z, Source c y z ∧ Red z ink
  stops : ∀ x, ¬ Beta (F ·ₗ x) ink

theorem plainShape (c : Stages.Data) : Shape c (classifier c) (leaf c) := by
  refine ⟨leftClass c,fun _ _ _ d => read d,?_⟩
  intro x e
  have v := ((Links.applyBody c x).symm.trans e).trans markStep.sound
  obtain ⟨_,l,r⟩ := churchRosser.mp v
  obtain ⟨_,q,s⟩ := Shorten.binder l
  rw [normalClean.eq r] at q
  exact noLam (c := c) ((lam.inj q) ▸ s : Red (item c 0 x) (lam (var (some none) ·ₗ var none)))

theorem rigidShape (c : Stages.Data) : Shape c (coat (classifier c)) (wrapped c) := by
  constructor
  · intro x v
    exact coatStep.sound.trans (.app .refl (leftClass c x v))
  · intro x y t d
    letI := protect (coat (classifier c)) t
    obtain ⟨z,l,r⟩ := d
    obtain ⟨_,rfl,u⟩ := omegaLeft l
    rcases Shorten.expose (m := coat (classifier c) ·ₗ y) .root r with v|v
    · cases v with
      | app a _ => cases a
    rw [openCoat] at v
    obtain ⟨_,e,b⟩ := omegaRight v
    cases (app.inj e).2
    exact read (F := coat (classifier c)) (t := t) ⟨_,u,b⟩
  · intro x e
    have q := (coatStep (m := classifier c) (x := x)).sound.symm.trans e
    obtain ⟨_,l,r⟩ := churchRosser.mp (q.trans markStep.sound)
    obtain ⟨_,e,_⟩ := omegaRight l
    rw [normalClean.eq r] at e
    cases e

variable {paint : Closed → Closed}

theorem different (s : Shape c F paint) (f : Fixed F y) : ¬ Red y ink :=
  fun h => s.stops y (f.trans h.sound)

def Clear (c : Stages.Data) (F : Closed) :=
  ∀ y, End c y → Fixed F y ∨ WeakHead.Path y clean

theorem noFree (s : Shape c F paint) (h : Clear c F) (f : Fixed F y)
    (e : Red y (paint x)) (t : Closed) : ¬ easy F t y := by
  intro d
  letI := protect F t
  obtain ⟨z,w,u⟩ := s.gets _ _ t (Compare.left d e)
  rcases w with rfl|b
  · exact different s f u
  rcases h z b with v|v
  · exact different s v u
  exact neverInk v u

theorem forced (s : Shape c F paint) (h : Clear c F)
    (v : Beta (entry c 0) clean) (f : Fixed F x) :
    Fixed F (paint x) ∧ Beta x (paint x) ∧ ¬ Thin F (paint x) := by
  have w := f.symm.trans (s.writes _ v)
  have p := Payload.fixedOfBeta f w
  refine ⟨p,w,fun a => ?_⟩
  obtain ⟨t,b⟩ := (thinIff _ _).mp a
  exact noFree s h p .refl t b

end FrontierResearch.Trap28.Call.Mark
#print axioms FrontierResearch.Trap28.Call.Mark.plainShape
#print axioms FrontierResearch.Trap28.Call.Mark.rigidShape
#print axioms FrontierResearch.Trap28.Call.Mark.forced

namespace FrontierResearch.Trap28.Call.Mark
open T MeterProject Histories Stages Factor Recurrence
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F x y t u g : Closed} {c : Stages.Data} {V : Stages.Body} {k : Nat}
open Meter28.Deliver (Zero pi box tr un sc incr job perform advance encode actual)
variable {B : Type} {J m n : Closed} {i : Nat}

def tick (x : T B) : T B := lam (lam (un (var none) ·ₗ ren some (ren some x)))
def forward : Closed := lam (tick (var none ·ₗ ren some (tr (sc 0)) ·ₗ ren some (box incr)))
def emit (J : Closed) := lam (var none ·ₗ ren some clean ·ₗ ren some (box (job J)))
def data (J : Closed) : Stages.Data := ⟨emit J, forward, const pi, pi⟩

theorem direct (J : Closed) : WeakHead.Path (entry (data J) 0) clean := by
  change WeakHead.Path (emit J ·ₗ pi) clean
  refine .step .root ?_
  simp only [sub,cancel,plug]
  exact .step (.left .root) (.step .root .refl)

theorem side (J : Closed) (i : Nat) : WeakHead.Path (twice (data J) i) clean := by
  let z := index (data J) i
  change WeakHead.Path (emit J ·ₗ (const pi ·ₗ z)) clean
  refine .step .root ?_
  simp only [sub,cancel,plug]
  exact .step (.left (.left .root)) (.step (.left .root) (.step .root .refl))

theorem tickSub (x v : Closed) :
    sub (plug x) (tick (var none ·ₗ ren some (tr (sc 0)) ·ₗ ren some (box v))) =
      tick (x ·ₗ tr (sc 0) ·ₗ box v) := by
  simp only [tick,un,pi,sub,subRen,up,plug]
  simp only [←renSub,subId]
  rfl

theorem accept {w : T (Option (Option Empty))} (n G : Closed) :
    Zero (tick n ·ₗ lam (lam w) ·ₗ box G) (G ·ₗ n) := by
  have t : Zero (tick n ·ₗ lam (lam w)) (lam (un (var none) ·ₗ ren some n)) := by
    refine (Zero.root _ _).trans ?_
    simp only [un,pi,sub,subRen,up,plug]
    rw [←renSub,subId]
    exact .refl _
  refine (t.app (.refl _)).trans ((Zero.root _ _).trans ?_)
  simp only [un,pi,sub,cancel,plug]
  exact (Meter28.Deliver.openBox G).app (.refl _)

theorem tickMove (h : Zero x y) : Zero (tick x) (tick y) :=
  .lam (.lam (.app (.refl _) ((h.rename some).rename some)))

theorem countIndex (i : Nat) (J : Closed) :
    Zero (index (data J) (i+1)) (tick (tr (sc i))) := by
  induction i with
  | zero =>
    change Zero (forward ·ₗ pi) _
    refine (Zero.root _ _).trans ?_
    rw [tickSub]
    apply tickMove
    exact ((Zero.root _ _).app (.refl _)).trans (Zero.root _ _)
  | succ i ih =>
    change Zero (forward ·ₗ index (data J) (i+1)) _
    refine ((Zero.refl _).app ih).trans ((Zero.root _ _).trans ?_)
    rw [tickSub]
    apply tickMove
    have d : tr (sc 0) = lam (lam (un (var (some none)))) := rfl
    rw [d]
    exact (accept _ _).trans (advance (.refl _))

theorem deliver (d : Red (J ·ₗ sc i) (encode y)) :
    Zero (entry (data J) (i+1)) y := by
  change Zero (emit J ·ₗ _) _
  refine ((Zero.refl _).app (countIndex i J)).trans ((Zero.root _ _).trans ?_)
  simp only [sub,cancel,plug]
  exact (accept _ _).trans (perform (.refl _) d)

end FrontierResearch.Trap28.Call.Mark
#print axioms FrontierResearch.Trap28.Call.Mark.direct
#print axioms FrontierResearch.Trap28.Call.Mark.side
#print axioms FrontierResearch.Trap28.Call.Mark.deliver

namespace FrontierResearch.Trap28.Call.Mark
open T MeterProject Histories Stages Factor Recurrence
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F x y t u g : Closed} {c : Stages.Data} {V : Stages.Body} {k : Nat}
open Meter28.Deliver (Zero pi box tr un sc incr job perform advance encode actual)
variable {B : Type} {J m n : Closed} {i : Nat}

def six : Nat → Closed
  | 0 => clean
  | k+1 => const (six k)

theorem supplyClean (F t : Closed) : Beta (W F t ·ₗ six 6) clean := by
  refine (out _ _ _).sound.trans ?_
  unfold G
  have one (k) (v) : Beta (six (k+1) ·ₗ v) (six k) := constApply _ _
  have p := one 5 S
  have q := (p.app .refl).trans (one 4 (box t))
  have r := (q.app .refl).trans (one 3 (Call.D F))
  have a := (r.app .refl).trans (one 2 (box Meter28.Deliver.ar))
  have b := (a.app .refl).trans (one 1 (box Meter28.Deliver.br))
  exact (b.app .refl).trans (one 0 _)

variable {paint : Closed → Closed}

theorem deltaSafe (s : Shape c F paint) (t : Closed) : ¬ Beta (delta F) (W F t) := by
  intro b
  have d : Beta (delta F ·ₗ six 6) (F ·ₗ (six 6 ·ₗ six 6)) := by
    refine Beta.trans .root ?_
    simp only [sub,plug,cancel]
    exact .refl
  exact s.stops _ (d.symm.trans ((b.app .refl).trans ((supplyClean _ _).trans markStep.sound.symm)))

theorem plainEasy (s : Shape c F paint) (t : Closed) : easy F t (point F) := by
  letI := protect F t
  have g : Gate false (delta F) (delta F) := by
    right
    rintro ⟨σ,l,_⟩
    rw [onClosed] at l
    exact deltaSafe s t l
  have d : Pulse false (point F) (sub (plug (delta F))
      (ren some F ·ₗ (var none ·ₗ var none))) := .root g (.refl _) (.refl _)
  simp only [sub,plug,cancel] at d
  exact ⟨_,Steps.more (ℓ := false) (i := 0) d .done,.refl⟩

theorem onPair (c : Stages.Data) (F : Closed)
    (a : F = classifier c ∨ F = coat (classifier c)) (k : Nat) :
    Beta (F ·ₗ entry c k) (F ·ₗ twice c k) := by
  rcases a with rfl|rfl
  · exact Links.realize c k
  exact coatStep.sound.trans ((Beta.app .refl (Links.realize c k)).trans coatStep.sound.symm)

abbrev Chosen (c : Stages.Data) (F : Closed) :=
  F = classifier c ∨ F = coat (classifier c)

structure Tape (J F : Closed) (paint : Closed → Closed) (A : Nat → Prop) : Prop where
  marked : ∀ i, A i → ∃ x, Fixed F x ∧ Red (J ·ₗ sc i) (encode (paint x))
  unmarked : ∀ i, ¬ A i → Red (J ·ₗ sc i) (encode (point F))
  complete : ∀ x, Fixed F x → ∃ i, A i ∧ Red (J ·ₗ sc i) (encode (paint x))

variable {A : Nat → Prop}

theorem Tape.positive (s : Shape (data J) F paint) (b : Tape J F paint A)
    (i : Nat) : Fixed F (entry (data J) (i+1)) := by
  by_cases a : A i
  · obtain ⟨x,h,r⟩ := b.marked i a
    have e := h.symm.trans (s.writes x (direct J).red.sound)
    exact Payload.fixedOfBeta h (e.trans (Meter28.erase (deliver r)).sound.symm)
  exact Payload.fixedOfBeta (pointFixed F) (Meter28.erase (deliver (b.unmarked i a))).sound.symm

theorem Tape.clear (s : Shape (data J) F paint) (b : Tape J F paint A) :
    Clear (data J) F := by
  rintro _ ⟨i,rfl|rfl⟩
  · cases i with
    | zero => exact .inr (direct J)
    | succ i => exact .inl (b.positive s i)
  exact .inr (side J i)

theorem collapse (a : Chosen (data J) F) (s : Shape (data J) F paint)
    (b : Tape J F paint A) (h : Fixed F x) : Beta x (F ·ₗ clean) := by
  obtain ⟨i,_,r⟩ := b.complete x h
  have e : Beta x (entry (data J) (i+1)) :=
    (h.symm.trans (s.writes _ (direct J).red.sound)).trans (Meter28.erase (deliver r)).sound.symm
  exact h.symm.trans ((Beta.app .refl e).trans ((onPair _ _ a _).trans
    (.app .refl (side J (i+1)).red.sound)))

theorem real (a : Chosen (data J) F) (s : Shape (data J) F paint)
    (b : Tape J F paint A) :
    Unique F ∧ (∀ t, ¬ Service F (entry (data J) 0) t) ∧
      (∀ i t, ¬ Service F (twice (data J) i) t) ∧
      ∀ i, Fixed F (entry (data J) (i+1)) ∧
        (∀ t, Service F (entry (data J) (i+1)) t ↔ A i) ∧
        (AllTags F (entry (data J) (i+1)) ↔ A i) := by
  have unique {x y : Closed} (f : Fixed F x) (g : Fixed F y) : Beta x y :=
    (collapse a s b f).trans (collapse a s b g).symm
  have cleanMiss (x t : Closed) (h : WeakHead.Path x clean) : ¬ Service F x t := by
    intro w
    have f := Payload.fixedOfBeta (fixed _ _) w.1
    exact s.stops _ ((f.trans h.red.sound).trans markStep.sound.symm)
  refine ⟨⟨point F, pointFixed F, fun _ h => unique h (pointFixed F)⟩,
    fun _ => cleanMiss _ _ (direct J),fun i _ => cleanMiss _ _ (side J i),?_⟩
  intro i
  have f := b.positive s i
  have hit (t) : Service F (entry (data J) (i+1)) t ↔ A i := by
    constructor
    · intro r
      apply Classical.byContradiction
      intro h
      exact r.2 (delivery (turns (deliver (b.unmarked i h))) (plainEasy s t))
    intro h
    obtain ⟨x,_,u⟩ := b.marked i h
    exact ⟨unique (fixed F t) f,noFree s (b.clear s) f (Meter28.erase (deliver u)) t⟩
  exact ⟨f,hit,⟨fun d => (hit F).mp ((allIff _ _).mp d F),
    fun w => (allIff _ _).mpr (fun t => (hit t).mpr w)⟩⟩

end FrontierResearch.Trap28.Call.Mark
#print axioms FrontierResearch.Trap28.Call.Mark.plainEasy
#print axioms FrontierResearch.Trap28.Call.Mark.real

namespace FrontierResearch.Trap28.Call.Mark
open T MeterProject Histories Stages Factor Recurrence
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F x y t u g : Closed} {c : Stages.Data} {V : Stages.Body} {k : Nat}
open Meter28.Deliver (Zero pi box tr un sc incr job perform advance encode actual)
variable {B : Type} {J m n : Closed} {i : Nat}

def operator (r : Bool) (c : Stages.Data) :=
  if r then coat (classifier c) else classifier c
def shade (r : Bool) (c : Stages.Data) :=
  if r then wrapped c else leaf c

theorem menu (r : Bool) (c : Stages.Data) :
    Chosen c (operator r c) ∧ Shape c (operator r c) (shade r c) := by
  cases r
  · exact ⟨.inl rfl,plainShape c⟩
  · exact ⟨.inr rfl,rigidShape c⟩

def jobAt (code : Closed → Nat) (x : Closed) := x ·ₗ sc (code x)

structure Table (A : Nat → Prop) (select : Closed → Nat → Closed) : Prop where
  valid : ∀ F i, A i → Fixed F (select F i)
  covers : ∀ F x, Fixed F x → ∃ i, A i ∧ select F i = x

def row (r : Bool) (c : Stages.Data) (A : Nat → Prop) [DecidablePred A]
    (select : Closed → Nat → Closed) (i : Nat) :=
  let F := operator r c
  if A i then shade r c (select F i) else point F

structure Worker (code : Closed → Nat) (r : Bool) (K : Closed)
    (A : Nat → Prop) [DecidablePred A] (select : Closed → Nat → Closed) : Prop where
  prints : ∀ x i, Red (K ·ₗ sc (code x) ·ₗ sc i)
    (encode (row r (data (jobAt code x)) A select i))

variable {r : Bool} {K : Closed} {code : Closed → Nat}
  {A : Nat → Prop} [DecidablePred A] {select : Closed → Nat → Closed}

theorem install (a : Table A select) (w : Worker code r K A select) :
    let J := jobAt code K
    Tape J (operator r (data J)) (shade r (data J)) A := by
  let J := jobAt code K
  let F := operator r (data J)
  constructor
  · intro i h
    refine ⟨_,a.valid F i h,?_⟩
    simpa only [row,if_pos h] using! w.prints K i
  · intro i h
    simpa only [row,if_neg h] using! w.prints K i
  intro x f
  obtain ⟨i,h,e⟩ := a.covers F x f
  cases e
  exact ⟨i,h,by simpa only [row,if_pos h] using! w.prints K i⟩

theorem prescribe (a : Table A select) (w : Worker code r K A select) :
    let c := data (jobAt code K)
    let F := operator r c
    Unique F ∧ (∀ t, ¬ Service F (entry c 0) t) ∧
      (∀ i t, ¬ Service F (twice c i) t) ∧
      ∀ i, Fixed F (entry c (i+1)) ∧ (∀ t, Service F (entry c (i+1)) t ↔ A i) ∧
        (AllTags F (entry c (i+1)) ↔ A i) := by
  have ⟨b,h⟩ := menu r (data (jobAt code K))
  exact real b h (install a w)

end FrontierResearch.Trap28.Call.Mark
#print axioms FrontierResearch.Trap28.Call.Mark.prescribe

namespace FrontierResearch.Trap28.Call
open T MeterProject Histories
open FrontierResearch.Data FrontierResearch.Data.D
open OpenLabels.Wait (Zero)
open ZeroReturn.Search (Avoid avoidable weakenTest union finite zeroMiss)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {F x y t u g : Closed} {c : Stages.Data} {P Q : Closed → Prop}

/-- Record every selected node of a given parallel derivation, root first.
    Keeping the labels as explicit indices lets different derivations with
    identical endpoints carry different records. -/
structure Site where
  vars : Type
  op : T vars
  arg : T vars

inductive Trace : {A : Type} → T A → T A → List Site → Prop where
  | var {A : Type} (x : A) : Trace (var x) (var x) []
  | app {A : Type} {m n p q : T A} {l r : List Site} :
      Trace m p l → Trace n q r → Trace (app m n) (app p q) (l ++ r)
  | lam {A : Type} {m n : T (Option A)} {l : List Site} :
      Trace m n l → Trace (lam m) (lam n) l
  | root {A : Type} {m p : T (Option A)} {n q : T A} {l r : List Site} :
      Trace m p l → Trace n q r →
        Trace (app (lam m) n) (sub (plug q) p) (⟨A,lam m,n⟩ :: (l ++ r))

inductive Itinerary : Closed → Closed → List Site → Prop where
  | done {x : Closed} : Itinerary x x []
  | more {x y z : Closed} {l r : List Site} :
      Trace x y l → Itinerary y z r → Itinerary x z (l ++ r)

def Whole (F : Closed) (s : Site) := ∀ t, serves F s.op s.arg t

theorem Trace.par {m n : T A} {l : List Site} (h : Trace m n l) : Par m n := by
  induction h with
  | var => exact .var _
  | app _ _ a b => exact .app a b
  | lam _ i => exact .lam i
  | root _ _ a b => exact .root a b

theorem logged {m n : T A} (h : Par m n) : ∃ l, Trace m n l := by
  induction h with
  | var => exact ⟨_,.var _⟩
  | lam _ i => obtain ⟨_,q⟩ := i; exact ⟨_,.lam q⟩
  | app _ _ a b =>
    obtain ⟨_,s⟩ := a
    obtain ⟨_,v⟩ := b
    exact ⟨_,.app s v⟩
  | root _ _ a b =>
    obtain ⟨_,s⟩ := a
    obtain ⟨_,v⟩ := b
    exact ⟨_,.root s v⟩

theorem loggedIff : Red x y ↔ ∃ l, Itinerary x y l := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨_,.done⟩
    | step a _ ih =>
      obtain ⟨_,q⟩ := logged a
      obtain ⟨_,r⟩ := ih
      exact ⟨_,.more q r⟩
  rintro ⟨_,h⟩
  induction h with
  | done => exact .refl
  | more a _ ih => exact .step a.par ih

theorem Trace.clean {m n : T A} {l : List Site} (h : Trace m n l)
    (a : ∀ s ∈ l, ¬ Whole F s) : Sparse F m n := by
  induction h with
  | var => exact .var _
  | app _ _ b c =>
    exact .app (b fun _ k => a _ (List.mem_append.mpr (.inl k)))
      (c fun _ k => a _ (List.mem_append.mpr (.inr k)))
  | lam _ i => exact .lam (i a)
  | root _ _ b c =>
    exact .root (a _ List.mem_cons_self)
      (b fun _ k => a _ (List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl k)))))
      (c fun _ k => a _ (List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr k)))))

theorem everySchedule {l : List Site} (h : ¬ Thin F y)
    (r : Red (F ·ₗ y) x) (d : Itinerary y x l) : ∃ s ∈ l, Whole F s := by
  apply Classical.byContradiction
  intro b
  refine h ⟨x,?_,r⟩
  clear h r
  induction d with
  | done => exact .done
  | more u _ ih =>
    refine .step (u.clean fun s v k => b ⟨s,List.mem_append.mpr (.inl v),k⟩) (ih ?_)
    rintro ⟨s,v,k⟩
    exact b ⟨s,List.mem_append.mpr (.inr v),k⟩

end FrontierResearch.Trap28.Call
#print axioms FrontierResearch.Trap28.Call.loggedIff
#print axioms FrontierResearch.Trap28.Call.everySchedule
```
