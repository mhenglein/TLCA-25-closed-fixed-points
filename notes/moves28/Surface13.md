# The same probes and the same actions for every row · Lean input

28 December 2026 · [Reproduction](rows-replay.md)

[Proof](rows.md). Read Gate.allPredicates, Conclusion.closedProbes and Switch.onePairEveryTest with Profile and Answer. This is a fixed construction. No finite nonsingleton is inferred.

SHA-256 `3740a807efd370f3bc5d0473f00d6ec8783c03c04a9f5fc7924a5347a39c87fe`

```lean
import FrontierResearch.JointImages.Main
import FrontierResearch.PeriodAmplification.Packets
import FrontierResearch.Interpret
import FrontierResearch.FixedTraces.Select
import FrontierResearch.FixedTraces.Shell
import FrontierResearch.AffineIterates
import FrontierResearch.JointImages.Block
import FrontierResearch.JointImages.Test
import FrontierResearch.AffineIterates

namespace FrontierResearch.TagA
open T Factor Bohm Histories
open JointImages.Block JointImages.Test
open Injective (box boxCongr fst fstBox project)
open DeedBox.Missed (ClosedUnder)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

def pi (i : Bool) : Closed := lam (lam (var (if i then none else some none)))
def key (i : Bool) : Closed := omegaTerm ·ₗ pi i
def onKey (x : Closed) : Prop :=
  Beta (fst x) (key false) ∨ Beta (fst x) (key true)

theorem piNormal (i : Bool) : normal (pi i) = true := by
  cases i <;> rfl

theorem keyRigid (i : Bool) : Rigid (key i) := by
  exact AffineIterates.rigidPair Bohm.omegaRigid rfl (normalRigid (piNormal i))

theorem keyApart {i j : Bool} (h : Beta (key i) (key j)) : i = j := by
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  have a := Rigid.eq (keyRigid i) l
  have b := Rigid.eq (keyRigid j) r
  have c := a.symm.trans b
  cases i <;> cases j <;> first | rfl | cases c

theorem keyDistinct : ¬ Beta (key false) (key true) := by
  intro h
  exact Bool.noConfusion (keyApart h)

theorem searchAt (i : Bool) : Search (fun x => Beta (fst x) (key i)) := by
  exact JointImages.Test.compare (JointImages.Test.fstBuild .input)
    (.fixed (Data.syntaxOf (key i))) (fun _ => rfl) (fun _ => rfl)

theorem onKeySearch : Search onKey := by
  change Search (fun x => Beta (fst x) (key false) ∨ Beta (fst x) (key true))
  exact (searchAt false).union (searchAt true)

theorem onKeyClosed : ClosedUnder onKey := by
  intro x y e h
  rcases h with h | h
  · exact .inl ((Beta.app e.symm .refl).trans h)
  exact .inr ((Beta.app e.symm .refl).trans h)

def seed : Closed := box (key false) ident

theorem seedOnKey : onKey seed :=
  .inl (fstBox _ _)

theorem classifier : ∃ C, Exact onKey C :=
  partition onKeySearch onKeyClosed seedOnKey

def TTag (C f t : Closed) := C ·ₗ box f t
def QTag (C t0 f' : Closed) := C ·ₗ box f' t0

theorem atKey (C : Closed) (h : Exact onKey C) (i : Bool) (t t0 : Closed) :
    Beta (TTag C (key i) t) (QTag C t0 (key i)) := by
  apply (h _ _).mpr
  cases i
  · exact .inr ⟨.inl (fstBox _ _), .inl (fstBox _ _)⟩
  exact .inr ⟨.inr (fstBox _ _), .inr (fstBox _ _)⟩

theorem openOn (C f t t0 : Closed) (e : Beta t t0) :
    Beta (TTag C f t) (QTag C t0 f) := by
  exact .app .refl (boxCongr .refl e)

theorem identNotKey (i : Bool) : ¬ Beta ident (key i) := by
  intro e
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  have a := Rigid.eq (rigidLam (rigidSpine none 0)) l
  have b := Rigid.eq (keyRigid i) r
  have c : ident = key i := a.symm.trans b
  cases c

theorem off (C : Closed) (h : Exact onKey C) (t t0 : Closed)
    (outside : ¬ Beta t t0) :
    ¬ Beta (TTag C ident t) (QTag C t0 ident) := by
  intro e
  rcases (h _ _).mp e with d | ⟨u,v⟩
  · exact outside (project d).2
  rcases u with u | u
  · exact (identNotKey false) ((fstBox _ _).symm.trans u)
  exact (identNotKey true) ((fstBox _ _).symm.trans u)

theorem pairKernel (C : Closed) (h : Exact onKey C)
    (f t g u : Closed) :
    Beta (C ·ₗ box f t) (C ·ₗ box g u) ↔
      Beta (box f t) (box g u) ∨
        ((Beta f (key false) ∨ Beta f (key true)) ∧
         (Beta g (key false) ∨ Beta g (key true))) := by
  constructor
  · intro e
    rcases (h _ _).mp e with e | ⟨p,q⟩
    · exact .inl e
    right
    constructor
    · rcases p with p | p
      · exact .inl ((fstBox _ _).symm.trans p)
      exact .inr ((fstBox _ _).symm.trans p)
    · rcases q with q | q
      · exact .inl ((fstBox _ _).symm.trans q)
      exact .inr ((fstBox _ _).symm.trans q)
  · rintro (e | ⟨p,q⟩)
    · exact (h _ _).mpr (.inl e)
    apply (h _ _).mpr
    right
    constructor
    · rcases p with p | p
      · exact .inl ((fstBox _ _).trans p)
      exact .inr ((fstBox _ _).trans p)
    · rcases q with q | q
      · exact .inl ((fstBox _ _).trans q)
      exact .inr ((fstBox _ _).trans q)

theorem control (t0 : Closed) :
    ∃ C, Exact onKey C ∧
      (∀ i t, Beta (TTag C (key i) t) (QTag C t0 (key i))) ∧
      (∀ f t, Beta t t0 → Beta (TTag C f t) (QTag C t0 f)) ∧
      (∀ t, ¬ Beta t t0 → ¬ Beta (TTag C ident t) (QTag C t0 ident)) := by
  obtain ⟨C,h⟩ := classifier
  refine ⟨C,h,?_,?_,?_⟩
  · intro i t
    exact atKey C h i t t0
  · intro f t e
    exact openOn C f t t0 e
  intro t e
  exact off C h t t0 e

#print axioms classifier
#print axioms keyDistinct
#print axioms atKey
#print axioms openOn
#print axioms off
#print axioms pairKernel
#print axioms control

end FrontierResearch.TagA


namespace FrontierResearch.W26.Gate
open T Factor Bohm Histories JointImages.Block JointImages.Test
open Injective (fst snd box fstBox sndBox boxCongr)
open DeedBox.Missed (ClosedUnder)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

def agrees (x : Closed) := Beta (fst x) (snd x)

theorem agreesSearch : Search agrees :=
  JointImages.Test.compare (fstBuild .input) (sndBuild .input) (fun _ => rfl) (fun _ => rfl)

theorem agreesStable : ClosedUnder agrees := by
  intro x y g h
  exact (Beta.app g.symm .refl).trans (h.trans (.app g .refl))

theorem agreesPair (x y : Closed) : agrees (box x y) ↔ Beta x y := by
  exact ⟨fun a => (fstBox _ _).symm.trans (a.trans (sndBox _ _)),
    fun h => (fstBox _ _).trans (h.trans (sndBox _ _).symm)⟩

theorem selected : ∃ C, Exact agrees C :=
  partition agreesSearch agreesStable ((agreesPair I I).mpr .refl)

noncomputable def test := Classical.choose selected
noncomputable def anchor : Closed := test ·ₗ box I I
noncomputable def reader (a b : Closed) : Closed :=
  lam (closedIn test ·ₗ box (closedIn a ·ₗ var none) (closedIn b ·ₗ var none))

theorem testPair (x y : Closed) : Beta (test ·ₗ box x y) anchor ↔ Beta x y := by
  rw [anchor,test,Classical.choose_spec selected]
  constructor
  · intro h
    apply (agreesPair x y).mp
    rcases h with e|⟨a,_⟩
    · exact agreesStable e.symm ((agreesPair I I).mpr .refl)
    exact a
  exact fun h => .inr ⟨(agreesPair _ _).mpr h,(agreesPair _ _).mpr .refl⟩

theorem run (a b x : Closed) :
    Beta (reader a b ·ₗ x) (test ·ₗ box (a ·ₗ x) (b ·ₗ x)) := by
  apply Beta.trans Beta.root
  simp only [sub,Injective.subBox,closedSub,closedSelf,plug]
  exact .refl

theorem allPredicates {P : Closed → Prop} (d : Search P) (c : ClosedUnder P) :
    ∃ r : Closed, ∀ x, P x ↔ Beta (r ·ₗ x) anchor := by
  obtain ⟨a,b,t⟩ := JointImages.Main.equation d c
  refine ⟨reader a b,fun x => ?_⟩
  rw [t,←testPair]
  exact ⟨fun e => (run a b x).trans e, fun e => (run a b x).symm.trans e⟩

#print axioms allPredicates
end FrontierResearch.W26.Gate

namespace FrontierResearch.W26
open T Factor Recurrence FixedTraces Shorten
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {i j : Bool} {u v w z : T A}

def d : T A := lam (var none ·ₗ var none)
def o : T A := d ·ₗ d
def sel (i : Bool) : T A := lam (lam (var (if i then none else some none)))
def key (i : Bool) : T A := o ·ₗ sel i

theorem rigO : Rigid (o : T A) := by
  intro t p
  have a : Rigid (d : T A) := normalRigid rfl
  cases p with
  | app l r => rw [a l,a r]; rfl
  | root l r =>
    cases a r
    cases rigidSpine none 1 l
    rfl

theorem rig (i : Bool) : Rigid (key i : T A) :=
  AffineIterates.rigidPair rigO rfl (normalRigid (by cases i <;> rfl))

theorem apart (e : Beta (key i : T A) (key j)) : i = j := by
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  have t := Rigid.eq (rig i) l
  have c := t.symm.trans (Rigid.eq (rig j) r)
  cases i <;> cases j <;> first | rfl | cases c

/- Only entire occurrences of the chosen closed key may change. -/
inductive Edit (i j : Bool) : {A : Type} → T A → T A → Prop where
  | key {A : Type} : Edit i j (W26.key i : T A) (W26.key j)
  | var {A : Type} (a : A) : Edit i j (T.var a) (T.var a)
  | app {A : Type} {u v w z : T A} : Edit i j u w → Edit i j v z → Edit i j (u ·ₗ v) (w ·ₗ z)
  | lam {A : Type} {u v : T (Option A)} : Edit i j u v → Edit i j (T.lam u) (T.lam v)

theorem Edit.refl (u : T A) : Edit i j u u := by
  induction u with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ b => exact .lam b

theorem Edit.flip (a : Edit i j u v) : Edit j i v u := by
  induction a with
  | key => exact .key
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ b => exact .lam b

theorem Edit.ren (a : Edit i j u v) (f : A → B) :
    Edit i j (FrontierResearch.ren f u) (FrontierResearch.ren f v) := by
  induction a generalizing B with
  | key => cases i <;> cases j <;> exact .key
  | var => exact .var _
  | app _ _ l r => exact .app (l _) (r _)
  | lam _ b => exact .lam (b _)

theorem Edit.sub (a : Edit i j u v) {f g : A → T B} (b : ∀ t, Edit i j (f t) (g t)) :
    Edit i j (FrontierResearch.sub f u) (FrontierResearch.sub g v) := by
  induction a generalizing B with
  | key => cases i <;> cases j <;> exact .key
  | var => exact b _
  | app _ _ l r => exact .app (l b) (r b)
  | lam _ h =>
    apply Edit.lam
    apply h
    intro t
    cases t with
    | none => exact .var _
    | some t => exact (b t).ren some

theorem Edit.beta (a : Edit i j u v) (h : Par u w) :
    ∃ z, Edit i j w z ∧ Par v z := by
  induction h with
  | var => cases a; exact ⟨_,.var _,.var _⟩
  | lam _ ih =>
    cases a with
    | lam e =>
      obtain ⟨_,p,q⟩ := ih e
      exact ⟨_,.lam p,.lam q⟩
  | app l r ih jh =>
    cases a with
    | key =>
      cases rig i (.app l r)
      exact ⟨_,.key,Par.refl _⟩
    | app a b =>
      obtain ⟨_,f,g⟩ := ih a
      obtain ⟨_,p,q⟩ := jh b
      exact ⟨_,.app f p,.app g q⟩
  | root _ _ ih jh =>
    cases a with
    | app a b =>
      cases a with
      | lam a =>
        obtain ⟨_,f,g⟩ := ih a
        obtain ⟨_,p,q⟩ := jh b
        refine ⟨_,f.sub ?_,.root g q⟩
        intro x
        cases x
        · exact p
        · exact .var _

theorem Edit.red (a : Edit i j u v) (h : Red u w) :
    ∃ z, Edit i j w z ∧ Red v z := by
  induction h generalizing v with
  | refl => exact ⟨_,a,.refl⟩
  | step t _ ih =>
    obtain ⟨_,f,g⟩ := a.beta t
    obtain ⟨_,p,q⟩ := ih f
    exact ⟨_,p,.step g q⟩

theorem liftComparison (U : Closed) {P : Closed} (e : Beta (U ·ₗ key i) P) (j : Bool) :
    ∃ x y, Red P x ∧ Red (U ·ₗ key j) y ∧ Edit i j x y := by
  obtain ⟨_,p,q⟩ := churchRosser.mp e
  obtain ⟨_,k,r⟩ := (Edit.app (Edit.refl U) (Edit.key (j := j))).red p
  exact ⟨_,_,q,r,k⟩

#print axioms liftComparison
#print axioms apart

theorem Edit.normalEq (a : Edit i j u v) (h : normal u = true) : v = u := by
  induction a with
  | key => contradiction
  | var => rfl
  | app _ _ l r =>
    simp only [normal,Bool.and_eq_true] at h
    rw [l h.1.2,r h.2]
  | lam _ b => rw [b h]

theorem Edit.omegaEq (e : Edit i j (o : T A) v) : v = o := by
  cases e with
  | app l r => rw [l.normalEq rfl,r.normalEq rfl]; rfl

/- The visible key is delayed until the hidden argument arrives. -/
def pin (i : Bool) (x : T A) := x ·ₗ sel false ·ₗ sel i
def cover (i : Bool) (x g : T A) := o ·ₗ pin i x ·ₗ g
def shell (i : Bool) (g : T (Option A)) := lam (cover i (var none) g)

theorem Edit.coverEq {k : Bool} {g : T A} {a : A}
    (e : Edit i j (cover k (T.var a) g) v) : ∃ t, v = cover k (T.var a) t := by
  cases e with
  | app f _ =>
    cases f with
    | app b l =>
      rw [b.omegaEq,l.normalEq (by cases k <;> rfl)]
      exact ⟨_,rfl⟩

theorem Edit.shellEq {k : Bool} {g : T (Option A)}
    (e : Edit i j (shell k g) v) : ∃ t, v = shell k t := by
  cases e with
  | lam b =>
    obtain ⟨_,rfl⟩ := b.coverEq
    exact ⟨_,rfl⟩

inductive Pending (i : Bool) : T A → Prop where
  | lit (g : T (Option A)) : Pending i (shell i g)
  | call (g : T (Option (Option A))) (a : T A) : Pending i (lam (shell i g) ·ₗ a)

theorem Pending.edit {k : Bool} (h : Pending k u) (e : Edit i j u v) : Pending k v := by
  cases h with
  | lit =>
    obtain ⟨_,rfl⟩ := e.shellEq
    exact .lit _
  | call =>
    cases e with
    | app a _ =>
      cases a with
      | lam b =>
        obtain ⟨_,rfl⟩ := b.shellEq
        exact .call _ _

theorem splitHead (i : Bool) (h : Red (o ·ₗ key i ·ₗ u) v) :
    ∃ t, v = o ·ₗ key i ·ₗ t := by
  generalize e : o ·ₗ key i ·ₗ u = t at h
  induction h generalizing u with
  | refl => exact ⟨_,e.symm⟩
  | step a _ ih =>
    cases e
    cases a with
    | app b _ =>
      have f : Rigid (o ·ₗ key i : T A) := AffineIterates.rigidPair rigO rfl (rig _)
      rw [f b] at ih
      exact ih rfl

open Bohm
variable {S : Closed → Prop} {a : A}

/- A marker transports actual reducts, even when beta duplicates it. -/
def Still (S : Closed → Prop) : Prop :=
  ∀ ⦃x⦄, S x → ∀ ⦃b⦄, ¬ Red x (T.lam b)

inductive Ink (i j : Bool) (S : Closed → Prop) :
    {A : Type} → A → T A → T A → Prop where
  | key {A : Type} {a : A} : Ink i j S a (W26.key i) (W26.key j)
  | hit {A : Type} {a : A} {x : Closed} {z : T A} :
      S x → Red (closedIn x) z → Ink i j S a (T.var a) z
  | name {A : Type} {a b : A} : b ≠ a → Ink i j S a (T.var b) (T.var b)
  | pair {A : Type} {a : A} {u v w z : T A} :
      Ink i j S a u w → Ink i j S a v z → Ink i j S a (u ·ₗ v) (w ·ₗ z)
  | abs {A : Type} {a : A} {u v : T (Option A)} :
      Ink i j S (some a) u v → Ink i j S a (lam u) (lam v)

theorem Ink.map (e : Ink i j S a u v) (f : A → B) (hf : ∀ t, t ≠ a → f t ≠ f a) :
    Ink i j S (f a) (ren f u) (ren f v) := by
  induction e generalizing B with
  | key => cases i <;> cases j <;> exact .key
  | hit h d =>
    have p := d.map (fun k => k.rename f)
    rw [Put.closedRen] at p
    exact .hit h p
  | name h => exact .name (hf _ h)
  | pair _ _ l r => exact .pair (l _ hf) (r _ hf)
  | @abs A t _ _ _ l =>
    apply Ink.abs
    apply l (Option.map f)
    intro x h
    cases x with
    | none => exact nofun
    | some x =>
      exact fun q => hf x (fun p => h (congrArg some p)) (Option.some.inj q)

theorem Ink.subst (e : Ink i j S a u v) {f g : A → T B} {b : B}
    (ha : f a = var b) (hf : ∀ t, t ≠ a → Ink i j S b (f t) (g t)) :
    Ink i j S b (sub f u) (sub g v) := by
  induction e generalizing B with
  | key => cases i <;> cases j <;> exact .key
  | hit h d =>
    have p := Probes.subRed g d
    rw [closedSub] at p
    rw [sub,ha]
    exact .hit h p
  | name h => exact hf _ h
  | pair _ _ l r => exact .pair (l ha hf) (r ha hf)
  | abs _ l =>
    apply Ink.abs
    apply l
    · simp only [up,ha,ren]
    intro x q
    cases x with
    | none => exact .name nofun
    | some x =>
      exact (hf x (fun p => q (congrArg some p))).map some
        (fun _ n t => n (Option.some.inj t))

theorem bareHit (t : Still S) {x : Closed} (d : S x) {b : T (Option A)}
    (p : Red (closedIn x) (lam b)) : False := by
  obtain ⟨z,r,e⟩ := unrename _ p
  cases z with
  | lam => exact t d r
  | var | app => cases e

theorem Ink.asLam (t : Still S) {b : T (Option A)} (e : Ink i j S a u (lam b)) :
    ∃ c, u = lam c ∧ Ink i j S (some a) c b := by
  cases e with
  | hit h d => exact (bareHit t h d).elim
  | abs f => exact ⟨_,rfl,f⟩

theorem Ink.pull (t : Still S) (e : Ink i j S a u v) (p : Par v w) :
    ∃ z, Ink i j S a z w ∧ Par u z := by
  induction p with
  | var =>
    cases e with
    | name h => exact ⟨_,.name h,.var _⟩
    | hit h b => exact ⟨_,.hit h b,.var _⟩
  | lam p ih =>
    obtain ⟨_,rfl,f⟩ := e.asLam t
    obtain ⟨_,h,r⟩ := ih f
    exact ⟨_,.abs h,.lam r⟩
  | app l r ih jh =>
    cases e with
    | key =>
      cases rig j (.app l r)
      exact ⟨_,.key,Par.refl _⟩
    | hit h b => exact ⟨_,.hit h (b.trans (.step (.app l r) .refl)),.var _⟩
    | pair f g =>
      obtain ⟨_,u,x⟩ := ih f
      obtain ⟨_,v,y⟩ := jh g
      exact ⟨_,.pair u v,.app x y⟩
  | root l r ih jh =>
    cases e with
    | hit h b => exact ⟨_,.hit h (b.trans (.step (.root l r) .refl)),.var _⟩
    | pair f g =>
      obtain ⟨_,rfl,b⟩ := f.asLam t
      obtain ⟨_,u,x⟩ := ih b
      obtain ⟨_,v,y⟩ := jh g
      refine ⟨_,u.subst ?_ ?_,.root x y⟩
      · rfl
      intro c d
      cases c with
      | none => exact v
      | some c => exact .name (fun h => d (congrArg some h))

theorem Ink.pulls (t : Still S) (e : Ink i j S a u v) (p : Red v w) :
    ∃ z, Ink i j S a z w ∧ Red u z := by
  induction p generalizing u with
  | refl => exact ⟨_,e,.refl⟩
  | step q _ ih =>
    obtain ⟨_,m,b⟩ := e.pull t q
    obtain ⟨_,n,c⟩ := ih m
    exact ⟨_,n,.step b c⟩

#print axioms Ink.pulls

theorem Edit.fix (e : Edit i j u v) (f : A → T A) (h : FrontierResearch.sub f u = u) :
    FrontierResearch.sub f v = v := by
  induction e with
  | key => cases j <;> rfl
  | var => exact h
  | app _ _ l r =>
    obtain ⟨p,q⟩ := T.app.inj h
    rw [FrontierResearch.sub,l f p,r f q]
  | lam _ b => exact congrArg T.lam (b _ (T.lam.inj h))

theorem Edit.closed {x : Closed} (e : Edit i j (closedIn x) v) :
    ∃ y : Closed, Edit i j x y ∧ v = closedIn y := by
  let f : A → Closed := fun _ => o
  have t := e.sub (f := f) (g := f) (fun _ => .refl _)
  rw [closedSub,closedSelf] at t
  refine ⟨_,t,?_⟩
  rw [closedIn,renSub]
  exact (e.fix _ (closedSub _ _)).symm

theorem Edit.mates {x : Closed} (h : ∀ ⦃b⦄, ¬ Red x (T.lam b)) :
    Still (Edit i j x) := by
  intro y e b p
  obtain ⟨_,a,q⟩ := e.flip.red p
  cases a with
  | lam => exact h q

def large (x : Closed) := 13 < nodes x

#print axioms Edit.mates

/- Two different literal stage systems. The selected left source is a free name. -/
namespace Passage
open FixedTraces.Stage FixedTraces.Track

variable {c e : Stages.Data} {k : Nat} {M N : T A}
    {D : T A → Prop} {R U V W Z L : T (Option A)}

def Got (S : Closed → Prop) (D : T A → Prop) : Prop :=
  ∃ x : Closed, S x ∧ ∃ y, D y ∧ Beta (closedIn x) y

def Trees (c e : Stages.Data) (i j : Bool) (a : A) (S : Closed → Prop)
    (D : T A → Prop) (Z : T (Option A)) : Prop :=
  ∀ {k M R N U W}, (M = var a ∨ Has c (var a) k R) → D N → Tail e D k U →
    Red (stage c k M R) Z → Red (stage e k N U) W →
    Ink i j S (some a) Z W → Got S D

def Forests (c e : Stages.Data) (i j : Bool) (a : A) (S : Closed → Prop)
    (D : T A → Prop) (Z : T (Option A)) : Prop :=
  ∀ {k R U W}, Has c (var a) k R → Tail e D k U → Red R Z → Red U W →
    Ink i j S (some a) Z W → Got S D

def Ind (c e : Stages.Data) (i j : Bool) (a : A) (S : Closed → Prop)
    (D : T A → Prop) (Z : T (Option A)) : Prop :=
  ∀ L, nodes L < nodes Z → Trees c e i j a S D L ∧ Forests c e i j a S D L

theorem notD (v : View c k M V) : V ≠ W26.d := by
  intro b
  cases v with
  | visible => cases b
  | pending p =>
    cases b
    obtain ⟨_,_,_,_,_,t,y,_⟩ := stageCases p
    have q := (app.inj t).1
    cases q
    cases y

theorem notO (r : Red (stage c k M R) V) : V ≠ o := by
  intro h
  obtain ⟨_,_,_,_,_,rfl,u,_⟩ := stageCases r
  exact notD u (app.inj h).1

theorem fork (v : View c k M V) (q : Ink i j S (some a) (V ·ₗ U) (W ·ₗ L)) :
    Ink i j S (some a) V W ∧ Ink i j S (some a) U L := by
  generalize el : V ·ₗ U = x at q
  generalize er : W ·ₗ L = y at q
  cases q with
  | key =>
    have t := (app.inj el).1
    cases t
    cases v
  | hit | name | abs => cases el
  | pair f g =>
    obtain ⟨rfl,rfl⟩ := app.inj el
    obtain ⟨rfl,rfl⟩ := app.inj er
    exact ⟨f,g⟩

theorem branch (p : Red (stage c k M R) V) (q : Ink i j S (some a) (V ·ₗ U) W) :
    ∃ r t, W = r ·ₗ t ∧ Ink i j S (some a) V r ∧ Ink i j S (some a) U t := by
  generalize el : V ·ₗ U = x at q
  cases q with
  | key => exact (notO p (app.inj el).1).elim
  | hit | name | abs => cases el
  | pair f g =>
    obtain ⟨rfl,rfl⟩ := app.inj el
    exact ⟨_,_,rfl,f,g⟩

theorem atMark (q : Ink i j S a (var a) v) :
    ∃ x, S x ∧ Red (closedIn x) v := by
  cases q with
  | hit h r => exact ⟨_,h,r⟩
  | name f => exact (f rfl).elim

theorem fronts (d : Ends e D) (ih : Ind c e i j a S D (V ·ₗ U)) (dn : D N)
    (l : View c k (var a) V) (r : View e k N W)
    (q : Ink i j S (some a) V W) : Got S D := by
  cases l with
  | visible p =>
    have hv : Rigid (var a) := by intro _ f; cases f; rfl
    cases hv.eq p
    cases q with
    | pair _ z =>
      cases r with
      | visible h =>
        cases z with
        | pair _ g =>
          obtain ⟨_,b,m⟩ := atMark g
          have u := Probes.subRed (plug N) m
          rw [closedSub,wA,cancel] at u
          exact ⟨_,b,N,dn,u.sound.trans h.sound.symm⟩
  | @pending b l =>
    cases q with
    | abs q =>
      cases r with
      | pending r =>
        have m := q.map closeName (by
          intro y s
          cases y with
          | none => exact nofun
          | some y =>
            cases y with
            | none => exact nofun
            | some h => exact fun p => s (congrArg some p))
        have lt : nodes (ren closeName b) < nodes (lam b ·ₗ U) := by
          simp only [nodesRen,nodes]; omega
        exact (ih _ lt).1 (.inr .first) (d _).1 (.cons dn .nil .name) l r m

theorem trees (d : Ends e D) (ih : Ind c e i j a S D Z) :
    Trees c e i j a S D Z := by
  intro k M R N U W h g t r s q
  obtain ⟨_,_,v,u,f,rfl,l,a1⟩ := stageCases r
  obtain ⟨_,_,_,_,b,rfl,jj,a2⟩ := stageCases s
  obtain ⟨q1,q2⟩ := fork l q
  obtain ⟨n,w⟩ := onRight d b g t
  rcases onLeft f h with rfl | z
  · exact fronts d ih n l jj q1
  · have lt : nodes u < nodes (v ·ₗ u) := by rw [nodes]; omega
    exact (ih _ lt).2 z w a1 a2 q2

#print axioms trees

theorem counterpart (live : Still S) (d : Ends e D)
    (l : Red (stage c (k+1) M U ·ₗ R) Z) (t : Tail e D k V)
    (r : Red V W) (q : Ink i j S (some a) Z W) :
    ∃ n v w, D n ∧ Tail e D (k+1) v ∧ Tail e D k w ∧
      Red (stage e (k+1) n v ·ₗ w) W := by
  obtain ⟨_,_,rfl,h,_⟩ := parts l
  obtain ⟨_,_,rfl,f,_⟩ := branch h q
  cases t with
  | name =>
    have u : Rigid (free : T (Option A)) := by intro _ b; cases b; rfl
    cases u.eq r
  | cons n t u => exact ⟨_,_,_,n,t,u,r⟩
  | nil =>
    rcases gCases r with ⟨_,_,_,g,b⟩ | b
    · obtain ⟨rfl,rfl⟩ := app.inj g
      obtain ⟨_,m,p⟩ := f.pulls live b
      obtain ⟨_,rfl,_⟩ := m.asLam live
      exact (noLam (h.trans p)).elim
    · exact ⟨_,_,_,(d _).2,.nil,.nil,b⟩

theorem trunks (live : Still S) (d : Ends e D) (ih : Ind c e i j a S D Z)
    (h : (M = var a ∨ Has c (var a) (k+1) U) ∨ Has c (var a) k R)
    (t : Tail e D k V) (l : Red (stage c (k+1) M U ·ₗ R) Z) (r : Red V W)
    (q : Ink i j S (some a) Z W) : Got S D := by
  obtain ⟨_,_,_,g,t,u,b⟩ := counterpart live d l t r q
  obtain ⟨v,w,rfl,p,y⟩ := parts l
  obtain ⟨_,_,rfl,o,s⟩ := branch p q
  obtain ⟨_,_,a1,f,r2⟩ := parts b
  obtain ⟨rfl,rfl⟩ := app.inj a1
  rcases h with z | z
  · have lt : nodes v < nodes (v ·ₗ w) := by rw [nodes]; omega
    exact (ih _ lt).1 z g t p f o
  · have lt : nodes w < nodes (v ·ₗ w) := by rw [nodes]; omega
    exact (ih _ lt).2 z u y r2 s

theorem forests (live : Still S) (d : Ends e D) (ih : Ind c e i j a S D Z) :
    Forests c e i j a S D Z := by
  intro k R U W h t l r q
  cases h with
  | first => exact trunks live d ih (.inl (.inl rfl)) t l r q
  | deep m => exact trunks live d ih (.inl (.inr m)) t l r q
  | later m => exact trunks live d ih (.inr m) t l r q

theorem see (live : Still S) (d : Ends e D) (Z : T (Option A)) :
    Trees c e i j a S D Z ∧ Forests c e i j a S D Z := by
  have ih : Ind c e i j a S D Z := by
    intro z lt
    exact see live d z
  exact ⟨trees d ih,forests live d ih⟩
termination_by nodes Z

theorem seeList (live : Still S) (d : Ends e D) (dn : D N)
    (l : Red (Shell.L c (var a)) u) (r : Red (Shell.L e N) v)
    (q : Ink i j S a u v) : Got S D := by
  obtain ⟨_,rfl,f⟩ := Shorten.binder l
  obtain ⟨_,rfl,g⟩ := Shorten.binder r
  cases q with
  | abs b => exact (see live d _).1 (.inl rfl) dn .nil f g b

#print axioms seeList

theorem closeList (e : Stages.Data) (y : Closed) :
    closedIn (Shell.L e y) = Shell.L e (closedIn y : T A) := by
  rw [← Shell.outL,← Shell.outL,closedIn,closedIn,BohmSeed.renAsSub,
      Put.outSub,← BohmSeed.renAsSub]

end Passage

/- Extracting a smaller edited reduct from an exposed field. -/

noncomputable def judge : Closed := Classical.choose TagA.classifier
theorem judgeOk : JointImages.Block.Exact TagA.onKey judge :=
  Classical.choose_spec TagA.classifier

open Injective (box boxCongr)

noncomputable section

def label (f z : T A) := closedIn judge ·ₗ box f z
def stamp (f z v : T A) := o ·ₗ label f z ·ₗ v
def core : T A := closedIn Gate.anchor
theorem coreSub (v : A → T B) : sub v (core : T A) = core := closedSub _ _
theorem coreRen (v : A → B) : ren v (core : T A) = core := by
  rw [BohmSeed.renAsSub,coreSub]
theorem own : (core : Closed) = Gate.anchor := closedSelf _
def pack (i : Bool) (x : T A) := stamp (key i) core x

theorem stampSub (s : A → T B) (f z v : T A) :
    sub s (stamp f z v) = stamp (sub s f) (sub s z) (sub s v) := by
  simp only [stamp,label,o,d,sub,closedSub,up,Injective.subBox]

theorem packSub (s : A → T B) (i : Bool) (t : T A) :
    sub s (pack i t) = pack i (sub s t) := by
  rw [pack,stampSub,coreSub]
  cases i <;> rfl

theorem packCongr {x y : T A} (i : Bool) (a : Beta x y) :
    Beta (pack i x) (pack i y) := .app .refl a

theorem sameMark (i : Bool) (z : Closed) :
    Beta (label (key i) z) (label (key i) core) := by
  rw [label,label,closedSelf]
  exact TagA.atKey judge judgeOk i z core

theorem otherMark (z : Closed) (neq : ¬ Beta z core) :
    ¬ Beta (label I z) (label I core) := by
  rw [label,label,closedSelf]
  exact TagA.off judge judgeOk z core neq

def field (j : Bool) (e : Stages.Data) (y : Closed) := o ·ₗ key j ·ₗ Shell.L e (pack j y)

variable {x y t q : Closed} {e : Stages.Data}

theorem headOnly (b y : Closed) (r : Red (o ·ₗ b ·ₗ y) t) :
    ∃ b' y', t = o ·ₗ b' ·ₗ y' ∧ Red b b' ∧ Red y y' := by
  generalize he : o ·ₗ b ·ₗ y = v at r
  induction r generalizing b y with
  | refl => exact ⟨_,_,he.symm,.refl,.refl⟩
  | step a _ ih =>
    cases he
    cases a with
    | app g h =>
      cases g with
      | app r s =>
        cases rigO r
        obtain ⟨_,_,h1,h2,h3⟩ := ih _ _ rfl
        exact ⟨_,_,h1,.step s h2,.step h h3⟩

theorem pos (u : T A) : 0 < nodes u := by cases u <;> simp [nodes]


theorem peelLast {a b x y : Closed} (e : Beta (o ·ₗ a ·ₗ x) (o ·ₗ b ·ₗ y)) :
    Beta x y := by
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨_,_,u,_,m⟩ := headOnly _ _ l
  obtain ⟨_,_,v,_,n⟩ := headOnly _ _ r
  rw [(app.inj (u.symm.trans v)).2] at m
  exact m.sound.trans n.sound.symm

theorem peelTag {a b x y : Closed} (e : Beta (o ·ₗ a ·ₗ x) (o ·ₗ b ·ₗ y)) :
    Beta a b := by
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨_,_,u,m,_⟩ := headOnly _ _ l
  obtain ⟨_,_,v,n,_⟩ := headOnly _ _ r
  rw [(app.inj (app.inj (u.symm.trans v)).1).2] at m
  exact m.sound.trans n.sound.symm

def Listed (j : Bool) (e : Stages.Data) (x : Closed) :=
  ∃ t, Stages.Listed e t ∧ Beta t (pack j x)

structure Back (j : Bool) (e : Stages.Data) (D : Closed → Prop) : Prop where
  stable : ∀ {x y}, Beta x y → D y → D x
  step : ∀ {x}, D x → ∃ y, D y ∧ Beta x (field j e y)
  prints : ∀ {x}, Listed j e x → D x

theorem peel {a b p y : Closed} (u : Edit i j (o ·ₗ b ·ₗ p) q)
    (r : Beta q (o ·ₗ a ·ₗ y)) : ∃ t, Edit i j p t ∧ Beta t y := by
  cases u with
  | app f s =>
    cases f with
    | key => exact ⟨_,s,peelLast r⟩
    | app k _ =>
      cases k.omegaEq
      exact ⟨_,s,peelLast r⟩

def Wide (x : Closed) := ∀ ⦃r⦄, Red x r → large r

def Mate (i j : Bool) (x : Closed) (bound : Nat) (v : Closed) : Prop :=
  ∃ r, Red x r ∧ Edit i j r v ∧ nodes r ≤ bound

theorem Edit.id (f : Edit i i u v) : u = v := by
  induction f with
  | key | var => rfl
  | app _ _ l r => rw [l,r]
  | lam _ b => rw [b]

theorem Ink.smallEq (b : Wide x) (q : Ink i i (Edit i i x) a u v)
    (k : nodes v ≤ 13) : u = v := by
  induction q with
  | key | name => rfl
  | hit h d =>
    cases h.id
    obtain ⟨_,r,rfl⟩ := unrename _ d
    rw [nodesRen] at k
    exact (Nat.not_lt_of_le k (b r)).elim
  | pair _ _ l r =>
    rw [nodes] at k
    rw [l (by omega),r (by omega)]
  | abs _ l =>
    rw [nodes] at k
    rw [l (by omega)]

theorem noInkOmega : Ink i j S a o o :=
  .pair (.abs (.pair (.name nofun) (.name nofun))) (.abs (.pair (.name nofun) (.name nofun)))

theorem noInkSel (k : Bool) : Ink i j S a (sel k) (sel k) := by
  cases k <;> exact .abs (.abs (.name nofun))

theorem Ink.cross {n : Nat} (b : Wide x) (q : Ink i i (Edit i i x) a u v)
    (k : nodes v ≤ n) (p : Edit i j v z) : Ink i j (Mate i j x n) a u z := by
  induction q with
  | key =>
    cases p with
    | key => exact .key
    | app f g =>
      rw [f.omegaEq,g.normalEq (by cases i <;> rfl)]
      unfold W26.key
      exact .pair (by exact noInkOmega) (noInkSel _)
  | hit h d =>
    cases h.id
    obtain ⟨_,r,rfl⟩ := unrename _ d
    rw [nodesRen] at k
    obtain ⟨_,m,rfl⟩ := p.closed
    exact .hit ⟨_,r,m,k⟩ .refl
  | name h => cases p; exact .name h
  | @pair A a u t w v l r ih jh =>
    generalize e : w ·ₗ v = a0 at p
    cases p with
    | key =>
      obtain ⟨a1,a2⟩ := app.inj e
      rw [a1] at l
      rw [a2] at r
      rw [l.smallEq b (by simp [o,d,nodes]),r.smallEq b (by cases i <;> simp [sel,nodes])]
      exact .key
    | app f g =>
      obtain ⟨rfl,rfl⟩ := app.inj e
      rw [nodes] at k
      exact .pair (ih (by omega) f) (jh (by omega) g)
    | var | lam => cases e
  | abs _ ih =>
    rw [nodes] at k
    cases p with
    | lam e => exact .abs (ih (by omega) e)

theorem seed (p : T A) {f : A → T A} {x : Closed} (h : f a = closedIn x)
    (g : ∀ b, b ≠ a → f b = var b) : Ink i i (Edit i i x) a p (sub f p) := by
  induction p with
  | var b =>
    by_cases q : b = a
    · subst b
      rw [sub,h]
      exact .hit (.refl _) .refl
    · rw [sub,g b q]
      exact .name q
  | app _ _ l r => exact .pair (l h g) (r h g)
  | lam _ l =>
    apply Ink.abs
    apply l
    · rw [up,h,Put.closedRen]
    intro b t
    cases b with
    | none => rfl
    | some b => rw [up,g b (fun e => t (congrArg some e))]; rfl

theorem oldPair {x p q y : Closed} {c : Stages.Data} (b : Wide x)
    (h : ∀ ⦃t⦄, ¬ Red x (lam t)) (l : Red (Shell.L c x) p) (f : Edit i j p q)
    (r : Beta q (Shell.L e y)) :
    ∃ t z t' : Closed, Red x t ∧ nodes t ≤ nodes p ∧ Edit i j t z ∧ Beta z t' ∧
      (t' = y ∨ Stages.Listed e t') := by
  have fk : Ink i i (Edit i i x) none (Shell.L c (var none : T (Option Empty)))
      (closedIn (Shell.L c x)) := by
    have d := seed (i := i) (x := x) (Shell.L c (var none : T (Option Empty)))
      (a := none) (f := fun _ => closedIn x) rfl (by
        intro a h; cases a with
        | none => exact (h rfl).elim
        | some a => cases a)
    rw [Passage.closeList,← Shell.outL,← Shell.outL]
    rw [← Shell.outL,Put.outSub] at d
    exact d
  obtain ⟨_,lit,lf⟩ := fk.pulls (Edit.mates h) (l.map (fun p => p.rename Empty.elim))
  have fv := lit.cross (n := nodes p) b (Nat.le_of_eq (nodesRen p _)) (f.ren _)
  have live : Still (Mate i j x (nodes p)) := by
    rintro z ⟨t,t1,t2,_⟩ y1 d
    exact Edit.mates (fun _ z => h (t1.trans z)) t2 d
  obtain ⟨_,u,w⟩ := churchRosser.mp r
  obtain ⟨_,g,m⟩ := fv.pulls live (u.map (fun p => p.rename Empty.elim))
  have a2 : Red (closedIn (Shell.L e y) : T (Option Empty)) _ :=
    w.map (fun p => p.rename Empty.elim)
  rw [Passage.closeList] at a2
  have d0 : Track.Ends e (fun t : T (Option Empty) => t = closedIn y ∨ Select.Literal e t) :=
    fun k => ⟨.inr ((Select.ends e k).1),.inr ((Select.ends e k).2)⟩
  obtain ⟨z,⟨t,tm,te,ts⟩,s,dt,bt⟩ := Passage.seeList live d0 (.inl rfl) (lf.trans m) a2 g
  have jt : ∃ t' : Closed, s = closedIn t' ∧ (t' = y ∨ Stages.Listed e t') := by
    rcases dt with rfl | tt
    · exact ⟨_,rfl,.inl rfl⟩
    · obtain ⟨_,u1,v1⟩ := Select.liftEnd tt
      exact ⟨_,v1,.inr u1⟩
  obtain ⟨t',rfl,jt⟩ := jt
  have dr := Demand.inst (plug y) bt
  rw [closedSub,closedSub,closedSelf,closedSelf] at dr
  exact ⟨t,_,_,tm,ts,te,dr,jt⟩

#print axioms oldPair

/- Weak head analysis of every reduct of the local recursive program. -/
def Safe (w : Closed) : Prop :=
  ∀ ⦃i j t⦄, Edit i j w t → Beta (t ·ₗ sel false) o

theorem Pending.top {k : Bool} (h : Pending k u) (a : Beta (w ·ₗ sel false) o) :
    ∃ t, Beta (u ·ₗ w) (o ·ₗ key k ·ₗ t) := by
  have f (g : T (Option A)) : ∃ t, Beta (shell k g ·ₗ w) (o ·ₗ key k ·ₗ t) := by
    have e : Beta (pin k w) (key k) := .app a .refl
    refine ⟨sub (plug w) g,Beta.trans Beta.root ?_⟩
    cases k <;> exact .app (.app .refl e) .refl
  cases h with
  | lit g => exact f g
  | call g x =>
    obtain ⟨t,b⟩ := f (sub (up (plug x)) g)
    refine ⟨t,(Beta.app Beta.root Beta.refl).trans ?_⟩
    cases k <;> exact b

theorem denied {m w : Closed} (ne : i ≠ j) (p : Pending i m) (h : Safe w)
    (a : Edit i j (m ·ₗ w) q) : ¬ Beta q (field j e y) := by
  intro t
  cases a with
  | key => cases p
  | app a g =>
    obtain ⟨_,r⟩ := (p.edit a).top (h g)
    obtain ⟨_,l,q⟩ := churchRosser.mp (r.symm.trans t)
    obtain ⟨_,d⟩ := splitHead i l
    obtain ⟨_,w⟩ := splitHead j q
    have f : (key i : Closed) = key j := (app.inj (app.inj (d.symm.trans w)).1).2
    exact ne (apart (A := Empty) (by rw [f]; exact .refl))

open WeakHead

def body (i : Bool) (c : Stages.Data) (s : Closed) : T (Option (Option Empty)) :=
  Shell.L c (pack i (var (some none) ·ₗ var (some none) ·ₗ (closedIn s ·ₗ var none)))

def part (i : Bool) (c : Stages.Data) (s : Closed) : Closed :=
  lam (shell i (body i c s))

def point (i : Bool) (c : Stages.Data) (s w : Closed) : Closed :=
  part i c s ·ₗ part i c s ·ₗ w

variable {c : Stages.Data} {s : Closed}

def loaded (i : Bool) (c : Stages.Data) (s : Closed) :=
  sub (up (plug (part i c s))) (body i c s)

theorem loadHead (i : Bool) (c : Stages.Data) (s w : Closed) :
    Head (point i c s w) (shell i (loaded i c s) ·ₗ w) := by
  cases i <;> exact .left .root

theorem subList (c : Stages.Data) (f : A → T B) (v : T A) :
    sub f (Shell.L c v) = Shell.L c (sub f v) := by
  rw [← Shell.outL,Put.outSub,Shell.outL]

theorem emit (i : Bool) (c : Stages.Data) (s w : Closed) :
    Head (shell i (loaded i c s) ·ₗ w)
      (o ·ₗ pin i w ·ₗ Shell.L c (pack i (point i c s (s ·ₗ w)))) := by
  have l : sub (plug w) (loaded i c s) = Shell.L c (pack i (point i c s (s ·ₗ w))) := by
    rw [loaded,body,subList,subList]
    simp only [point,sub,up,plug,packSub,closedSub,closedSelf,cancel]
  rw [← l]
  cases i <;> exact .root

theorem fieldAt (i : Bool) (c : Stages.Data) (s w : Closed) (r : Safe w) :
    Beta (point i c s w) (field i c (point i c s (s ·ₗ w))) := by
  apply (loadHead i c s w).par.sound.trans
  apply (emit i c s w).par.sound.trans
  exact .app (.app .refl (.app (r (Edit.refl (i := false) (j := false) _)) .refl)) .refl

theorem pendingPrefix {b : T (Option A)} (r : Red (shell i b) v) : ∃ d, v = shell i d := by
  obtain ⟨_,rfl,u1⟩ := Shorten.binder r
  have a : Rigid (o ·ₗ pin i (var none) : T (Option A)) :=
    AffineIterates.rigidPair rigO rfl (normalRigid (by cases i <;> rfl))
  clear r
  unfold cover at u1
  generalize he : o ·ₗ pin i (var none) ·ₗ b = z at u1
  induction u1 generalizing b with
  | refl => exact ⟨_,congrArg lam he.symm⟩
  | step t _ ih =>
    cases he
    cases t with
    | app f _ =>
      rw [a f] at ih
      exact ih rfl

theorem pendingShort (p : Pending i u) (w : T A) : 13 < nodes (u ·ₗ w) := by
  cases p <;> cases i <;>
    simp only [nodes,shell,cover,pin,o,d,sel,Bool.false_eq_true,↓reduceIte] <;> omega

theorem inspect {w v : Closed} (a : Red (point i c s w) v) :
    (∃ h t, v = h ·ₗ t ∧ Pending i h ∧ Red w t) ∨
    (∃ b p, v = o ·ₗ b ·ₗ p ∧ Red (pin i w) b ∧
      Red (Shell.L c (pack i (point i c s (s ·ₗ w)))) p) := by
  obtain ⟨_,p,g⟩ := WeakHead.factor a
  cases p with
  | refl =>
    cases g with
    | app h r =>
      cases h with
      | app m _ =>
        obtain ⟨_,rfl,t⟩ := Shorten.binder m.red
        obtain ⟨_,rfl⟩ := pendingPrefix t
        exact .inl ⟨_,_,rfl,.call _ _,r⟩
  | step h p =>
    cases h.det (loadHead i c s w)
    cases p with
    | refl =>
      cases g with
      | app t r =>
        obtain ⟨_,rfl⟩ := pendingPrefix t.red
        exact .inl ⟨_,_,rfl,.lit _,r⟩
    | step t p =>
      cases t.det (emit i c s w)
      exact .inr (headOnly _ _ (p.red.trans g.red))

#print axioms inspect
#print axioms fieldAt

theorem pointWide {w : Closed} : Wide (point i c s w) := by
  intro v r
  rcases inspect r with ⟨_,_,rfl,u1,_⟩ | ⟨b,t,rfl,_,_⟩
  · exact pendingShort u1 _
  · have a : 1 < nodes b := by
      cases b with
      | var a => cases a
      | app f g => have := pos g; rw [nodes]; omega
      | lam b => have := pos b; rw [nodes]; omega
    have := pos t
    simp only [large,nodes,o,d]
    omega

theorem pointZero {w : Closed} : ∀ ⦃b⦄, ¬ Red (point i c s w) (lam b) := by
  intro b r
  rcases inspect r with ⟨_,_,h,_⟩ | ⟨_,_,h,_⟩ <;> cases h

def Clean (w : Closed) := ∀ ⦃r⦄, Red w r → Safe r

def Guarded (s w : Closed) := ∀ n, Clean (Injective.it s n w)

theorem Guarded.next {w : Closed} (f : Guarded s w) : Guarded s (s ·ₗ w) := by
  intro n
  have g := f (1+n)
  rw [Injective.itAdd] at g
  exact g


theorem stampedWide {v : Closed} (h : Wide v) : Wide (pack i v) := by
  intro r p
  obtain ⟨_,_,rfl,_,a⟩ := headOnly _ _ p
  have t := h a
  unfold large at *
  rw [nodes]
  omega

theorem stampedZero {v : Closed} : ∀ ⦃b⦄, ¬ Red (pack i v) (lam b) := by
  intro b r
  obtain ⟨_,_,h,_,_⟩ := headOnly _ _ r
  cases h

theorem oneSlot {v z : Closed} {D : Closed → Prop} (d : Back j e D) (u : D v)
    (b : z = pack j v ∨ Stages.Listed e z)
    (k : ∀ ⦃t⦄, Stages.Listed e t → ∃ w, Beta t (pack j w)) :
    ∃ a, Beta z (pack j a) ∧ D a := by
  rcases b with rfl | l
  · exact ⟨v,.refl,u⟩
  obtain ⟨w,h⟩ := k l
  exact ⟨w,h,d.prints ⟨_,l,h⟩⟩

theorem guardedOrbit {D : Closed → Prop} {w v t : Closed}
    (ne : i ≠ j) (g : Back j e D) (hw : Guarded s w)
    (slots : ∀ ⦃z⦄, Stages.Listed e z → ∃ v, Beta z (pack j v))
    (r : Red (point i c s w) v) (q : Edit i j v t) (dt : D t) : False := by
  rcases inspect r with ⟨h,z,rfl,p,l⟩ | ⟨b,p,rfl,_,l⟩
  · obtain ⟨_,_,hx⟩ := g.step dt
    exact denied ne p (hw 0 l) q hx
  · obtain ⟨u,du,hx⟩ := g.step dt
    obtain ⟨m,a1,a2⟩ := peel q hx
    obtain ⟨w',z,t',tw,lg,q1,k,hs⟩ := oldPair (stampedWide pointWide) stampedZero l a1 a2
    obtain ⟨a,ma,da⟩ := oneSlot g du hs slots
    obtain ⟨u0,v0,rfl,_,rv⟩ := headOnly _ _ tw
    obtain ⟨v1,q2,p1⟩ := peel q1 (k.trans ma)
    have sz : nodes v0 < nodes (o ·ₗ b ·ₗ p) := by
      simp only [nodes] at lg ⊢
      omega
    exact guardedOrbit ne g hw.next slots rv q2 (g.stable p1 da)
termination_by nodes v

theorem noSupplier {D : Closed → Prop} {w : Closed}
    (ne : i ≠ j) (g : Back j e D) (hw : Guarded s w)
    (slots : ∀ ⦃z⦄, Stages.Listed e z → ∃ v, Beta z (pack j v))
    (hk : Beta (q ·ₗ key i) (point i c s w)) (hj : D (q ·ₗ key j)) : False := by
  obtain ⟨_,_,a,b,p⟩ := liftComparison q hk j
  exact guardedOrbit ne g hw slots a p (g.stable b.sound.symm hj)

def act (j : Bool) (e : Stages.Data) : Closed := lam (o ·ₗ key j ·ₗ Shell.L e (pack j (var none)))

theorem actStep (j : Bool) (e : Stages.Data) (x : Closed) :
    Beta (act j e ·ₗ x) (field j e x) := by
  apply Beta.trans Beta.root
  rw [sub,subList,packSub]
  cases j <;> exact .refl


def Printed (j : Bool) (e : Stages.Data) :=
  ∀ ⦃x⦄, Stages.Listed e x → ∃ z, Beta x (pack j z) ∧ Injective.Periodic (act j e) z

theorem returns (all : Printed j e) :
    Back j e (Injective.Periodic (act j e)) := by
  refine ⟨fun h r => Injective.periodicCongr .refl h.symm r,?_,?_⟩
  case refine_2 =>
    rintro z ⟨p,h,b⟩
    obtain ⟨y,e,w⟩ := all h
    exact Injective.periodicCongr .refl (peelLast (e.symm.trans b)) w
  rintro x ⟨k,d⟩
  refine ⟨Injective.it (act j e) k x,⟨k,?_⟩,d.symm.trans (actStep _ _ _)⟩
  rw [← Injective.itAdd,Nat.add_comm,Injective.itAdd]
  exact Injective.itCongr .refl _ d

theorem guardedExcludes {w : Closed}
    (ne : i ≠ j) (all : Printed j e)
    (hw : Guarded s w) (hk : Beta (q ·ₗ key i) (point i c s w)) :
    ¬ Injective.Periodic (act j e) (q ·ₗ key j) :=
  noSupplier ne (returns all) hw (by
    intro x h
    obtain ⟨y,t,_⟩ := all h
    exact ⟨_,t⟩) hk

#print axioms guardedExcludes

open Injective

structure Links (i j : Bool) (c e : Stages.Data) : Prop where
  diff : i ≠ j
  other : Printed j e
  joint : ∀ ⦃x⦄, Stages.Listed c x →
    ∃ U : Closed, Beta (pack i (U ·ₗ key i)) x ∧ Periodic (act j e) (U ·ₗ key j)

theorem noHit {w : Closed} (d : Links i j c e) (a : Guarded s w) (l : Select.Literal c x) :
    ¬ Beta (pack i (point i c s w)) x := by
  intro eq
  obtain ⟨_,m,h⟩ := Select.liftEnd l
  rw [closedSelf] at h
  cases h
  obtain ⟨_,p,t⟩ := d.joint m
  exact guardedExcludes d.diff d.other a (peelLast (p.trans eq.symm)) t

theorem Pending.notField {a b : Closed} (h : Pending i a) : a ≠ o ·ₗ b := by
  intro eq
  cases h <;> cases eq

theorem coincide {w v r : Closed} (d : Links i j c e)
    (a : Guarded s w) (b : Guarded s v)
    (l : Red (point i c s w) r) (g : Red (point i c s v) r) :
    ∃ n, Beta (it s n w) (it s n v) := by
  rcases inspect l with ⟨_,_,rfl,u1,u2⟩ | ⟨m,p,rfl,_,lp⟩
  · rcases inspect g with ⟨_,_,h,_,w2⟩ | ⟨_,_,h,_⟩
    · obtain ⟨rfl,rfl⟩ := app.inj h
      exact ⟨0,u2.sound.trans w2.sound.symm⟩
    · exact (u1.notField (app.inj h).1).elim
  · rcases inspect g with ⟨_,_,h,t1,_⟩ | ⟨_,_,h,_,rp⟩
    · exact (t1.notField (app.inj h).1.symm).elim
    obtain ⟨_,rfl⟩ := app.inj h
    have d0 : Track.Ends c
        (fun t => t = pack i (point i c s (s ·ₗ v)) ∨ Select.Literal c t) :=
      fun k => ⟨.inr ((Select.ends c k).1),.inr ((Select.ends c k).2)⟩
    obtain ⟨_,z,r0,r1,r2,sz⟩ :=
      Select.look d0 .atHead (.step (.inl rfl) .nil) lp rp
    rcases r0 with rfl | q
    · have hlt : nodes z < nodes (o ·ₗ m ·ₗ p) := by simp only [nodes]; omega
      obtain ⟨_,y,rfl,_,a0⟩ := headOnly _ _ r1
      obtain ⟨_,_,u,_,b0⟩ := headOnly _ _ r2
      rw [← (app.inj u).2] at b0
      have hy : nodes y < nodes (o ·ₗ m ·ₗ p) := by
        simp only [nodes] at hlt ⊢
        omega
      obtain ⟨n,f⟩ := coincide d a.next b.next a0 b0
      refine ⟨1+n,?_⟩
      rw [itAdd,itAdd]
      exact f
    · exact (noHit d a.next q (r1.sound.trans r2.sound.symm)).elim
termination_by nodes r

theorem Guarded.now {w : Closed} (a : Guarded s w) : Safe w := a 0 .refl

theorem Guarded.later {w : Closed} (a : Guarded s w) (n : Nat) :
    Guarded s (it s n w) := by
  intro k
  rw [← itAdd]
  exact a _

theorem stepPoint (i : Bool) (c : Stages.Data) {w : Closed} (a : Guarded s w) :
    Beta (point i c s w) (act i c ·ₗ point i c s (s ·ₗ w)) :=
  (fieldAt _ _ _ _ a.now).trans (actStep _ _ _).symm

theorem atTime (i : Bool) (c : Stages.Data) {w : Closed} (a : Guarded s w) (n : Nat) :
    Beta (point i c s w) (it (act i c) n (point i c s (it s n w))) := by
  induction n generalizing w with
  | zero => exact .refl
  | succ n ih =>
    rw [Nat.add_comm n 1,itAdd s]
    change Beta _ (it (act i c) (1+n) (point i c s (it s n (s ·ₗ w))))
    rw [Nat.add_comm]
    exact (stepPoint _ _ a).trans (.app .refl (ih a.next))

theorem exactOrbit {w v : Closed} (d : Links i j c e) (a : Guarded s w) (b : Guarded s v) :
    Beta (point i c s w) (point i c s v) ↔ ∃ n, Beta (it s n w) (it s n v) := by
  constructor
  · intro h
    obtain ⟨_,u,f⟩ := churchRosser.mp h
    exact coincide d a b u f
  · rintro ⟨n,f⟩
    exact (atTime i c a n).trans
      ((itCongr .refl n (.app .refl f)).trans (atTime i c b n).symm)

#print axioms exactOrbit

/- Embed any closed transition by hiding its state behind the second projection. -/
def cargo (x : Closed) := box o x

theorem cargoRed {r : Closed} (d : Red (cargo x) r) :
    ∃ t, r = lam (var none ·ₗ o ·ₗ t) := by
  obtain ⟨_,rfl,u1⟩ := Shorten.binder d
  clear d
  have f : Rigid (var none ·ₗ o : T (Option Empty)) :=
    AffineIterates.rigidPair (normalRigid rfl) rfl rigO
  change Red (var none ·ₗ o ·ₗ ren some x) _ at u1
  generalize he : (var none ·ₗ o ·ₗ ren some x) = z at u1
  generalize eq : ren some x = p at he
  clear eq
  induction u1 generalizing p with
  | refl => exact ⟨_,congrArg lam he.symm⟩
  | step t _ ih =>
    cases he
    cases t with
    | app k _ =>
      rw [f k] at ih
      exact ih _ rfl

theorem cargoClean (d : Beta t (cargo x)) : Clean t := by
  intro r p i j z e
  obtain ⟨_,left,right⟩ := churchRosser.mp (p.sound.symm.trans d)
  obtain ⟨_,rfl⟩ := cargoRed right
  obtain ⟨_,b,d1⟩ := e.red left
  cases b with
  | lam k =>
    cases k with
    | app l _ =>
      cases l with
      | app a b =>
        cases a
        rw [b.omegaEq] at d1
        apply (Beta.app d1.sound Beta.refl).trans
        apply Beta.trans Beta.root
        apply Beta.trans (Beta.app Beta.root .refl)
        exact .root

def drive (s : Closed) : Closed :=
  lam (box o (ren some s ·ₗ (var none ·ₗ ren some (const I))))

theorem driveStep (s x : Closed) :
    Beta (drive s ·ₗ cargo x) (cargo (s ·ₗ x)) := by
  apply Beta.trans Beta.root
  rw [subBox,sub,sub,cancel,cancel]
  exact boxCongr .refl (.app .refl (sndBox _ _))

theorem driveAt (s x : Closed) (n : Nat) :
    Beta (it (drive s) n (cargo x)) (cargo (it s n x)) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    exact (Beta.app .refl ih).trans (driveStep _ _)

theorem cargoGuard (s x : Closed) : Guarded (drive s) (cargo x) :=
  fun n => cargoClean (driveAt _ _ n)

def image (i : Bool) (c : Stages.Data) (s x : Closed) : Closed :=
  point i c (drive s) (cargo x)

theorem barrier (ne : i ≠ j) (rg : Printed j e)
    (hk : Beta (q ·ₗ key i) (image i c s x)) : ¬ Periodic (act j e) (q ·ₗ key j) :=
  guardedExcludes ne rg (cargoGuard _ _) hk

theorem orbitLaw (i : Bool) (c : Stages.Data) (s x : Closed) (n : Nat) :
    Beta (image i c s x) (it (act i c) n (image i c s (it s n x))) :=
  (atTime i c (cargoGuard _ _) n).trans (itCongr .refl _ (.app .refl (driveAt _ _ _)))

theorem orbitExact (d : Links i j c e) (s x y : Closed) :
    Beta (image i c s x) (image i c s y) ↔ ∃ n, Beta (it s n x) (it s n y) := by
  rw [image,image,exactOrbit d (cargoGuard _ _) (cargoGuard _ _)]
  constructor
  · rintro ⟨n,f⟩
    exact ⟨n,(project ((driveAt _ _ _).symm.trans (f.trans (driveAt _ _ _)))).2⟩
  · rintro ⟨n,f⟩
    exact ⟨n,(driveAt _ _ _).trans ((boxCongr .refl f).trans (driveAt _ _ _).symm)⟩

theorem imageCongr {x y : Closed} (k : Beta x y) :
    Beta (image i c s x) (image i c s y) := .app .refl (boxCongr .refl k)

theorem identityDrive (n : Nat) (x : Closed) : Beta (it ident n x) x := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact (Beta.app .refl ih).trans .root

theorem imageId (i : Bool) (c : Stages.Data) (x : Closed) :
    Fixed (act i c) (image i c ident x) :=
  (Beta.app .refl (imageCongr (identityDrive 1 x).symm)).trans (orbitLaw i c ident x 1).symm

theorem imageIdReflect (d : Links i j c e)
    (u : Beta (image i c ident x) (image i c ident y)) : Beta x y := by
  obtain ⟨n,m⟩ := (orbitExact d _ _ _).mp u
  exact (identityDrive _ _).symm.trans (m.trans (identityDrive _ _))

theorem infiniteLocal (d : Links i j c e) : Infinite (act i c) :=
  ⟨fun n => image i c ident (witness n),fun _ => imageId _ _ _,
    fun _ _ h => witnessDistinct _ _ (imageIdReflect d h)⟩

#print axioms barrier
#print axioms orbitExact
#print axioms infiniteLocal

/- The graph of programs returning at both closed probes. -/
def Joint (C : Bool → Stages.Data) (U : Closed) : Prop :=
  ∀ i, Periodic (act i (C i)) (U ·ₗ key i)

structure Installed (C : Bool → Stages.Data) (H : Closed) (P : Nat → Closed) : Prop where
  eval : ∀ U i, Beta (H ·ₗ U ·ₗ key i) (act i (C i) ·ₗ (U ·ₗ key i))
  good : ∀ k, Joint C (P k)
  covers : ∀ U, Joint C U → ∃ k, Beta (P k) U
  raw : ∀ i k, Beta (Stages.entry (C i) k) (pack i (P k ·ₗ key i)) ∧
                   Beta (Stages.twice (C i) k) (pack i (FrontierResearch.point H ·ₗ key i))
  link : ∀ k, Beta (H ·ₗ P k) (H ·ₗ FrontierResearch.point H)

namespace Installed

variable {C : Bool → Stages.Data} {H U : Closed} {P : Nat → Closed}
    (l : Installed C H P)

include l

theorem atKey (U : Closed) (i : Bool) (n : Nat) :
    Beta (it H n U ·ₗ key i) (it (act i (C i)) n (U ·ₗ key i)) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact (l.eval _ _).trans (.app .refl ih)

theorem supplies (t : Periodic H U) : Joint C U := by
  intro i
  obtain ⟨k,g⟩ := t
  exact ⟨k,(l.atKey _ i (k+1)).symm.trans (.app g .refl)⟩

theorem base : Joint C (FrontierResearch.point H) := l.supplies ⟨0,pointFixed H⟩

theorem sameNext (t : Joint C U) : Beta (H ·ₗ U) (H ·ₗ FrontierResearch.point H) := by
  obtain ⟨_,g⟩ := l.covers _ t
  exact (Beta.app .refl g.symm).trans (l.link _)

theorem one (t : Periodic H U) : Beta U (FrontierResearch.point H) :=
  cancelPeriodic t ⟨0,pointFixed H⟩ (l.sameNext (l.supplies t))

theorem sameTuple (t : Joint C U) (i : Bool) :
    Beta (U ·ₗ key i) (FrontierResearch.point H ·ₗ key i) :=
  cancelPeriodic (t i) (l.base i) ((l.eval _ _).symm.trans
    ((Beta.app (l.sameNext t) .refl).trans (l.eval _ _)))

theorem supplied {i : Bool} (k : Stages.Listed (C i) x) :
    ∃ U, Beta (pack i (U ·ₗ key i)) x ∧ Joint C U := by
  obtain ⟨p,h|h⟩ := k
  · exact ⟨_,(h.trans (l.raw _ _).1).symm,l.good p⟩
  · exact ⟨_,(h.trans (l.raw _ _).2).symm,l.base⟩

theorem links {i j : Bool} (d : i ≠ j) : Links i j (C i) (C j) := by
  refine ⟨d,?_,?_⟩
  · intro x h
    obtain ⟨_,t,u⟩ := l.supplied h
    exact ⟨_,t.symm,u _⟩
  · intro x h
    obtain ⟨_,t,u⟩ := l.supplied h
    exact ⟨_,t,u _⟩

theorem uniqueH : Unique H :=
  ⟨_,pointFixed H,fun _ h => l.one ⟨0,h⟩⟩

theorem localInfinite (i : Bool) : Infinite (act i (C i)) :=
  infiniteLocal (l.links (j := !i) (by cases i <;> decide))

theorem injection (i : Bool) (b : Beta (act i (C i) ·ₗ x) (act i (C i) ·ₗ y)) :
    Beta x y := by
  have pair (k : Nat) : Beta (Stages.entry (C i) k) (Stages.twice (C i) k) :=
    (l.raw _ k).1.trans ((packCongr i (l.sameTuple (l.good k) i)).trans (l.raw _ k).2.symm)
  obtain ⟨_,f,g⟩ := churchRosser.mp ((actStep _ _ _).symm.trans (b.trans (actStep _ _ _)))
  obtain ⟨_,_,a,_,m⟩ := headOnly _ _ f
  obtain ⟨_,_,v,_,n⟩ := headOnly _ _ g
  rw [(app.inj (a.symm.trans v)).2] at m
  have q (z : Closed) : Beta (Stages.classifier (C i) ·ₗ z) (Shell.L (C i) z) := by
    have d := Put.supply (lam (Stages.body (C i))) z
    rw [closedSelf,Shell.outL] at d
    exact d.sound
  apply peelLast (a := label (key i) core) (b := label (key i) core)
  exact (FrontierResearch.Links.injectiveIff _).2 pair _ _
    ((q _).trans (m.sound.trans (n.sound.symm.trans (q _).symm)))

theorem itInj (i : Bool) (n : Nat)
    (a : Beta (it (act i (C i)) n x) (it (act i (C i)) n y)) :
    Beta x y := by
  induction n with
  | zero => exact a
  | succ n ih => exact ih (l.injection i a)

theorem returnsExactly (i : Bool) (s x : Closed) (m : Nat) :
    Beta (it (act i (C i)) m (image i (C i) s x)) (image i (C i) s x) ↔
      ∃ n, Beta (it s n x) (it s (m+n) x) := by
  have d := l.links (i := i) (j := !i) (by cases i <;> decide)
  have f := orbitLaw i (C i) s x m
  constructor
  · intro a
    obtain ⟨n,h⟩ := (orbitExact d s x (it s m x)).mp (l.itInj i m (a.trans f))
    exact ⟨n,by rw [itAdd s m]; exact h⟩
  · rintro ⟨n,h⟩
    rw [itAdd s m] at h
    exact (itCongr .refl m ((orbitExact d s x _).mpr ⟨n,h⟩)).trans f.symm

#print axioms uniqueH
#print axioms one
#print axioms localInfinite
#print axioms injection
#print axioms returnsExactly
end Installed

/- The free printer parameter and the literal realization of one link. -/
namespace Loom
open Stages (auxA auxB a3 b2 fixF fixG pathF pathG pathA pathB)
variable {E B1 D T0 m n : T A}

def front (E s : T A) := auxA (var none) (Stages.w E) (Stages.w s)
def back (E s d : T A) := auxB (var none) (Stages.w E) (Stages.w s) (Stages.w d)
def halfG (E s d : T A) := fixG (front E s) (back E s d)
def halfF (E s d : T A) := fixF (front E s) (halfG E s d)
def tail (E s d t : T A) := halfG E s d ·ₗ Stages.w t
def slot (E s d t u : T A) := halfF E s d ·ₗ Stages.w t ·ₗ (var none ·ₗ Stages.w u)
def item (E s d t u : T A) := slot E s d t u ·ₗ tail E s d t
def row (E s d t u : T A) := lam (item E s d t u)

theorem subRow (E s d t u : T A) (f : A → T B) :
    sub f (row E s d t u) = row (sub f E) (sub f s) (sub f d) (sub f t) (sub f u) := by
  simp only [row,item,slot,tail,halfF,halfG,front,back,auxA,auxB,Shell.fixFSub,Shell.fixGSub,
    Stages.a3Sub,Stages.b2Sub,Stages.w,sub,BohmSeed.shift,up,ren]

theorem closedRow (c : Stages.Data) (y : Closed) :
    row c.e c.s c.d c.t y = Shell.L c y := by
  unfold Shell.L Stage.item Stage.stage Stage.op Stage.fAt Stage.gAt Stage.F
    Stage.G Stage.fstAux Stage.sndAux Stage.index
  have t (x : Closed) : (Stage.liftClosed x : Closed) = x := closedSelf x
  simp only [t]
  rfl

theorem frontStep (E s d t u : T A) :
    Beta (item E s d t u) (slot E s d t (E ·ₗ t) ·ₗ (item E s d (s ·ₗ t) u ·ₗ tail E s d t)) := by
  have a := (Beta.app (pathF (front E s) (halfG E s d)).red.sound (Beta.refl (m := Stages.w t))).trans
    (pathA (var none) (Stages.w E) (Stages.w s) (halfF E s d) (halfG E s d) (Stages.w t)).red.sound
  apply (Beta.app (Beta.app a .refl) .refl).trans
  apply (Beta.app Beta.root .refl).trans
  simp only [Stages.w,sub,up,plug,BohmSeed.shift,cancel]
  apply Beta.trans Beta.root
  simp only [sub,plug,cancel]
  exact .refl

theorem backStep (E s d t : T A) :
    Beta (tail E s d t) (item E s d (s ·ₗ t) (E ·ₗ (d ·ₗ t)) ·ₗ tail E s d t) := by
  have a := (pathG (front E s) (back E s d)).red.sound.trans
    (pathB (var none) (Stages.w E) (Stages.w s) (Stages.w d) (halfF E s d) (halfG E s d)).red.sound
  apply (Beta.app a .refl).trans
  apply Beta.trans Beta.root
  simp only [Stages.w,sub,plug,cancel]
  exact .refl

def count (s t : T A) : Nat → T A
  | 0 => t
  | k+1 => s ·ₗ count s t k

theorem trace (E s d t : T A) (k : Nat)
    (u : Beta (item E s d (count s t k) m) (item E s d (count s t k) n)) :
    Beta (item E s d t m) (item E s d t n) := by
  induction k with
  | zero => exact u
  | succ k ih =>
    apply ih
    exact (frontStep _ _ _ _ _).trans
      ((Beta.app .refl (.app u .refl)).trans (frontStep _ _ _ _ _).symm)

theorem pairPrint (E s d t : T A) (k : Nat) :
    Beta (row E s d t (E ·ₗ count s t k)) (row E s d t (E ·ₗ (d ·ₗ count s t k))) :=
  .lam (trace E s d t k
    ((Beta.app .refl (backStep _ _ _ _)).trans (frontStep _ _ _ _ _).symm))

theorem rowCongr (E s d t : T A) (u : Beta m n) :
    Beta (row E s d t m) (row E s d t n) :=
  .lam (.app (.app .refl (.app .refl (weaken u some))) .refl)

#print axioms pairPrint
end Loom

namespace Loom
def reader (E : Closed) (f : T A) := lam (stamp (ren some f) core (closedIn E ·ₗ var none ·ₗ ren some f))

def atData (c : Stages.Data) (i : Bool) : Stages.Data :=
  { c with e := reader c.e (key i) }

def stencil (c : Stages.Data) (f v : T A) :=
  o ·ₗ f ·ₗ row (reader c.e f) (closedIn c.s) (closedIn c.d) (closedIn c.t) (stamp f core v)

def form (c : Stages.Data) (u : T A) :=
  lam (stencil c (var none) (ren some u ·ₗ var none))

def high (c : Stages.Data) : Closed := lam (form c (var none))

theorem use (c : Stages.Data) (u : T A) (f : A → T B) :
    sub f (form c u) = form c (sub f u) := by
  simp only [form,stencil,reader,o,d,sub,stampSub,subRow,coreSub,BohmSeed.shift,up,closedSub,ren]

theorem supply (c : Stages.Data) (U : Closed) :
    Beta (high c ·ₗ U) (form c U) := by
  apply Beta.trans Beta.root
  rw [use]
  exact .refl

theorem atKey (c : Stages.Data) (U : Closed) (i : Bool) :
    Beta (high c ·ₗ U ·ₗ key i) (act i (atData c i) ·ₗ (U ·ₗ key i)) := by
  apply (Beta.app (supply c U) .refl).trans
  apply Beta.trans Beta.root
  apply Beta.trans _ (actStep i (atData c i) _).symm
  have g : sub (plug (key i : Closed)) (reader c.e (var none)) =
      (atData c i).e := by
    simp only [atData,reader,sub,stampSub,closedSub,up,BohmSeed.shift,plug,coreSub]
  simp only [stencil,sub,subRow,g,stampSub,closedSub,closedSelf,cancel,plug,field,o,d,coreSub,up]
  have z := closedRow (atData c i) (pack i (U ·ₗ key i))
  apply Beta.app .refl
  rw [← z]
  exact .refl

theorem read (q z : Closed) (f : T A) :
    Beta (reader q f ·ₗ closedIn z) (stamp f core (closedIn (q ·ₗ z) ·ₗ f)) := by
  apply Beta.trans Beta.root
  simp only [stampSub,sub,closedSub,cancel,coreSub]
  exact .refl

theorem number (c : Stages.Data) (k : Nat) :
    count (closedIn c.s) (closedIn c.t) k = (closedIn (Stages.index c k) : T A) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [count,ih]; rfl

theorem raise (c : Stages.Data) (X Y : Closed) (k : Nat)
    (l : Beta (Stages.entry c k) X) (r : Beta (Stages.twice c k) Y) :
    Beta (high c ·ₗ X) (high c ·ₗ Y) := by
  apply (supply c X).trans
  apply Beta.trans _ (supply c Y).symm
  apply Beta.lam
  apply Beta.app .refl
  let f : T (Option Empty) := var none
  have t := pairPrint (reader c.e f) (closedIn c.s) (closedIn c.d) (closedIn c.t) k
  rw [number] at t
  have p := (read c.e (Stages.index c k) f).trans (Beta.app .refl (Beta.app (weaken l Empty.elim) .refl))
  have q := (read c.e (c.d ·ₗ Stages.index c k) f).trans (Beta.app .refl (Beta.app (weaken r Empty.elim) .refl))
  have closedWeaken (u : Closed) : (closedIn u : T (Option Empty)) = ren some u := by
    have e : (Empty.elim : Empty → Option Empty) = some := by funext a; cases a
    rw [closedIn,e]
  change Beta _ (stamp f core (closedIn X ·ₗ f)) at p
  change Beta _ (stamp f core (closedIn Y ·ₗ f)) at q
  rw [closedWeaken X] at p
  rw [closedWeaken Y] at q
  exact (rowCongr _ _ _ _ p.symm).trans (t.trans (rowCongr _ _ _ _ q))

theorem index (c : Stages.Data) (i : Bool) (k : Nat) :
    Stages.index (atData c i) k = Stages.index c k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Stages.index,ih]; rfl

theorem spec (c : Stages.Data) (X Y : Closed) (k : Nat) (i : Bool)
    (l : Beta (Stages.entry c k) X) (r : Beta (Stages.twice c k) Y) :
    Beta (Stages.entry (atData c i) k) (pack i (X ·ₗ key i)) ∧
    Beta (Stages.twice (atData c i) k) (pack i (Y ·ₗ key i)) := by
  have a := read c.e (Stages.index c k) (key i : Closed)
  have b := read c.e (c.d ·ₗ Stages.index c k) (key i : Closed)
  rw [closedSelf,closedSelf] at a b
  rw [Stages.entry,index,Stages.twice,index]
  exact ⟨a.trans (.app .refl (.app l .refl)),b.trans (.app .refl (.app r .refl))⟩

structure Table (c : Stages.Data) (P : Nat → Closed) : Prop where
  good : ∀ k, Joint (atData c) (P k)
  covers : ∀ U, Joint (atData c) U → ∃ k, Beta (P k) U
  even : ∀ k, Beta (Stages.entry c k) (P k)
  odd : ∀ k, Beta (Stages.twice c k) (FrontierResearch.point (high c))

theorem installed {P : Nat → Closed} (tb : Table c P) :
    Installed (atData c) (high c) P :=
  ⟨atKey c,tb.good,tb.covers,fun i k => spec _ _ _ k i (tb.even k) (tb.odd k),
    fun k => raise _ _ _ k (tb.even k) (tb.odd k)⟩

#print axioms installed
end Loom

namespace Loom
open BohmSeed (renAsSub)

def num (k : Nat) : Closed := lam (lam (it (var (some none)) k (var none)))
def succ : Closed :=
  lam (lam (lam (var (some none) ·ₗ
    (var (some (some none)) ·ₗ var (some none) ·ₗ var none))))

theorem renIter (r : A → B) (k : Nat) (m n : T A) :
    ren r (it m k n) = it (ren r m) k (ren r n) := by
  simp only [renAsSub,itSub]

theorem numeral (k : Nat) (m n : T A) :
    Beta (closedIn (num k) ·ₗ m ·ₗ n) (it m k n) := by
  simp only [closedIn,num,ren,renIter,Option.map]
  apply Beta.trans (Beta.app Beta.root .refl)
  simp only [sub,itSub,up,plug]
  apply Beta.trans Beta.root
  rw [itSub,cancel]; exact .refl

theorem advance (k : Nat) : Beta (succ ·ₗ num k) (num (k+1)) := by
  apply Beta.trans Beta.root
  simp only [sub,up,plug]
  apply Beta.lam
  apply Beta.lam
  refine Beta.app .refl ?_
  have h : ren some (ren some (num k)) =
      (closedIn (num k) : T (Option (Option Empty))) := by
    rw [renRen]
    unfold closedIn
    congr 1
    funext a
    cases a
  rw [h]
  exact numeral _ _ _

def raw (E : Closed) : Stages.Data :=
  ⟨E,succ,FrontierResearch.const (num 0),num 0⟩

theorem address (E : Closed) (k : Nat) :
    Beta (Stages.index (raw E) k) (num k) := by
  induction k with
  | zero => exact .refl
  | succ k ih => exact (Beta.app .refl ih).trans (advance _)

abbrev memory (E : Closed) := FrontierResearch.point (high (raw E))
abbrev rows (E : Closed) := atData (raw E)

def Check (E U : Closed) (i : Bool) (k : Nat) :=
  Beta (it (act i (rows E i)) (k+1) (U ·ₗ key i)) (U ·ₗ key i)

structure Program (E : Closed) (P : Nat → Closed) : Prop where
  computes : ∀ k, Beta (E ·ₗ num k) (P k)
  first : P 0 = memory E
  accepts : ∀ k, P k = memory E ∨
    ∃ r t, Check E (P k) false r ∧ Check E (P k) true t
  includes : ∀ U r t, Check E U false r → Check E U true t → ∃ k, Beta (P k) U

theorem build {E : Closed} {P : Nat → Closed} (a : Program E P) : Table (raw E) P := by
  constructor
  · intro k i
    rcases a.accepts k with h | ⟨r,t,l,d⟩
    · rw [h]
      exact ⟨0,(atKey (raw E) (memory E) i).symm.trans (.app (pointFixed _) .refl)⟩
    · cases i
      · exact ⟨_,l⟩
      · exact ⟨_,d⟩
  · intro U u
    obtain ⟨r,p⟩ := u false
    obtain ⟨t,q⟩ := u true
    exact a.includes U r t p q
  · intro k
    exact (Beta.app .refl (address E k)).trans (a.computes k)
  · intro k
    have q := a.computes 0
    rw [a.first] at q
    exact (Beta.app .refl (constApply (num 0) _)).trans q

theorem existsReader {E : Closed} {P : Nat → Closed} (a : Program E P) :
    Installed (rows E) (high (raw E)) P := installed (build a)

def code (i : Bool) (c : Stages.Data) (s : Closed) : Closed :=
  lam (ren some (part i c (drive s) ·ₗ part i c (drive s)) ·ₗ box o (var none))

theorem codeImage (i : Bool) (c : Stages.Data) (s x : Closed) :
    Beta (code i c s ·ₗ x) (image i c s x) := by
  apply Beta.trans Beta.root
  rw [sub,subBox,cancel]
  exact .refl

theorem localMap {E : Closed} {P : Nat → Closed} (a : Program E P) (i : Bool) :
    ∃ f : Closed, (∀ x, Fixed (act i (rows E i)) (f ·ₗ x)) ∧
      (∀ x y, Beta (f ·ₗ x) (f ·ₗ y) → Beta x y) ∧
      (∀ x U, Beta (U ·ₗ key i) (f ·ₗ x) →
        ¬ Periodic (act (!i) (rows E (!i))) (U ·ₗ key (!i))) := by
  have t := (existsReader a).links (i := i) (j := !i) (by cases i <;> decide)
  refine ⟨code i (rows E i) ident,?_,?_,?_⟩
  · intro x
    have h := codeImage i (rows E i) ident x
    exact (Beta.app .refl h).trans ((imageId _ _ _).trans h.symm)
  · intro x y g
    exact imageIdReflect t ((codeImage _ _ _ _).symm.trans (g.trans (codeImage _ _ _ _)))
  · intro x U h
    exact barrier t.diff t.other (h.trans (codeImage _ _ _ _))

theorem mainResult {E : Closed} {P : Nat → Closed} (a : Program E P) :
    Unique (high (raw E)) ∧ (∀ U, Periodic (high (raw E)) U → Beta U (memory E)) ∧
    (∀ U, Joint (rows E) U → ∀ i, Beta (U ·ₗ key i) (memory E ·ₗ key i)) ∧
    (∀ i, Infinite (act i (rows E i))) ∧
    (∀ i x y, Beta (act i (rows E i) ·ₗ x) (act i (rows E i) ·ₗ y) → Beta x y) :=
  let v := existsReader a
  ⟨v.uniqueH,fun _ h => v.one h,fun _ h => v.sameTuple h,v.localInfinite,fun i _ _ => v.injection i⟩

#print axioms existsReader
#print axioms localMap
#print axioms mainResult
end Loom

/- One opposite turn on a cycle of packets from PeriodAmplification. -/
namespace Rotor
open PeriodAmplification.Packets (stream prev distinguish undo inRange)

def step : Closed := lam (var none ·ₗ ren some (const I))
def place (n : Nat) (x : Closed) (r : Nat) := stream ident ident n x r

theorem shift (n : Nat) (x : Closed) (r : Nat) :
    Beta (step ·ₗ place n x r) (place n x (prev n r)) := by
  apply Beta.trans Beta.root
  rw [sub,cancel]
  exact PeriodAmplification.Packets.tail _ _ _ _ _

def cell (i : Bool) (c : Stages.Data) (n : Nat) (x : Closed) (r : Nat) :=
  image i c step (place n x r)

theorem back (i : Bool) (c : Stages.Data) (n : Nat) (x : Closed) (r : Nat) :
    Beta (act i c ·ₗ cell i c n x (prev n r)) (cell i c n x r) :=
  (Beta.app .refl (imageCongr (shift _ _ _).symm)).trans
    (orbitLaw i c step (place n x r) 1).symm

theorem advance (i : Bool) (c : Stages.Data) (n : Nat) (x : Closed) (r : Nat) :
    Beta (it (act i c) r (cell i c n x 0)) (cell i c n x r) := by
  induction r with
  | zero => exact .refl
  | succ r ih => exact (Beta.app .refl ih).trans (back i c n x (r+1))

theorem closure (i : Bool) (c : Stages.Data) (n : Nat) (x : Closed) :
    Beta (it (act i c) (n+1) (cell i c n x 0)) (cell i c n x 0) :=
  (Beta.app .refl (advance i c n x n)).trans (back i c n x 0)

theorem rewind {n r t : Nat} (a : r ≤ n) (b : t ≤ n) (k : Nat)
    (h : Beta (it step k (place n x r)) (it step k (place n y t))) :
    r = t ∧ Beta x y := by
  induction k generalizing r t with
  | zero => exact distinguish h
  | succ k ih =>
    rw [Nat.add_comm k 1,itAdd,itAdd] at h
    obtain ⟨l,m⟩ := ih (inRange n a) (inRange n b)
      ((itCongr .refl k (shift n x r).symm).trans (h.trans (itCongr .refl k (shift n y t))))
    exact ⟨undo a b l,m⟩

theorem separate (d : Links i j c e) {n r t : Nat} (a : r ≤ n) (b : t ≤ n)
    (h : Beta (it (act i c) r (cell i c n x 0)) (it (act i c) t (cell i c n y 0))) :
    r = t ∧ Beta x y := by
  have v := (advance _ _ _ _ _).symm.trans (h.trans (advance _ _ _ _ _))
  obtain ⟨_,u⟩ := (orbitExact d _ _ _).mp v
  exact rewind a b _ u

theorem allPeriods (d : Links i j c e) (n : Nat) :
    ∃ B : Nat → Closed,
      (∀ k, Beta (it (act i c) (n+1) (B k)) (B k)) ∧
      (∀ k l r t, r ≤ n → t ≤ n → Beta (it (act i c) r (B k)) (it (act i c) t (B l)) →
         r = t ∧ k = l) ∧
      (∀ k r U, Beta (U ·ₗ key i) (it (act i c) r (B k)) → ¬ Periodic (act j e) (U ·ₗ key j)) := by
  refine ⟨fun k => cell i c n (witness k) 0,fun _ => closure _ _ _ _,?_,?_⟩
  · intro k l r t a b h
    obtain ⟨p,q⟩ := separate d a b h
    exact ⟨p,witnessDistinct _ _ q⟩
  · intro k r U h
    exact barrier d.diff d.other (h.trans (advance _ _ _ _ _))

#print axioms allPeriods
end Rotor

/- Templates and certificates for this very operator. -/
namespace Make
open Loom
def rd (E f : T A) := lam (stamp (ren some f) core (ren some E ·ₗ var none ·ₗ ren some f))

def plain (E f t : T A) := o ·ₗ f ·ₗ
  row (rd E f) (closedIn Loom.succ) (closedIn (const (num 0))) (closedIn (num 0)) (stamp f core t)

def headCtor : Closed := lam (lam (lam
  (plain (var (some (some none))) (var none) (var (some none) ·ₗ var none))))

def baseCtor : Closed := lam (FrontierResearch.point (ren some headCtor ·ₗ var none))

def keyCtor (i : Bool) : Closed := lam (lam
  (plain (var (some none)) (key i) (var none)))

theorem plainSub (m n v : T A) (f : A → T B) :
    sub f (plain m n v) = plain (sub f m) (sub f n) (sub f v) := by
  simp only [plain,rd,o,d,sub,up,subRow,BohmSeed.shift,closedSub,stampSub,coreSub]

theorem firstOp (e : Closed) : Beta (headCtor ·ₗ e) (high (raw e)) := by
  apply Beta.trans Beta.root
  have b : ren some (ren some (ren some e)) =
      (closedIn e : T (Option (Option (Option Empty)))) := by
    rw [renRen,renRen]
    unfold closedIn
    congr 1
    funext a; cases a
  change Beta (lam (lam _)) _
  simp only [plainSub,sub,up,plug]
  unfold Loom.high form stencil reader plain rd
  simp only [ren]
  rw [b]
  exact .refl

theorem pointCongr {x y : Closed} (e : Beta x y) :
    Beta (FrontierResearch.point x) (FrontierResearch.point y) :=
  .app (.lam (.app (weaken e some) .refl)) (.lam (.app (weaken e some) .refl))

theorem baseOp (e : Closed) : Beta (baseCtor ·ₗ e) (memory e) := by
  apply Beta.trans Beta.root
  unfold FrontierResearch.point delta
  simp only [sub,BohmSeed.shift,up,plug,cancel]
  exact pointCongr (firstOp e)

theorem atOp (e : Closed) (i : Bool) :
    Beta (keyCtor i ·ₗ e) (act i (rows e i)) := by
  apply Beta.trans Beta.root
  rw [sub,plainSub]
  have b : ren some (ren some e) = (closedIn e : T (Option (Option Empty))) := by
    rw [renRen]
    unfold closedIn
    congr 1
    funext a; cases a
  have u : (closedIn (reader e (key i)) : T (Option Empty)) =
      rd (ren some e) (key i) := by
    unfold reader rd closedIn
    rw [ren]
    have rs : ∀ {A B : Type} (u : A → B) (v w y : T A),
        ren u (stamp v w y) = stamp (ren u v) (ren u w) (ren u y) := by
      intro A B u v w y
      simpa only [BohmSeed.renAsSub] using stampSub (fun x => var (u x)) v w y
    rw [rs]
    simp only [ren,renRen]
    have q : (fun x : Empty => Option.map (Empty.elim : Empty → Option Empty) (Empty.elim x)) =
        (Empty.elim : Empty → Option (Option Empty)) := by funext a; cases a
    have b1 := b
    rw [renRen] at b1
    rw [q,b1,coreRen]
    cases i <;> rfl
  have f : Shell.L (rows e i) (pack i (var none : T (Option Empty))) =
      row (closedIn (reader e (key i))) (closedIn Loom.succ) (closedIn (const (num 0)))
        (closedIn (num 0)) (pack i (var none)) := by
    rfl
  rw [act,f,u]
  cases i <;> exact .refl

#print axioms firstOp
#print axioms baseOp
#print axioms atOp
end Make

namespace Make
open Data Histories Loom

def exam (i : Bool) (me m t : D) : D :=
  let v := D.p m (syntaxOf (key i))
  comparison.verify (D.p (D.p (power (D.p (syntaxOf (keyCtor i)) me) (ns (l t)) v) v) (r t))

theorem examBuild {a b d : D → D} (i : Bool) (h : Build a) (g : Build b) (k : Build d) :
    Build (fun w => exam i (a w) (b w) (d w)) :=
  comparison.build.after (.pair (.pair
    (ChoiceOrbits.Bridge.iterBuild.two (.pair (.fixed .z) (.left k))
      (.pair (.pair (.fixed _) h) (.pair g (.fixed _)))) (.pair g (.fixed _))) (.right k))

theorem examIff (E X : Closed) (i : Bool) :
    Periodic (act i (rows E i)) (X ·ₗ key i) ↔
      ∃ s, exam i (syntaxOf E) (syntaxOf X) s = .z := by
  constructor
  · intro u
    obtain ⟨k,e⟩ := periodicCongr (atOp E i).symm .refl u
    obtain ⟨d,h⟩ := (comparison.correct _ _).mp e
    refine ⟨.p (unary k) d,?_⟩
    change comparison.verify (.p (.p (power (syntaxOf (keyCtor i ·ₗ E)) (ns (unary k))
      (syntaxOf (X ·ₗ key i))) _) d) = _
    simp only [powerCode,ns,depth,depthUnary]
    exact h
  · rintro ⟨d,w⟩
    change comparison.verify (.p (.p (power (syntaxOf (keyCtor i ·ₗ E)) (ns (l d))
      (syntaxOf (X ·ₗ key i))) _) (r d)) = .z at w
    simp only [powerCode,ns,depth] at w
    exact periodicCongr (atOp E i) .refl ⟨_,(comparison.correct _ _).mpr ⟨_,w⟩⟩

def selfRun (a : D) : Closed := Interpret.term a ·ₗ lit a

def trial (a x : D) : D :=
  let e := syntaxOf (selfRun a)
  let m := syntaxOf (Interpret.term (l x))
  pick x .z (pick (exam false e m (l (r x)))
    (pick (exam true e m (r (r x))) (.p (l x) .z) .z) .z)

theorem trialsBuild : Build (pack2 trial) := by
  have a : Build (fun t => syntaxOf (selfRun (l t))) :=
    .pair (Interpret.codeBuild.after (.left .input)) (quoteBuild.after (.left .input))
  have b : Build (fun t => syntaxOf (Interpret.term (l (r t)))) :=
    Interpret.codeBuild.after (.left (.right .input))
  exact .casesD (.right .input) (.fixed _)
    (.casesD (examBuild false a b (.left (.right (.right .input))))
      (.casesD (examBuild true a b (.right (.right (.right .input))))
        (.pair (.left (.right .input)) (.fixed _)) (.fixed _)) (.fixed _))

def output (a : D) : D → Closed
  | .z => memory (selfRun a)
  | .p n _ => Interpret.term n

theorem accepts (a m : D) :
    output a (trial a m) = memory (selfRun a) ∨
    Joint (rows (selfRun a)) (output a (trial a m)) := by
  cases m with
  | z => exact .inl rfl
  | p n t =>
    unfold trial
    let rep := output a (pick (exam false (syntaxOf (selfRun a)) (syntaxOf (Interpret.term n)) (l t))
       (pick (exam true (syntaxOf (selfRun a)) (syntaxOf (Interpret.term n)) (r t)) (.p n .z) .z) .z)
    change rep = memory (selfRun a) ∨ Joint (rows (selfRun a)) rep
    unfold rep
    cases h : exam false (syntaxOf (selfRun a)) (syntaxOf (Interpret.term n)) (l t) with
    | p => exact .inl rfl
    | z =>
      cases g : exam true (syntaxOf (selfRun a)) (syntaxOf (Interpret.term n)) (r t) with
      | p => exact .inl rfl
      | z =>
        right
        change Joint (rows (selfRun a)) (Interpret.term n)
        intro i
        cases i
        · exact (examIff _ _ _).mpr ⟨_,h⟩
        · exact (examIff _ _ _).mpr ⟨_,g⟩

theorem hits (a : D) (U : Closed) (h : Joint (rows (selfRun a)) U) :
    ∃ k, Beta (output a (trial a (EnumData.decode (EnumData.word k)))) U := by
  obtain ⟨d,l1⟩ := Interpret.covers U
  have v (i : Bool) := periodicCongr .refl (Beta.app l1.symm .refl) (h i)
  obtain ⟨t,g⟩ := (examIff _ _ false).mp (v false)
  obtain ⟨u,b⟩ := (examIff _ _ true).mp (v true)
  obtain ⟨k,q⟩ := EnumData.covers (.p d (.p t u))
  refine ⟨k,?_⟩
  rw [q,trial]
  dsimp only [Data.l,Data.r]
  rw [g,b]
  exact l1

#print axioms trialsBuild
#print axioms examIff
#print axioms hits
end Make

namespace Make
open Data Loom

/- One total checking program is applied to its own syntax data. -/
def checkData (x : D) : D := trial (l x) (EnumData.decode (r x))

def takeValue : Closed := lam (lam (closedIn Interpret.read ·ₗ var (some none)))

theorem takeAt (m n : D) :
    Beta (takeValue ·ₗ lit m ·ₗ lit n) (Interpret.term m) := by
  apply Beta.trans (Beta.app .root .refl)
  simp only [sub,closedSub,up,plug]
  apply Beta.trans Beta.root
  rw [sub,cancel,closedSub,closedSelf]
  exact Interpret.readSound _

local infixl:70 " ⬝ " => Data.E.ap

def tableBody (N C : Closed) : Data.E :=
  let word := Data.E.v 0 ⬝ .c N ⬝ .c (lit .z)
  let pair := mkE (.v 1) word
  let base := Data.E.c baseCtor ⬝ (.c Interpret.read ⬝ .v 1 ⬝ .v 1)
  Data.E.c C ⬝ pair ⬝ base ⬝ .c takeValue

theorem words {N : Closed} (u : Realizes N EnumData.nextWord) (k : Nat) :
    Beta (num k ·ₗ N ·ₗ lit .z) (lit (EnumData.word k)) := by
  have b := numeral k N (lit .z)
  rw [closedSelf] at b
  apply b.trans
  clear b
  induction k with
  | zero => exact .refl
  | succ k ih => exact (Beta.app .refl ih).trans (u _)

theorem tableAt {N C : Closed} (u : Realizes N EnumData.nextWord)
    (v : Realizes C checkData) (a : D) (k : Nat) :
    Beta (fn2 (tableBody N C) ·ₗ lit a ·ₗ num k)
      (output a (trial a (EnumData.decode (EnumData.word k)))) := by
  have f : Beta (C ·ₗ (mk ·ₗ lit a ·ₗ (num k ·ₗ N ·ₗ lit .z)))
      (lit (trial a (EnumData.decode (EnumData.word k)))) :=
    (Beta.app .refl (.app .refl (words u k))).trans (v (.p a (EnumData.word k)))
  apply (use2 (tableBody N C) (lit a) (num k)).trans
  apply (Beta.app (Beta.app f .refl) .refl).trans
  cases trial a (EnumData.decode (EnumData.word k)) with
  | z =>
    apply (onZ _ _).trans
    apply Beta.trans _ (baseOp (selfRun a))
    exact .app .refl (.app (Interpret.readSound _) .refl)
  | p n t =>
    apply (onP _ _ _ _).trans
    exact takeAt _ _

theorem compile : ∃ (E : Closed) (P : Nat → Closed), Loom.Program E P := by
  obtain ⟨N,u⟩ := buildSound EnumData.nextBuild
  have b : Build checkData := trialsBuild.two (.left .input)
    (EnumData.decodeBuild.after (.right .input))
  obtain ⟨C,v⟩ := buildSound b
  obtain ⟨a,d⟩ := Interpret.covers (fn2 (tableBody N C))
  refine ⟨selfRun a, fun k => output a (trial a (EnumData.decode (EnumData.word k))),
    ?_, rfl, ?_, ?_⟩
  · intro k
    exact (Beta.app (.app d .refl) .refl).trans (tableAt u v a k)
  · intro k
    rcases accepts a (EnumData.decode (EnumData.word k)) with o | h
    · exact .inl o
    · obtain ⟨r,h1⟩ := h false
      obtain ⟨t,h2⟩ := h true
      exact .inr ⟨r,t,h1,h2⟩
  · intro U r t m n
    apply hits
    intro i
    cases i
    · exact ⟨r,m⟩
    · exact ⟨t,n⟩

#print axioms compile
end Make

/- The statement uses only pure beta on finite closed terms. -/
namespace Conclusion

/-- Availability asks for one supplier, with a possibly different period at each key. -/
def Available (F t : Bool → Closed) :=
  (∃ U : Closed, ∀ i, Beta (U ·ₗ key i) (t i)) ∧ ∀ i, Periodic (F i) (t i)

def Fibres (H D : Closed) :=
  ∀ U, Beta (H ·ₗ U) D ↔ ∀ i, Beta (U ·ₗ key i) (D ·ₗ key i)

def Choices (F : Bool → Closed) (i : Bool) :=
  ∃ f : Closed, (∀ x, Fixed (F i) (f ·ₗ x)) ∧
    (∀ x y, Beta (f ·ₗ x) (f ·ₗ y) → Beta x y) ∧
    (∀ x U, Beta (U ·ₗ key i) (f ·ₗ x) → ¬ Periodic (F (!i)) (U ·ₗ key (!i)))

def Cycles (F : Bool → Closed) (i : Bool) (n : Nat) :=
  ∃ B : Nat → Closed,
    (∀ k, Beta (it (F i) (n+1) (B k)) (B k)) ∧
    (∀ k l r t, r ≤ n → t ≤ n → Beta (it (F i) r (B k)) (it (F i) t (B l)) →
       r = t ∧ k = l) ∧
    (∀ k r U, Beta (U ·ₗ key i) (it (F i) r (B k)) → ¬ Periodic (F (!i)) (U ·ₗ key (!i)))

def Simulation (F : Bool → Closed) (i : Bool) (s : Closed) :=
  ∃ f : Closed,
    (∀ x, Beta (f ·ₗ x) (F i ·ₗ (f ·ₗ (s ·ₗ x)))) ∧
    (∀ x y, Beta (f ·ₗ x) (f ·ₗ y) ↔ ∃ n, Beta (it s n x) (it s n y)) ∧
    (∀ m x, Beta (it (F i) m (f ·ₗ x)) (f ·ₗ x) ↔
      ∃ n, Beta (it s n x) (it s (m+n) x)) ∧
    (∀ x U, Beta (U ·ₗ key i) (f ·ₗ x) → ¬ Periodic (F (!i)) (U ·ₗ key (!i)))

structure Spectrum (F : Bool → Closed) (H D : Closed) : Prop where
  equation : ∀ U i, Beta (H ·ₗ U ·ₗ key i) (F i ·ₗ (U ·ₗ key i))
  fixed : Fixed H D
  allH : ∀ U, Periodic H U ↔ Beta U D
  allTuples : ∀ t, Available F t ↔ ∀ i, Beta (t i) (D ·ₗ key i)
  fibre : Fibres H D
  separately : ∀ i y, ∃ U : Closed, Beta (U ·ₗ key i) y
  injective : ∀ i x y, Beta (F i ·ₗ x) (F i ·ₗ y) → Beta x y
  infinite : ∀ i, Infinite (F i)
  choices : ∀ i, Choices F i
  cycles : ∀ i n, Cycles F i n
  dynamics : ∀ i s, Simulation F i s

open Loom

theorem closedProbes : ∃ E, Spectrum (fun i => act i (rows E i)) (high (raw E)) (memory E) := by
  obtain ⟨E,P,pg⟩ := Make.compile
  have v := existsReader pg
  have d (i : Bool) := v.links (i := i) (j := !i) (by cases i <;> decide)
  refine ⟨E,
    v.eval,pointFixed _,?_,?_,?_,fun i y => ⟨const y,constApply _ _⟩,
    fun i _ _ => v.injection i,v.localInfinite,localMap pg,fun i n => Rotor.allPeriods (d i) n,?_⟩
  · intro U
    exact ⟨fun u => v.one u,
      fun h => periodicCongr .refl h.symm ⟨0,pointFixed _⟩⟩
  · intro t
    constructor
    · rintro ⟨⟨U,u⟩,p⟩
      have j : Joint (rows E) U := fun i => periodicCongr .refl (u i).symm (p i)
      exact fun i => (u i).symm.trans (v.sameTuple j i)
    · intro g
      exact ⟨⟨memory E,fun i => (g i).symm⟩,fun i => periodicCongr .refl (g i).symm (v.base i)⟩
  · intro U
    constructor
    · intro h i
      apply v.injection i
      exact (v.eval _ _).symm.trans
        ((Beta.app (h.trans (pointFixed _).symm) .refl).trans (v.eval _ _))
    · intro h
      exact (v.sameNext (U := U) (fun i => periodicCongr .refl (h i).symm
        (v.base i))).trans (pointFixed _)
  · intro i s
    let c := rows E i
    have q := codeImage i c s
    refine ⟨Loom.code i c s,?_,?_,?_,?_⟩
    · intro x
      exact (q _).trans ((orbitLaw i c s x 1).trans (.app .refl (q _).symm))
    · intro x y
      rw [← orbitExact (d i)]
      exact ⟨fun a => (q x).symm.trans (a.trans (q y)),fun a => (q x).trans (a.trans (q y).symm)⟩
    · intro m x
      rw [← v.returnsExactly i]
      have r := itCongr (Beta.refl (m := act i c)) m (q x)
      exact ⟨fun a => r.symm.trans (a.trans (q x)),fun a => r.trans (a.trans (q x).symm)⟩
    · intro x U h
      exact barrier (d i).diff (d i).other (h.trans (q x))

#print axioms closedProbes
end Conclusion

namespace Switch
open Loom
variable {c : Stages.Data} {U X Y V : Closed}

def listAt (c : Stages.Data) (f : Closed) := { c with e := reader c.e f }

def surface (c : Stages.Data) (z f v : T A) :=
  o ·ₗ f ·ₗ row (reader c.e f) (closedIn c.s) (closedIn c.d) (closedIn c.t) (stamp f z v)

def abstractAt (c : Stages.Data) (z u : T A) :=
  lam (surface c (ren some z) (var none) (ren some u ·ₗ var none))

def switch (c : Stages.Data) (z : T A) := lam (abstractAt c (ren some z) (var none))
def operator (c : Stages.Data) : Closed := lam (switch c (var none))

theorem readerSub (e : Closed) (v : T A) (s : A → T B) :
    sub s (reader e v) = reader e (sub s v) := by
  simp only [reader,sub,stampSub,BohmSeed.shift,closedSub,coreSub,up]

theorem surfaceSub (c : Stages.Data) (z f v : T A) (s : A → T B) :
    sub s (surface c z f v) = surface c (sub s z) (sub s f) (sub s v) := by
  simp only [surface,o,d,sub,up,subRow,readerSub,closedSub,stampSub]

theorem abstractSub (c : Stages.Data) (z f : T A) (s : A → T B) :
    sub s (abstractAt c z f) = abstractAt c (sub s z) (sub s f) := by
  simp only [abstractAt,sub,surfaceSub,BohmSeed.shift,up]

theorem switchSub (c : Stages.Data) (z : T A) (s : A → T B) :
    sub s (switch c z) = switch c (sub s z) := by
  simp only [switch,sub,abstractSub,BohmSeed.shift,up]

theorem reveal (c : Stages.Data) (z : Closed) :
    Beta (operator c ·ₗ z) (switch c z) := by
  apply Beta.trans Beta.root
  rw [switchSub]
  exact .refl

theorem initial (c : Stages.Data) : switch c (core : Closed) = high c := by
  unfold switch abstractAt
  rw [coreRen,coreRen]
  rfl

theorem opens (c : Stages.Data) (z x : Closed) :
    Beta (switch c z ·ₗ x) (abstractAt c z x) := by
  apply Beta.trans Beta.root
  rw [abstractSub,cancel]
  exact .refl

theorem application (c : Stages.Data) (z x f : Closed) :
    Beta (switch c z ·ₗ x ·ₗ f) (surface c z f (x ·ₗ f)) := by
  apply (Beta.app (opens _ _ _) .refl).trans
  apply Beta.trans Beta.root
  simp only [surfaceSub,sub,cancel,plug]
  exact .refl

theorem surfaceClosed (c : Stages.Data) (z f x : Closed) :
    surface c z f x = o ·ₗ f ·ₗ Shell.L (listAt c f) (stamp f z x) := by
  rw [surface,closedSelf,closedSelf,closedSelf,←closedRow]
  rfl

theorem seen (c : Stages.Data) (z x : Closed) (i : Bool) :
    Beta (switch c z ·ₗ x ·ₗ key i) (act i (atData c i) ·ₗ (x ·ₗ key i)) := by
  apply (application _ _ _ _).trans
  apply Beta.trans _ (actStep _ _ _).symm
  apply Beta.app .refl
  rw [closedSelf,closedSelf,closedSelf]
  have e := rowCongr (reader c.e (key i : Closed)) c.s c.d c.t
    (Beta.app (Beta.app (Beta.refl (m := o)) (sameMark i z)) (Beta.refl (m := x ·ₗ key i)))
  exact e.trans (by rw [←closedRow]; exact .refl)

theorem indexAt (c : Stages.Data) (f : Closed) (k : Nat) :
    Stages.index (listAt c f) k = Stages.index c k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Stages.index,ih]; rfl

theorem entryAt (c : Stages.Data) (f g : Closed) :
    Beta (reader c.e f ·ₗ g) (stamp f core (c.e ·ₗ g ·ₗ f)) := by
  have a := read c.e g f
  rw [closedSelf,closedSelf] at a
  exact a

theorem everyTag (c : Stages.Data) (f : Closed)
    (s : Stages.Listed (listAt c f) X) : ∃ v, Beta X (stamp f core v) := by
  obtain ⟨k,b|b⟩ := s
  · rw [Stages.entry,indexAt] at b
    exact ⟨_,b.trans (entryAt _ _ _)⟩
  · rw [Stages.twice,indexAt] at b
    exact ⟨_,b.trans (entryAt _ _ _)⟩

theorem missed {z : Closed} (d : ¬ Beta z core)
    (g : Select.Literal (listAt c I) X) : ¬ Beta (stamp I z Y) X := by
  intro b
  obtain ⟨u,l,h⟩ := Select.liftEnd g
  rw [closedSelf] at h
  subst X
  obtain ⟨_,p⟩ := everyTag _ _ l
  exact otherMark z d (peelTag (b.trans p))

#print axioms seen
#print axioms missed

/- A recursive family with the state held in its final operand. -/
def rise (c : Stages.Data) (z f s : T A) : T A :=
  lam (lam (surface c (ren some (ren some z)) (ren some (ren some f))
    (var (some none) ·ₗ var (some none) ·ₗ (ren some (ren some s) ·ₗ var none))))

def trail (c : Stages.Data) (z f s x : T A) := rise c z f s ·ₗ rise c z f s ·ₗ x

def ready (c : Stages.Data) (z f s : T A) :=
  lam (surface c (ren some z) (ren some f)
      (trail c (ren some z) (ren some f) (ren some s) (ren some s ·ₗ var none)))

theorem riseSub (c : Stages.Data) (z f s : T A) (v : A → T B) :
    sub v (rise c z f s) = rise c (sub v z) (sub v f) (sub v s) := by
  simp only [rise,sub,surfaceSub,BohmSeed.shift,up,ren]

theorem trailSub (c : Stages.Data) (z f s x : T A) (v : A → T B) :
    sub v (trail c z f s x) = trail c (sub v z) (sub v f) (sub v s) (sub v x) := by
  rw [trail,sub,sub,riseSub]
  rfl

theorem riseRen (c : Stages.Data) (z f s : T A) (v : A → B) :
    ren v (rise c z f s) = rise c (ren v z) (ren v f) (ren v s) := by
  simpa only [BohmSeed.renAsSub] using riseSub c z f s (fun x => var (v x))

theorem trailRen (c : Stages.Data) (z f s x : T A) (v : A → B) :
    ren v (trail c z f s x) = trail c (ren v z) (ren v f) (ren v s) (ren v x) := by
  rw [trail,ren,ren,riseRen]
  rfl

theorem load (c : Stages.Data) (z f s x : T A) :
    Head (trail c z f s x) (ready c z f s ·ₗ x) := by
  let r := rise c z f s
  have t : Head (r ·ₗ r) (lam (sub (up (plug r)) (surface c
      (ren some (ren some z)) (ren some (ren some f))
      (var (some none) ·ₗ var (some none) ·ₗ (ren some (ren some s) ·ₗ var none))))) :=
    .root
  simp only [surfaceSub,sub,BohmSeed.shift,cancel,up,plug,r,riseRen] at t
  exact .left t

theorem send (c : Stages.Data) (z f s x : T A) :
    Head (ready c z f s ·ₗ x) (surface c z f (trail c z f s (s ·ₗ x))) := by
  have t : Head (ready c z f s ·ₗ x) (sub (plug x)
    (surface c (ren some z) (ren some f)
      (trail c (ren some z) (ren some f) (ren some s) (ren some s ·ₗ var none)))) := .root
  simp only [surfaceSub,trailSub,cancel,sub,plug] at t
  exact t

def supply (c : Stages.Data) (z s x : T A) :=
  lam (trail c (ren some z) (var none) (ren some s) (ren some x))

def offer (c : Stages.Data) (z s : Closed) : Closed :=
  lam (supply c (ren some z) (ren some s) (var none))

theorem offerAt (c : Stages.Data) (z s x : Closed) :
    Beta (offer c z s ·ₗ x) (supply c z s x) := by
  apply Beta.trans Beta.root
  simp only [supply,sub,trailSub,BohmSeed.shift,cancel,up,plug]
  exact .refl

theorem supplyAt (c : Stages.Data) (z s x f : Closed) :
    Beta (supply c z s x ·ₗ f) (trail c z f s x) := by
  apply Beta.trans Beta.root
  rw [trailSub,cancel,cancel,cancel]
  exact .refl

theorem one (c : Stages.Data) (z s x : Closed) :
    Beta (supply c z s x) (switch c z ·ₗ supply c z s (s ·ₗ x)) := by
  apply Beta.trans _ (opens _ _ _).symm
  apply Beta.lam
  apply (load _ _ _ _ _).par.sound.trans
  apply (send _ _ _ _ _).par.sound.trans
  have d : Beta (ren some (supply c z s (s ·ₗ x)) ·ₗ (var (none : Option Empty)))
      (trail c (ren some z) (var none) (ren some s) (ren some s ·ₗ ren some x)) := by
    exact Factor.openBinder (m := supply c z s (s ·ₗ x)) (b := trail c
      (ren some z) (var none) (ren some s) (ren some s ·ₗ ren some x)) .refl
  exact .app .refl (rowCongr _ _ _ _ (.app .refl d.symm))

#print axioms one

variable {z s : Closed}

theorem examine {r : Closed} (a : Red (trail c z I s X) r) :
    (∃ h t, r = h ·ₗ t ∧ (∀ b, h ≠ o ·ₗ b) ∧ Red X t) ∨
    (∃ b p, r = o ·ₗ b ·ₗ p ∧
      Red (Shell.L (listAt c I) (stamp I z (trail c z I s (s ·ₗ X)))) p) := by
  obtain ⟨_,u,v⟩ := WeakHead.factor a
  cases u with
  | refl =>
    cases v with
    | app h r =>
      cases h with
      | app m _ =>
        unfold rise at m
        cases m
        exact .inl ⟨_,_,rfl,(by intro b h; cases h),r⟩
  | step h p =>
    cases h.det (load c z I s X)
    cases p with
    | refl =>
      cases v with
      | app l r =>
        unfold ready at l
        cases l
        exact .inl ⟨_,_,rfl,(by intro b h; cases h),r⟩
    | step g p =>
      cases g.det (send c z I s X)
      have t := p.red.trans v.red
      rw [surfaceClosed] at t
      obtain ⟨_,_,a,_,b⟩ := headOnly _ _ t
      exact .inr ⟨_,_,a,b⟩

theorem measure {X Y r : Closed} (ne : ¬ Beta z core)
    (l : Red (trail c z I s X) r) (g : Red (trail c z I s Y) r) :
    ∃ n, Beta (it s n X) (it s n Y) := by
  rcases examine l with ⟨_,_,rfl,u1,u2⟩ | ⟨m,p,rfl,lp⟩
  · rcases examine g with ⟨_,_,h,_,w2⟩ | ⟨_,_,h,_⟩
    · obtain ⟨rfl,rfl⟩ := app.inj h
      exact ⟨0,u2.sound.trans w2.sound.symm⟩
    · exact (u1 _ (app.inj h).1).elim
  · rcases examine g with ⟨_,_,h,t1,_⟩ | ⟨_,_,h,rp⟩
    · exact (t1 _ (app.inj h).1.symm).elim
    obtain ⟨_,rfl⟩ := app.inj h
    let a := listAt c I
    have d0 : Track.Ends a
        (fun t => t = stamp I z (trail c z I s (s ·ₗ Y)) ∨ Select.Literal a t) :=
      fun k => ⟨.inr ((Select.ends a k).1),.inr ((Select.ends a k).2)⟩
    obtain ⟨_,w,r0,r1,r2,sz⟩ :=
      Select.look d0 .atHead (.step (.inl rfl) .nil) lp rp
    rcases r0 with rfl | q
    · obtain ⟨_,y,rfl,_,a0⟩ := headOnly _ _ r1
      obtain ⟨_,_,u,_,b0⟩ := headOnly _ _ r2
      rw [← (app.inj u).2] at b0
      have hy : nodes y < nodes (o ·ₗ m ·ₗ p) := by
        simp only [nodes] at sz ⊢
        omega
      obtain ⟨n,f⟩ := measure ne a0 b0
      exact ⟨1+n,by rw [itAdd,itAdd]; exact f⟩
    · exact (missed ne q (r1.sound.trans r2.sound.symm)).elim
termination_by nodes r

#print axioms examine
#print axioms measure

theorem peelOne (d : ¬ Beta z core)
    (u : Beta (switch c z ·ₗ U ·ₗ I) (switch c z ·ₗ V ·ₗ I)) :
    Beta (U ·ₗ I) (V ·ₗ I) := by
  have a := (application _ _ _ _).symm.trans (u.trans (application _ _ _ _))
  rw [surfaceClosed,surfaceClosed] at a
  obtain ⟨_,l,r⟩ := churchRosser.mp (peelLast a)
  have f : Track.Ends (listAt c I)
      (fun t => t = stamp I z (V ·ₗ I) ∨ Select.Literal (listAt c I) t) :=
    fun k => ⟨.inr ((Select.ends _ k).1),.inr ((Select.ends _ k).2)⟩
  obtain ⟨_,_,r0,r1,r2,_⟩ := Select.look f .atHead (.step (.inl rfl) .nil) l r
  rcases r0 with rfl | q
  · exact peelLast (r1.sound.trans r2.sound.symm)
  · exact (missed d q (r1.sound.trans r2.sound.symm)).elim

theorem peelIter (d : ¬ Beta z core) (m : Nat)
    (u : Beta (it (switch c z) m U ·ₗ I) (it (switch c z) m V ·ₗ I)) :
    Beta (U ·ₗ I) (V ·ₗ I) := by
  induction m with
  | zero => exact u
  | succ m i => exact i (peelOne d u)

theorem steps (c : Stages.Data) (z s x : Closed) (n : Nat) :
    Beta (supply c z s x) (it (switch c z) n (supply c z s (it s n x))) := by
  induction n generalizing x with
  | zero => exact .refl
  | succ n ih =>
    rw [Nat.add_comm n 1,itAdd s]
    change Beta _ (it (switch c z) (1+n) (supply c z s (it s n (s ·ₗ x))))
    rw [Nat.add_comm]
    exact (one _ _ _ _).trans (.app .refl (ih _))

theorem recover (ne : ¬ Beta z core)
    (e : Beta (supply c z s X ·ₗ I) (supply c z s Y ·ₗ I)) :
    ∃ n, Beta (it s n X) (it s n Y) := by
  obtain ⟨_,u,f⟩ := churchRosser.mp ((supplyAt _ _ _ _ _).symm.trans
    (e.trans (supplyAt _ _ _ _ _)))
  exact measure ne u f

theorem meeting (ne : ¬ Beta z core) :
    Beta (supply c z s X) (supply c z s Y) ↔ ∃ n, Beta (it s n X) (it s n Y) := by
  refine ⟨fun h => recover ne (.app h .refl),?_⟩
  rintro ⟨n,h⟩
  have a : Beta (supply c z s (it s n X)) (supply c z s (it s n Y)) :=
    (offerAt _ _ _ _).symm.trans ((Beta.app .refl h).trans (offerAt _ _ _ _))
  exact (steps _ _ _ _ n).trans ((itCongr .refl _ a).trans (steps _ _ _ _ n).symm)

theorem exactMove (ne : ¬ Beta z core) (m : Nat) :
    Beta (it (switch c z) m (supply c z s X)) (supply c z s Y) ↔
      ∃ n, Beta (it s n X) (it s (m+n) Y) := by
  constructor
  · intro e
    have d := e.trans (steps _ _ _ _ m)
    obtain ⟨n,h⟩ := recover ne (peelIter ne m (Beta.app d .refl))
    exact ⟨n,by rw [itAdd s m]; exact h⟩
  · rintro ⟨n,h⟩
    rw [itAdd s m] at h
    exact (itCongr .refl m ((meeting ne).mpr ⟨n,h⟩)).trans (steps _ _ _ _ m).symm

theorem allSame {P : Nat → Closed} (v : Installed (atData c) (high c) P) (r : Periodic (switch c z) X) :
    ∀ i, Beta (X ·ₗ key i) (FrontierResearch.point (high c) ·ₗ key i) := by
  obtain ⟨k,d⟩ := r
  apply v.sameTuple
  intro i
  have a (n : Nat) :
      Beta (it (switch c z) n X ·ₗ key i) (it (act i (atData c i)) n (X ·ₗ key i)) := by
    induction n with
    | zero => exact .refl
    | succ n ih => exact (seen _ _ _ _).trans (.app .refl ih)
  exact ⟨k,(a _).symm.trans (.app d .refl)⟩

#print axioms peelOne
#print axioms exactMove
#print axioms allSame

theorem captured (c : Stages.Data) (z : Closed) (r : ¬ Beta z core) :
    (∀ x, Fixed (switch c z) (offer c z ident ·ₗ x)) ∧
    (∀ x y, Beta (offer c z ident ·ₗ x) (offer c z ident ·ₗ y) → Beta x y) := by
  constructor
  · intro x
    have d := offerAt c z ident x
    apply (Beta.app .refl d).trans
    apply Beta.trans _ d.symm
    exact (exactMove r 1).mpr ⟨0,(identityDrive _ _).symm⟩
  · intro x y g
    obtain ⟨n,h⟩ := (meeting r).mp ((offerAt _ _ _ _).symm.trans (g.trans (offerAt _ _ _ _)))
    exact (identityDrive _ _).symm.trans (h.trans (identityDrive _ _))

theorem offInfinite (c : Stages.Data) (r : ¬ Beta z core) : Infinite (switch c z) :=
  ⟨fun n => offer c z ident ·ₗ witness n,fun _ => (captured c z r).1 _,
    fun _ _ h => witnessDistinct _ _ ((captured c z r).2 _ _ h)⟩

namespace Spin
open PeriodAmplification.Packets (prev)
open Rotor (place shift step rewind)

def cell (c : Stages.Data) (z : Closed) (n : Nat) (x : Closed) (r : Nat) :=
  supply c z step (place n x r)

theorem back (c : Stages.Data) (z : Closed) (n : Nat) (x : Closed) (r : Nat) :
    Beta (switch c z ·ₗ cell c z n x (prev n r)) (cell c z n x r) := by
  have a : Beta (cell c z n x (prev n r)) (supply c z step (step ·ₗ place n x r)) :=
    (offerAt _ _ _ _).symm.trans
      ((Beta.app .refl (shift _ _ _).symm).trans (offerAt _ _ _ _))
  exact (Beta.app .refl a).trans (one _ _ _ _).symm

theorem advance (c : Stages.Data) (z : Closed) (n : Nat) (x : Closed) (r : Nat) :
    Beta (it (switch c z) r (cell c z n x 0)) (cell c z n x r) := by
  induction r with
  | zero => exact .refl
  | succ r ih => exact (Beta.app .refl ih).trans (back c z n x (r+1))

theorem closure (c : Stages.Data) (z : Closed) (n : Nat) (x : Closed) :
    Beta (it (switch c z) (n+1) (cell c z n x 0)) (cell c z n x 0) :=
  (Beta.app .refl (advance c z n x n)).trans (back c z n x 0)

def Cycles (h : Closed) (n : Nat) := ∃ B : Nat → Closed,
      (∀ k, Beta (it h (n+1) (B k)) (B k)) ∧
      (∀ k l r t, r ≤ n → t ≤ n → Beta (it h r (B k)) (it h t (B l)) →
         r = t ∧ k = l)

theorem exact (c : Stages.Data) (ne : ¬ Beta z core) (n : Nat) :
    Cycles (switch c z) n := by
  refine ⟨fun k => cell c z n (witness k) 0,fun _ => closure _ _ _ _,?_⟩
  intro k l r t a b h
  have v := (advance _ _ _ _ _).symm.trans (h.trans (advance _ _ _ _ _))
  obtain ⟨_,u⟩ := (meeting ne).mp v
  obtain ⟨p,q⟩ := rewind a b _ u
  exact ⟨p,witnessDistinct _ _ q⟩

#print axioms exact
end Spin

#print axioms captured
#print axioms offInfinite

/- A single application at I separates all rows, even on nonperiodic inputs. -/
theorem distinguishOff {w : Closed} (d : ¬ Beta z core)
    (u : Beta (switch c z ·ₗ U ·ₗ I) (switch c w ·ₗ V ·ₗ I)) :
    Beta z w ∧ Beta (U ·ₗ I) (V ·ₗ I) := by
  have a := (application _ _ _ _).symm.trans (u.trans (application _ _ _ _))
  rw [surfaceClosed,surfaceClosed] at a
  obtain ⟨_,l,r⟩ := churchRosser.mp (peelLast a)
  have f : Track.Ends (listAt c I)
      (fun t => t = stamp I w (V ·ₗ I) ∨ Select.Literal (listAt c I) t) :=
    fun k => ⟨.inr ((Select.ends _ k).1),.inr ((Select.ends _ k).2)⟩
  obtain ⟨_,_,r0,r1,r2,_⟩ := Select.look f .atHead (.step (.inl rfl) .nil) l r
  rcases r0 with rfl | q
  · have j := r1.sound.trans r2.sound.symm
    refine ⟨?_,peelLast j⟩
    apply Classical.byContradiction
    intro g
    have t : Beta (label I z) (label I w) := peelTag j
    rw [label,label,closedSelf] at t
    exact TagA.off judge judgeOk z w g t
  · exact (missed d q (r1.sound.trans r2.sound.symm)).elim

theorem distinct {w : Closed} (u : Beta (switch c z ·ₗ U ·ₗ I) (switch c w ·ₗ V ·ₗ I)) :
    Beta z w := by
  by_cases a : Beta z core
  · by_cases b : Beta w core
    · exact a.trans b.symm
    · exact (distinguishOff b u.symm).1.symm
  · exact (distinguishOff a u).1

theorem alias (c : Stages.Data) {z w : Closed} (g : Beta z w) :
    Beta (switch c z) (switch c w) :=
  (reveal c z).symm.trans ((Beta.app .refl g).trans (reveal c w))

theorem sameRow (c : Stages.Data) {z w : Closed} (h : ¬ Beta z core) :
    Beta (switch c z ·ₗ U ·ₗ I) (switch c w ·ₗ V ·ₗ I) ↔
      Beta z w ∧ Beta (U ·ₗ I) (V ·ₗ I) := by
  refine ⟨distinguishOff h,?_⟩
  rintro ⟨e,g⟩
  apply (Beta.app (Beta.app (alias c e) .refl) .refl).trans
  apply (application _ _ _ _).trans
  apply Beta.trans _ (application _ _ _ _).symm
  exact .app .refl (rowCongr _ _ _ _ (.app .refl g))

theorem disjoint {w : Closed} (f : Periodic (switch c z) U)
    (g : Periodic (switch c w) V) (b : Beta (U ·ₗ I) (V ·ₗ I)) : Beta z w := by
  obtain ⟨_,a⟩ := f
  obtain ⟨_,k⟩ := g
  exact distinct ((Beta.app a .refl).trans (b.trans (Beta.app k.symm .refl)))

#print axioms sameRow
#print axioms disjoint

open Conclusion
def Engine (h s : Closed) :=
  ∃ g : Closed, (∀ x, Beta (g ·ₗ x) (h ·ₗ (g ·ₗ (s ·ₗ x)))) ∧
    ∀ x y m, Beta (it h m (g ·ₗ x)) (g ·ₗ y) ↔
      ∃ n, Beta (it s n x) (it s (m+n) y)

theorem engine (c : Stages.Data) (r : ¬ Beta z core) (s : Closed) :
    Engine (switch c z) s := by
  refine ⟨offer c z s,?_,?_⟩
  · intro x
    exact (offerAt _ _ _ _).trans ((one _ _ _ _).trans (.app .refl (offerAt _ _ _ _).symm))
  intro x y m
  have a := itCongr (Beta.refl (m := switch c z)) m (offerAt c z s x)
  exact ⟨fun e => (exactMove r m).mp (a.symm.trans (e.trans (offerAt _ _ _ _))),
    fun h => a.trans (((exactMove r m).mpr h).trans (offerAt _ _ _ _).symm)⟩

theorem clash {h : Closed} (w : Unique h) (t : Infinite h) : False := by
  obtain ⟨_,_,u⟩ := w
  obtain ⟨_,a,b⟩ := t
  exact Nat.zero_ne_one (b 0 1 ((u _ (a 0)).trans (u _ (a 1)).symm))

structure Profile (F : Bool → Closed) (D op : Closed) (h : Closed → Closed) : Prop where
  closedTerm : ∀ z, Beta (op ·ₗ z) (h z)
  base : Spectrum F (h core) D
  law : ∀ z U i, Beta (h z ·ₗ U ·ₗ key i) (F i ·ₗ (U ·ₗ key i))
  visible : ∀ z U, Periodic (h z) U → ∀ i, Beta (U ·ₗ key i) (D ·ₗ key i)
  onKey : ∀ z, Beta z core → ∀ U, Periodic (h z) U ↔ Beta U D
  singleton : ∀ z, Unique (h z) ↔ Beta z core
  infinitely : ∀ z, Infinite (h z) ↔ ¬ Beta z core
  separate : ∀ z w U V, Beta (h z ·ₗ U ·ₗ I) (h w ·ₗ V ·ₗ I) → Beta z w
  recoverOff : ∀ z w U V, ¬ Beta z core →
    (Beta (h z ·ₗ U ·ₗ I) (h w ·ₗ V ·ₗ I) ↔ Beta z w ∧ Beta (U ·ₗ I) (V ·ₗ I))
  disjoint : ∀ z w U V, Periodic (h z) U → Periodic (h w) V →
    Beta (U ·ₗ I) (V ·ₗ I) → Beta z w
  motion : ∀ z, ¬ Beta z core → ∀ s, Engine (h z) s
  embed : ∀ z, ¬ Beta z core → ∃ j : Closed,
      (∀ x, Fixed (h z) (j ·ₗ x)) ∧ (∀ x y, Beta (j ·ₗ x) (j ·ₗ y) → Beta x y)
  cycles : ∀ z, ¬ Beta z core → ∀ n, Spin.Cycles (h z) n

theorem switchRows : ∃ F D op h, Profile F D op h := by
  obtain ⟨E,v⟩ := closedProbes
  let c := raw E
  let D := memory E
  have t : Spectrum (fun i => act i (rows E i)) (switch c core) D := by
    rw [initial]
    exact v
  have a : ∀ z : Closed, Beta z core → ∀ U, Periodic (switch c z) U ↔ Beta U D := by
    intro z g U
    exact ⟨fun u => (t.allH _).mp (periodicCongr (alias c g) .refl u),
           fun b => periodicCongr (alias c g).symm .refl ((t.allH _).mpr b)⟩
  have b (z : Closed) (g : Beta z core) : Unique (switch c z) := by
    refine ⟨D,?_,fun _ y => (a z g _).mp ⟨0,y⟩⟩
    exact (Beta.app (alias c g) .refl).trans t.fixed
  refine ⟨_,D,operator c,switch c,reveal c,t,seen c,?_,a,?_,?_,
    fun _ _ _ _ => distinct,fun _ _ _ _ => sameRow _,
    fun _ _ _ _ => disjoint,fun _ h => engine c h,
    fun _ h => ⟨_,captured c _ h⟩,fun _ h => Spin.exact c h⟩
  · rintro z U ⟨n,d⟩
    apply (v.allTuples (fun i => U ·ₗ key i)).mp
    refine ⟨⟨U,fun _ => .refl⟩,?_⟩
    intro i
    have e (k : Nat) :
        Beta (it (switch c z) k U ·ₗ key i) (it (act i (atData c i)) k (U ·ₗ key i)) := by
      induction k with
      | zero => exact .refl
      | succ _ ih => exact (seen _ _ _ _).trans (.app .refl ih)
    exact ⟨n,(e _).symm.trans (.app d .refl)⟩
  · intro z
    exact ⟨fun u => Classical.byContradiction (fun g => clash u (offInfinite c g)), b z⟩
  · intro z
    exact ⟨fun u g => clash (b _ g) u, offInfinite c⟩

#print axioms engine
#print axioms switchRows

def family (op r : Closed) : Closed :=
  lam (closedIn op ·ₗ (closedIn r ·ₗ var none))
theorem familyAt (op r x : Closed) :
    Beta (family op r ·ₗ x) (op ·ₗ (r ·ₗ x)) := by
  apply Beta.trans Beta.root
  simp only [sub,closedSub,closedSelf,plug]
  exact .refl

structure Answer (F : Bool → Closed) (D op : Closed) (h : Closed → Closed) : Prop where
  rows : Profile F D op h
  tests : ∀ {P : Closed → Prop}, Histories.Search P → DeedBox.Missed.ClosedUnder P →
    ∃ (r : Closed), (∀ x, P x ↔ Beta (r ·ₗ x) core) ∧
      (∀ x, Beta (family op r ·ₗ x) (h (r ·ₗ x))) ∧
      (∀ x, Unique (h (r ·ₗ x)) ↔ P x) ∧
      (∀ x, Infinite (h (r ·ₗ x)) ↔ ¬ P x) ∧
      (∀ x, P x → ∀ u, Periodic (h (r ·ₗ x)) u ↔ Beta u D) ∧
      (∀ x, ¬ P x → ∀ s, Engine (h (r ·ₗ x)) s) ∧
      (∀ x, ¬ P x → ∀ n, Spin.Cycles (h (r ·ₗ x)) n)

theorem onePairEveryTest : ∃ F D op h, Answer F D op h := by
  obtain ⟨F,D,op,h,v⟩ := switchRows
  refine ⟨F,D,op,h,v,?_⟩
  intro P t u
  obtain ⟨r,k⟩ := Gate.allPredicates t u
  have g (x : Closed) : P x ↔ Beta (r ·ₗ x) core := by rw [own]; exact k x
  exact ⟨r,g,fun x => (familyAt _ _ _).trans (v.closedTerm _),
    fun x => (v.singleton _).trans (g x).symm,
    fun x => (v.infinitely _).trans (not_congr (g x).symm),
    fun x w => v.onKey _ ((g x).mp w), fun x w => v.motion _ (fun b => w ((g x).mpr b)),
    fun x w => v.cycles _ (fun b => w ((g x).mpr b))⟩

#print axioms onePairEveryTest

end Switch
end
end FrontierResearch.W26
```
