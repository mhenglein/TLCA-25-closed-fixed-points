# Power · Lean input

28 December 2026 · [Individual lifts](universal.md) · [Two commands](two.md) · [axioms](../../results/commands28/Power.txt)

The theorem universal starts with a single marker before choosing P and G. Its formal domain is Search with ClosedUnder. Theorems install, boost and equivalent use this internally, with a two-element list in the last application. No classifier, separation or search assumptions occur outside the displayed quantifiers. The equivalence does not supply an inhabitant of either side.

SHA-256 `a27ab056d3d044a19119a78b803bf492b04346788e3f81b705c279e77944a43c`

```lean
import FrontierResearch.JointImages.Rows
import FrontierResearch.RepresentedActions.Range

/- Question: for a single closed operator at each command, can an
   accepted old fixed value lift exactly once, and a rejected one
   infinitely many times? Use just the internal Search representation. -/
namespace AtCommand
open FrontierResearch T Histories Stages Recurrence
open JointImages Block Test Lift
open Injective (box fst snd boxCongr subBox project lift unfoldLift fstBox sndBox OneToOne)
open DeedBox.Missed (ClosedUnder)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α β : Type} {P : Closed → Prop} {C a b G u v x y z k w : Closed}

def stamp (a b u : T α) := box u (box (tagged a u) (tagged b u))
def row (C a b G u : T α) := lift (tagged C (stamp a b u)) (G ·ₗ u)
def familyOf (C a b G : Closed) :=
  lam (row (ren some C) (ren some a) (ren some b) (ren some G) (var none))

theorem stampSub (ρ : α → T β) (a b u : T α) :
    sub ρ (stamp a b u) = stamp (sub ρ a) (sub ρ b) (sub ρ u) := by
  simp only [stamp,subBox,Rows.subTagged]

theorem applyFamily (C a b G u : Closed) :
    Beta (familyOf C a b G ·ₗ u) (row C a b G u) := by
  apply Beta.trans Beta.root
  simp only [row,lift,point,delta,sub,BohmSeed.shift,Injective.builder,Injective.bodySub,
    Rows.subTagged,stampSub,cancel]
  exact .refl

theorem action (C a b G u x : Closed) :
    Beta (row C a b G u ·ₗ x)
      (box (G ·ₗ u ·ₗ fst x) (C ·ₗ raw (stamp a b u) (row C a b G u) x)) :=
  (unfoldLift _ _ _).trans (boxCongr .refl (taggedApp _ _ _))

theorem evaluates (e : ∀ t, P t ↔ Beta (a ·ₗ t) (b ·ₗ t)) (u x : Closed) :
    test (stamp a b u) x ↔ P (box u (fst x)) := by
  have d : Beta (snd (stamp a b u)) (box (tagged a u) (tagged b u)) := sndBox _ _
  have l : Beta (fst (snd (stamp a b u))) (tagged a u) := (Beta.app d .refl).trans (fstBox _ _)
  have r : Beta (snd (snd (stamp a b u))) (tagged b u) := (Beta.app d .refl).trans (sndBox _ _)
  exact (iffOf ((Beta.app l .refl).trans (taggedApp _ _ _))
    ((Beta.app r .refl).trans (taggedApp _ _ _))).trans (e _).symm

def Fiber (H z x : Closed) := Fixed H x ∧ Beta (fst x) z

theorem down (p : Fixed (row C a b G u) x) : Fixed (G ·ₗ u) (fst x) := by
  have d := (action _ _ _ _ _ _).symm.trans p
  exact (fstBox _ _).symm.trans (.app d .refl)

theorem onto (C a b : Closed) (p : Fixed (G ·ₗ u) z) :
    ∃ x, Fiber (row C a b G u) z x :=
  ⟨Injective.back (tagged C (stamp a b u)) (G ·ₗ u) 0 z,
    Injective.backPeriod (n := 0) _ p,fstBox _ _⟩

theorem readFrame (e : ∀ t, P t ↔ Beta (a ·ₗ t) (b ·ₗ t)) (C G u x : Closed) :
    accept (raw (stamp a b u) (row C a b G u) x) ↔
      Fixed (row C a b G u) x ∧ P (box u (fst x)) :=
  (reads _ _ _).trans (and_congr Iff.rfl (evaluates e _ _))

theorem image (h : Exact accept C) (e : ∀ t, P t ↔ Beta (a ·ₗ t) (b ·ₗ t))
    (p : Fixed (row C a b G u) x) (d : P (box u (fst x))) :
    Beta x (showAt C (fst x)) := by
  have l := (readFrame e C G u x).mpr ⟨p,d⟩
  have t : Beta (C ·ₗ raw (stamp a b u) (row C a b G u) x) (mark C) :=
    (h _ _).mpr (.inr ⟨l,(reads _ _ _).mpr ⟨identFixed _,always _⟩⟩)
  exact p.symm.trans ((action _ _ _ _ _ _).trans (boxCongr (down p) t))

theorem one (h : Exact accept C) (e : ∀ t, P t ↔ Beta (a ·ₗ t) (b ·ₗ t))
    (closed : ClosedUnder P) (p : Fixed (G ·ₗ u) z) (d : P (box u z)) (x : Closed) :
    Fiber (row C a b G u) z x ↔ Beta x (showAt C z) := by
  have uniq : ∀ v, Fiber (row C a b G u) z v → Beta v (showAt C z) := by
    rintro v ⟨g,f⟩
    exact (image h e g (closed (boxCongr .refl f.symm) d)).trans (boxCongr f .refl)
  refine ⟨uniq x,fun r => ?_⟩
  obtain ⟨v,q⟩ := onto C a b p
  exact ⟨(Spectrum.fixedCongr .refl (r.trans (uniq _ q).symm)).mpr q.1,
     (Beta.app r .refl).trans (fstBox _ _)⟩

def Active (P : Closed → Prop) (Q u x : Closed) :=
  Fixed (Q ·ₗ u) x ∧ P (box u (fst x))

theorem joint (h : Exact accept C) (e : ∀ t, P t ↔ Beta (a ·ₗ t) (b ·ₗ t))
    (G u v x y : Closed) :
    let Q := familyOf C a b G
    Beta (Q ·ₗ u ·ₗ x) (Q ·ₗ v ·ₗ y) ↔
    Beta x y ∧ (Beta u v ∨ Active P Q u x ∧ Active P Q v y) := by
  let Q := familyOf C a b G
  have l := applyFamily C a b G u
  have r := applyFamily C a b G v
  constructor
  · intro j
    have d := ((Beta.app l .refl).trans (action _ _ _ _ _ _)).symm.trans
      (j.trans ((Beta.app r .refl).trans (action _ _ _ _ _ _)))
    rcases (h _ _).mp (project d).2 with t|⟨s,w⟩
    · exact ⟨(project (project t).2).2,.inl (project (project t).1).1⟩
    obtain ⟨i,o⟩ := (readFrame e _ _ _ _).mp s
    obtain ⟨j',q⟩ := (readFrame e _ _ _ _).mp w
    have g := (Spectrum.fixedCongr l .refl).mpr i
    have f := (Spectrum.fixedCongr r .refl).mpr j'
    exact ⟨g.symm.trans (j.trans f),.inr ⟨⟨g,o⟩,f,q⟩⟩
  rintro ⟨d,t|⟨s,w⟩⟩
  · exact .app (.app .refl t) d
  exact s.1.trans (d.trans w.1.symm)

end AtCommand
#print axioms AtCommand.down
#print axioms AtCommand.onto
#print axioms AtCommand.one
#print axioms AtCommand.joint
namespace AtCommand
open FrontierResearch T Histories Stages Recurrence LiteralReturn
open JointImages Block Test Lift
open Injective (box fst boxCongr subBox project lift unfoldLift fstBox)
open DeedBox.Missed (ClosedUnder)
open Canonical (matrix subMatrix)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {P : Closed → Prop} {C a b G u v x y z k R H t : Closed} {c : Stages.Data}

structure ListOK (c : Stages.Data) : Prop where
  good : ∀ i, accept (entry c i) ∧ accept (twice c i)
  exactOn : Exact accept (classifier c)

/-- Keep track of the literal classifier in the one-block construction. -/
theorem existsList : ∃ c, ListOK c := by
  have g : accept (raw base ident ident) := (reads _ _ _).mpr ⟨identFixed _,always _⟩
  obtain ⟨m,all,r,h⟩ := Block.menu search stable g
  let C := classifier m
  have member {x} (d : accept x) : Beta (C ·ₗ x) (C ·ₗ entry m 0) := by
    obtain ⟨k,e⟩ := h x d
    exact (Beta.app .refl e.symm).trans ((Links.realize m k).trans (.app .refl (r k)))
  have good : ∀ i, accept (entry m i) ∧ accept (twice m i) :=
    fun i => ⟨all i, stable (r i).symm (all 0)⟩
  refine ⟨m,good,fun x y => ⟨?_,?_⟩⟩
  · intro e
    apply Links.least (D := fun x y => Beta x y ∨ accept x ∧ accept y) Or.inl
      (fun d => d.imp Beta.symm And.symm) _ _ e
    · intro a b c l r
      rcases l with l|l <;> rcases r with r|r
      · exact .inl (l.trans r)
      · exact .inr ⟨stable l.symm r.1,r.2⟩
      · exact .inr ⟨l.1,stable r l.2⟩
      exact .inr ⟨l.1,r.2⟩
    exact fun i => .inr (good i)
  rintro (e|⟨e,f⟩)
  · exact .app .refl e
  exact (member e).trans (member f).symm

def second (c : Stages.Data) (t H z : Closed) : Shorten.Template :=
  matrix (w c.e) (w c.s) (w c.d) (w c.t)
    (box (w t) (box (w H) (box (w z) (var none))))

theorem secondOut (c : Stages.Data) (t H z x : Closed) :
    Shorten.out (second c t H z) x = J c (raw t H (box z x)) := by
  rw [J,outBody]
  simp only [Shorten.out,second,sub,subMatrix,w,cancel,subBox,Test.raw]
  rfl

theorem shrink (list : ListOK c)
    (miss : ∀ x, ¬ accept (raw t H (box z x))) (ne : x ≠ y)
    (l : Red (J c (raw t H (box z x))) R) (r : Red (J c (raw t H (box z y))) R) :
    Shorten.Smaller x y R := by
  have diff : raw t H (box z x) ≠ raw t H (box z y) :=
    fun h => ne (separateBox (separateBox (separateBox h).2).2).2
  obtain ⟨_,u,f,d⟩ := leave (Links.extract l r) diff
  obtain ⟨_,g,h,t'⟩ := d
  cases u with
  | start => exact (f rfl).elim
  | first i => exact (miss x (stable (h.sound.trans g.sound.symm) (list.good i).1)).elim
  | second i => exact (miss x (stable (h.sound.trans g.sound.symm) (list.good i).2)).elim
  | stop =>
    obtain ⟨_,p,q,w'⟩ := TwoImages.Separate.rightBox g h
    obtain ⟨_,p',q',w''⟩ := TwoImages.Separate.rightBox p q
    obtain ⟨_,s,v,w'''⟩ := TwoImages.Separate.rightBox p' q'
    exact ⟨_,s,v,Nat.lt_trans w''' (Nat.lt_trans w'' (Nat.lt_trans w' t'))⟩

theorem independent (list : ListOK c)
    (miss : ∀ x, ¬ accept (raw t H (box z x))) :
    Infinite (Shorten.fn (second c t H z)) := by
  apply Shorten.infiniteOnStates .refl
  intro i j k R l r
  rw [secondOut] at l r
  exact shrink list miss (fun d => k (witnessDistinct _ _ (by rw [(app.inj d).2]; exact .refl))) l r

theorem many (list : ListOK c) (e : ∀ t, P t ↔ Beta (a ·ₗ t) (b ·ₗ t))
    (closed : ClosedUnder P) (p : Fixed (G ·ₗ u) z) (d : ¬ P (box u z)) :
    ∃ f : Nat → Closed, (∀ i, Fiber (row (classifier c) a b G u) z (f i)) ∧
      ∀ i j, Beta (f i) (f j) → i = j := by
  let t := stamp a b u
  let H := row (classifier c) a b G u
  have miss : ∀ x, ¬ accept (raw t H (box z x)) := by
    intro x h
    exact d (closed (boxCongr .refl (fstBox _ _)) ((readFrame e _ _ _ _).mp h).2)
  obtain ⟨f,l,r⟩ := independent list miss
  refine ⟨fun i => box z (f i),fun i => ⟨?_,fstBox _ _⟩,fun i j h => r i j (project h).2⟩
  have opened : Beta (Shorten.fn (second c t H z) ·ₗ f i)
      (Shorten.out (second c t H z) (f i)) := .root
  rw [secondOut] at opened
  exact (action _ _ _ _ _ _).trans (boxCongr
    ((Beta.app .refl (fstBox _ _)).trans p) (Beta.root.trans (opened.symm.trans (l i))))

end AtCommand
#print axioms AtCommand.existsList
#print axioms AtCommand.independent
#print axioms AtCommand.many
namespace AtCommand
open FrontierResearch T Histories Stages Recurrence
open JointImages Block Test Lift
open Injective (box fst boxCongr subBox project lift unfoldLift fstBox OneToOne)
open DeedBox.Missed (ClosedUnder Listed listClosed listSearch)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {P : Closed → Prop} {C a b G u v x y z k Q R A B : Closed}

structure Result (P : Closed → Prop) (G k Q : Closed) : Prop where
  lower : ∀ {u x}, Fixed (Q ·ₗ u) x → Fixed (G ·ₗ u) (fst x)
  allValues : ∀ {u z}, Fixed (G ·ₗ u) z → ∃ x, Fiber (Q ·ₗ u) z x
  accepted : ∀ {u z}, Fixed (G ·ₗ u) z → P (box u z) →
    ∀ x, Fiber (Q ·ₗ u) z x ↔ Beta x (box z k)
  rejected : ∀ {u z}, Fixed (G ·ₗ u) z → ¬ P (box u z) →
    ∃ f : Nat → Closed, (∀ i, Fiber (Q ·ₗ u) z (f i)) ∧ ∀ i j, Beta (f i) (f j) → i = j
  collision : ∀ u v x y, Beta (Q ·ₗ u ·ₗ x) (Q ·ₗ v ·ₗ y) ↔
    Beta x y ∧ (Beta u v ∨ Active P Q u x ∧ Active P Q v y)

theorem realizes {c : Stages.Data} (list : ListOK c)
    (e : ∀ t, P t ↔ Beta (a ·ₗ t) (b ·ₗ t)) (closed : ClosedUnder P) (G : Closed) :
    Result P G (mark (classifier c)) (familyOf (classifier c) a b G) where
  lower := fun h => down ((Spectrum.fixedCongr (applyFamily _ _ _ _ _) .refl).mp h)
  allValues := by
    intro u z p
    obtain ⟨x,q,g⟩ := onto (classifier c) a b p
    exact ⟨x,(Spectrum.fixedCongr (applyFamily _ _ _ _ _) .refl).mpr q,g⟩
  accepted := by
    intro u z p d x
    exact (and_congr (Spectrum.fixedCongr (applyFamily _ _ _ _ _) .refl) Iff.rfl).trans
      (one list.exactOn e closed p d x)
  rejected := by
    intro u z p d
    obtain ⟨f,l,r⟩ := many list e closed p d
    exact ⟨f,fun i => ⟨(Spectrum.fixedCongr (applyFamily _ _ _ _ _) .refl).mpr
      (l i).1,(l i).2⟩,r⟩
  collision := joint list.exactOn e G

theorem universal : ∃ k : Closed, ∀ P : Closed → Prop, Search P → ClosedUnder P →
    ∀ G, ∃ Q, Result P G k Q := by
  obtain ⟨c,h⟩ := existsList
  refine ⟨mark (classifier c),fun P s p G => ?_⟩
  obtain ⟨a,b,e⟩ := Main.equation s p
  exact ⟨_,realizes h e p G⟩

namespace Result
variable (h : Result P G k Q)
include h

theorem inj (u : Closed) : OneToOne (Q ·ₗ u) :=
  fun x y g => ((h.collision u u x y).mp g).1

theorem no (p : Fixed (G ·ₗ u) z) (n : ¬ P (box u z)) : Infinite (Q ·ₗ u) := by
  obtain ⟨f,l,r⟩ := h.rejected p n
  exact ⟨f,fun i => (l i).1,r⟩

theorem yes (p : ∀ z, Fixed (G ·ₗ u) z → P (box u z)) (x : Closed) :
    Fixed (Q ·ₗ u) x ↔ ∃ z, Fixed (G ·ₗ u) z ∧ Beta x (box z k) := by
  constructor
  · intro l
    have d := h.lower l
    exact ⟨_,d,(h.accepted d (p _ d) x).mp ⟨l,.refl⟩⟩
  rintro ⟨z,l,r⟩
  exact ((h.accepted l (p _ l) x).mpr r).1

end Result

def readFirst (P : Closed → Prop) (x : Closed) := P (fst x)

theorem firstSearch (s : Search P) : Search (readFirst P) := by
  obtain ⟨f,b,h⟩ := s
  exact ⟨fun t d => f (firstD t) d,b.two (fstBuild (.left .input)) (.right .input),
    fun x => h (fst x)⟩

theorem firstClosed (s : ClosedUnder P) : ClosedUnder (readFirst P) :=
  fun e h => s (.app e .refl) h

theorem firstBox (s : ClosedUnder P) (u z : Closed) :
    readFirst P (box u z) ↔ P u :=
  ⟨s (fstBox _ _),s (fstBox _ _).symm⟩

/-- At each selected command keep exactly the old fixed classes with
    a common marker. Else produce infinitely many in each old fibre. -/
theorem install : ∃ k : Closed, ∀ P : Closed → Prop, Search P → ClosedUnder P →
    ∀ G, ∃ Q, (∀ u, OneToOne (Q ·ₗ u)) ∧
      (∀ u, P u → ∀ x, Fixed (Q ·ₗ u) x ↔ ∃ z, Fixed (G ·ₗ u) z ∧ Beta x (box z k)) ∧
      (∀ u, ¬ P u → Infinite (Q ·ₗ u)) ∧
      ∀ u v x y, Beta (Q ·ₗ u ·ₗ x) (Q ·ₗ v ·ₗ y) ↔
        Beta x y ∧ (Beta u v ∨ P u ∧ P v ∧ Fixed (Q ·ₗ u) x ∧ Fixed (Q ·ₗ v) y) := by
  obtain ⟨k,q⟩ := universal
  refine ⟨k,fun P s p G => ?_⟩
  obtain ⟨Q,h⟩ := q _ (firstSearch s) (firstClosed p) G
  refine ⟨Q,h.inj,fun u t => h.yes (fun z _ => (firstBox p u z).mpr t),?_,?_⟩
  · intro u n
    exact h.no (pointFixed _) (fun r => n ((firstBox p u _).mp r))
  intro u v x y
  rw [h.collision]
  unfold Active
  rw [firstBox p,firstBox p]
  exact and_congr Iff.rfl (or_congr Iff.rfl
    ⟨fun t => ⟨t.1.2,t.2.2,t.1.1,t.2.1⟩,fun t => ⟨⟨t.2.2.1,t.1⟩,t.2.2.2,t.2.1⟩⟩)

end AtCommand
#print axioms AtCommand.universal
#print axioms AtCommand.install
namespace AtCommand
open FrontierResearch T Histories Recurrence
open Injective (box fst boxCongr subBox project lift unfoldLift fstBox OneToOne)
open DeedBox.Missed (ClosedUnder Listed listClosed listSearch)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {P : Closed → Prop} {C a b G u v x y z k Q R A B : Closed}

def pre (G : Closed) := lam (ren some G ·ₗ fst (var none))

theorem preApp (G x y : Closed) : Beta (pre G ·ₗ box x y) (G ·ₗ x) := by
  apply Beta.trans Beta.root
  rw [sub,cancel]
  apply Beta.app .refl
  change Beta (fst _) _
  exact fstBox _ _

def Both (A B x : Closed) := Beta x A ∨ Beta x B

theorem twoList (A B x : Closed) : Listed [A,B] x ↔ Both A B x := by
  simp [Listed,Both,or_and_right,exists_or]

structure Strong (Q A B : Closed) : Prop where
  rows : Spectrum.Rows Q A B
  allInj : ∀ u, OneToOne (Q ·ₗ u)
  others : ∀ u, ¬ Both A B u → Infinite (Q ·ₗ u)
  joint : ∀ u v x y, Beta (Q ·ₗ u ·ₗ x) (Q ·ₗ v ·ₗ y) ↔
    Beta x y ∧ (Beta u v ∨ Beta x B ∧ Both A B u ∧ Both A B v)

theorem atEither (r : Spectrum.Rows R A B) (d : Both A B u) (p : Beta x B) :
    Fixed (R ·ₗ u) x := by
  rcases d with d|d
  · exact (Spectrum.fixedCongr (.app .refl d) .refl).mpr ((r.1.2 x).mpr (.inr p))
  · exact (Spectrum.fixedCongr (.app .refl d) .refl).mpr ((r.2 x).mpr p)

theorem double (r : Spectrum.Rows Q A B) (p : Both A B u) (q : Both A B v)
    (l : Fixed (Q ·ₗ u) x) (s : Fixed (Q ·ₗ v) y) (d : Beta x y) :
    Beta u v ∨ Beta x B := by
  rcases p with p|p
  · rcases q with q|q
    · exact .inl (p.trans q.symm)
    · exact .inr (d.trans ((r.2 y).mp ((Spectrum.fixedCongr (.app .refl q) .refl).mp s)))
  exact .inr ((r.2 x).mp ((Spectrum.fixedCongr (.app .refl p) .refl).mp l))

theorem boost (r : Spectrum.Rows R A B) :
    ∃ k Q, Strong Q (box A k) (box B k) := by
  obtain ⟨k,g⟩ := install
  let L := [box A k,box B k]
  obtain ⟨Q,inj,yes,no,joint⟩ := g (Listed L) (listSearch _) (listClosed _) (pre R)
  have f : Spectrum.Rows Q (box A k) (box B k) := by
    refine ⟨⟨fun p => r.1.1 (project p).1,fun x => ?_⟩,fun x => ?_⟩
    · rw [yes _ ((twoList _ _ _).mpr (.inl .refl))]
      constructor
      · rintro ⟨z,h,d⟩
        rcases (r.1.2 _).mp ((Spectrum.fixedCongr (preApp _ _ _) .refl).mp h) with e|e
        · exact .inl (d.trans (boxCongr e .refl))
        exact .inr (d.trans (boxCongr e .refl))
      rintro (e|e)
      · exact ⟨A,(Spectrum.fixedCongr (preApp _ _ _) .refl).mpr
          ((r.1.2 _).mpr (.inl .refl)),e⟩
      exact ⟨B,(Spectrum.fixedCongr (preApp _ _ _) .refl).mpr
        ((r.1.2 _).mpr (.inr .refl)),e⟩
    · rw [yes _ ((twoList _ _ _).mpr (.inr .refl))]
      constructor
      · rintro ⟨z,h,d⟩
        have e := (r.2 _).mp ((Spectrum.fixedCongr (preApp _ _ _) .refl).mp h)
        exact d.trans (boxCongr e .refl)
      exact fun e => ⟨B,(Spectrum.fixedCongr (preApp _ _ _) .refl).mpr
        ((r.2 _).mpr .refl),e⟩
  refine ⟨k,Q,f,inj,fun u t => no u (fun h => t ((twoList _ _ _).mp h)),fun u v x y => ?_⟩
  rw [joint]
  unfold L
  rw [twoList,twoList]
  constructor
  · rintro ⟨d,e|⟨p,q,l,s⟩⟩
    · exact ⟨d,.inl e⟩
    exact ⟨d,(double f p q l s d).imp_right (fun t => ⟨t,p,q⟩)⟩
  rintro ⟨d,e|⟨t,p,q⟩⟩
  · exact ⟨d,.inl e⟩
  exact ⟨d,.inr ⟨p,q,atEither f p t,atEither f q (d.symm.trans t)⟩⟩

theorem equivalent :
    (∃ Q A B, Spectrum.Rows Q A B) ↔ ∃ Q A B, Strong Q A B := by
  constructor
  · rintro ⟨Q,A,B,r⟩
    obtain ⟨k,Q',h⟩ := boost r
    exact ⟨Q',_,_,h⟩
  rintro ⟨Q,A,B,h⟩
  exact ⟨Q,A,B,h.rows⟩

end AtCommand
#print axioms AtCommand.boost
#print axioms AtCommand.equivalent
```
