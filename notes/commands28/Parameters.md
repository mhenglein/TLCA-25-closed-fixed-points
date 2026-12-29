# Bad parameters and disjoint forward paths · Lean input

28 December 2026 · [Reproduction](feedback-replay.md) · [Scope](feedback.md)

Append after Power and the body of Shape using the replay script. Extract Rays for the complete file. [Axioms](../../results/commands28/feedback/Rays.txt). The universal theorem has no external classifier hypothesis. The final path statements refer to the displayed literal construction.

SHA-256 `6a735400155526ae20a811348fc66e0b2fbffc265934b656543cf400facfcc6b`

```lean
/- Closed β only. A failed lift forces a closed injection into
   the failures of any proposed continuation through that value. -/
namespace Flyback
open FrontierResearch T Stages LiteralReturn Recurrence
open JointImages Block Test Lift AtCommand
open Injective (box fst snd boxCongr subBox project fstBox sndBox OneToOne)
open Canonical (matrix subMatrix)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α β : Type} {c : Stages.Data} {V H s u v x y z k R a b : Closed}

def frame (C V H x : T α) := box (V ·ₗ snd x ·ₗ fst x) (C ·ₗ box H x)
def body (C V H : T α) :=
  lam (frame (ren some C) (ren some V) (ren some H) (var none))
def installH (C V : Closed) :=
  point (lam (body (ren some C) (ren some V) (var none)))

theorem frameSub (σ : α → T β) (C V H x : T α) :
    sub σ (frame C V H x) = frame (sub σ C) (sub σ V) (sub σ H) (sub σ x) := by
  simp only [frame,subBox,sub,fst,snd,Factor.K,Factor.I,up,ren,const]; rfl

theorem bodySub (σ : α → T β) (C V H : T α) :
    sub σ (body C V H) = body (sub σ C) (sub σ V) (sub σ H) := by
  rw [body,sub,frameSub,BohmSeed.shift,BohmSeed.shift,BohmSeed.shift]
  rfl

theorem law (C V : Closed) : Feedback.Law V C (installH C V) := by
  intro X
  apply Beta.trans (.app (pointFixed (lam (body (ren some C) (ren some V) (var none)))).symm .refl)
  apply Beta.trans (.app Beta.root .refl)
  rw [bodySub,cancel,cancel]
  apply Beta.trans Beta.root
  rw [frameSub,cancel,cancel,cancel]
  exact .refl

def tap (c : Stages.Data) := tagged (classifier c) base
def key (c : Stages.Data) := mark (classifier c)
def packet (H s x : Closed) := raw base H (box (s ·ₗ x) x)

theorem marked (list : ListOK c) : Feedback.Collapse (tap c) (key c) := by
  intro h x d
  refine (taggedApp _ _ _).trans ((list.exactOn _ _).mpr (.inr ⟨?_,?_⟩))
  · exact (reads _ _ _).mpr ⟨d,always _⟩
  exact (reads _ _ _).mpr ⟨identFixed _,always _⟩

theorem injective (list : ListOK c) (lawH : Feedback.Law V (tap c) H) :
    OneToOne H := by
  intro x y g
  have t := (project ((lawH x).symm.trans (g.trans (lawH y)))).2
  have e := (taggedApp _ _ _).symm.trans (t.trans (taggedApp _ _ _))
  rcases (list.exactOn _ _).mp e with e|⟨l,r⟩
  · exact (project (project e).2).2
  have p := ((reads _ _ _).mp l).1
  have q := ((reads _ _ _).mp r).1
  exact p.symm.trans (g.trans q)

theorem missed (list : ListOK c) (lawH : Feedback.Law V (tap c) H)
    (n : ¬ Fixed H (box (s ·ₗ key c) (key c))) (x : Closed) :
    ¬ accept (packet H s x) := by
  intro d
  have p := ((reads _ _ _).mp d).1
  have e := (sndBox _ _).symm.trans (Feedback.fixedTail lawH (marked list) p)
  exact n ((Spectrum.fixedCongr .refl (boxCongr (.app .refl e) e)).mp p)

def arm (c : Stages.Data) (H s : Closed) : Shorten.Template :=
  matrix (w c.e) (w c.s) (w c.d) (w c.t)
    (box (w base) (box (w H) (box (w s ·ₗ var none) (var none))))

theorem unfoldArm (c : Stages.Data) (H s x : Closed) :
    Shorten.out (arm c H s) x = J c (packet H s x) := by
  rw [J,outBody]
  simp only [Shorten.out,arm,sub,subMatrix,w,cancel,subBox,Test.raw,packet]
  rfl

theorem armFixed (d : Fixed (Shorten.fn (arm c H s)) x) :
    Beta (tap c ·ₗ box H (box (s ·ₗ x) x)) x := by
  apply Beta.trans (taggedApp _ _ _)
  have e : Beta (classifier c ·ₗ packet H s x) (J c (packet H s x)) := Beta.root
  rw [←unfoldArm] at e
  exact e.trans (Beta.root.symm.trans d)

theorem fails (list : ListOK c) (lawH : Feedback.Law V (tap c) H)
    (n : ¬ Fixed H (box (s ·ₗ key c) (key c)))
    (d : Fixed (Shorten.fn (arm c H s)) x) : ¬ Fixed (V ·ₗ x) (s ·ₗ x) := by
  intro yes
  apply missed list lawH n x
  apply (reads _ _ _).mpr
  refine ⟨(lawH _).trans (boxCongr ?_ (armFixed d)),always _⟩
  exact (Beta.app (Beta.app .refl (sndBox _ _)) (fstBox _ _)).trans yes

end Flyback
#print axioms Flyback.injective
#print axioms Flyback.fails
namespace Flyback
open FrontierResearch T WeakHead Recurrence
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {b : Shorten.Template} {x y t u R : Closed}

def run (b : Shorten.Template) := Head.loop (lam b) ·ₗ Head.loop (lam b)

theorem step (b : Shorten.Template) (t : Closed) :
    Fixed (Shorten.fn b) (run b ·ₗ t) := Head.taggedFixed _ _

theorem last {p : Closed} (d : Below (p ·ₗ t) R) : ∃ q v, R = q ·ₗ v ∧ Red t v := by
  cases d with | app _ a => exact ⟨_,_,rfl,a⟩

theorem states (d : Red (run b ·ₗ t) R) :
    (∃ q v, R = q ·ₗ v ∧ Red t v) ∨ Red (Shorten.out b (run b ·ₗ t)) R := by
  let l := Head.loop (lam b)
  let a := sub Head.insert (lam b)
  have e : WeakHead.Head (run b ·ₗ t) (lam (sub (up (plug l)) a) ·ₗ t) := .left .root
  rcases Shorten.expose e d with h|h
  · exact .inl (last h)
  have f : WeakHead.Head (lam (sub (up (plug l)) a) ·ₗ t) (Shorten.out b (run b ·ₗ t)) := by
    change WeakHead.Head _ (Shorten.out b (Head.tagged (lam b) t))
    unfold Shorten.out Head.tagged
    rw [←Head.compose]
    exact .root
  rcases Shorten.expose f h with r|r
  · exact .inl (last r)
  · exact .inr r

theorem exposeBoth (n : ¬ Beta t u) (l : Red (run b ·ₗ t) R) (r : Red (run b ·ₗ u) R) :
    Red (Shorten.out b (run b ·ₗ t)) R ∧ Red (Shorten.out b (run b ·ₗ u)) R := by
  rcases states l with ⟨p,v,e,d⟩|a <;> rcases states r with ⟨q,w,f,c⟩|h
  · have eq := (app.inj (e.symm.trans f)).2
    exact (n (d.sound.trans (eq.symm ▸ c.sound.symm))).elim
  · obtain ⟨_,g,_⟩ := Shorten.binder h
    cases e.symm.trans g
  · obtain ⟨_,g,_⟩ := Shorten.binder a
    cases f.symm.trans g
  · exact ⟨a,h⟩

theorem disjoint (n : ¬ Beta t u)
    (sh : ∀ X Y : Closed, X ≠ Y → ∀ R, Red (Shorten.out b X) R →
        Red (Shorten.out b Y) R → Shorten.Smaller X Y R)
    {R : Closed} (l : Red (run b ·ₗ t) R) (r : Red (run b ·ₗ u) R) : False := by
  obtain ⟨l',r'⟩ := exposeBoth n l r
  have ne : run b ·ₗ t ≠ run b ·ₗ u := fun h => n (by rw [(app.inj h).2]; exact .refl)
  obtain ⟨_,a,d,k⟩ := sh _ _ ne R l' r'
  exact disjoint n sh a d
termination_by nodes R

theorem allTags (b : Shorten.Template)
    (sh : ∀ X Y : Closed, X ≠ Y → ∀ R, Red (Shorten.out b X) R →
        Red (Shorten.out b Y) R → Shorten.Smaller X Y R) : Injective.OneToOne (run b) := by
  intro t u e
  apply Classical.byContradiction
  intro n
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  exact disjoint n sh l r
end Flyback
#print axioms Flyback.allTags
namespace Flyback
open FrontierResearch T Stages LiteralReturn Recurrence
open JointImages Block Test Lift AtCommand
open Injective (box fst snd boxCongr subBox project fstBox sndBox OneToOne)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {c : Stages.Data} {V H s u v x y z k R a b : Closed}

theorem smaller (list : ListOK c) (lawH : Feedback.Law V (tap c) H)
    (n : ¬ Fixed H (box (s ·ₗ key c) (key c)))
    (X Y : Closed) (ne : X ≠ Y) (R : Closed)
    (l : Red (Shorten.out (arm c H s) X) R) (r : Red (Shorten.out (arm c H s) Y) R) :
    Shorten.Smaller X Y R := by
  rw [unfoldArm] at l r
  have diff : packet H s X ≠ packet H s Y :=
    fun h => ne (separateBox (separateBox (separateBox h).2).2).2
  obtain ⟨_,u,f,d⟩ := leave (Links.extract l r) diff
  obtain ⟨_,g,h,t⟩ := d
  cases u with
  | start => exact (f rfl).elim
  | first i => exact (missed list lawH n X
      (stable (h.sound.trans g.sound.symm) (list.good i).1)).elim
  | second i => exact (missed list lawH n X
      (stable (h.sound.trans g.sound.symm) (list.good i).2)).elim
  | stop =>
    obtain ⟨_,p,q,w'⟩ := TwoImages.Separate.rightBox g h
    obtain ⟨_,p',q',w''⟩ := TwoImages.Separate.rightBox p q
    obtain ⟨_,l',r',w'''⟩ := TwoImages.Separate.rightBox p' q'
    exact ⟨_,l',r',Nat.lt_trans w''' (Nat.lt_trans w'' (Nat.lt_trans w' t))⟩

def At (c : Stages.Data) (H s x : Closed) :=
  Beta (tap c ·ₗ box H (box (s ·ₗ x) x)) x

theorem bad (list : ListOK c) (lawH : Feedback.Law V (tap c) H)
    (n : ¬ Fixed H (box (s ·ₗ key c) (key c))) :
    ∃ B, OneToOne B ∧ ∀ t, At c H s (B ·ₗ t) ∧ ¬ Fixed (V ·ₗ (B ·ₗ t)) (s ·ₗ (B ·ₗ t)) := by
  exact ⟨run (arm c H s),allTags _ (smaller list lawH n),
    fun t => ⟨armFixed (step _ t), fails list lawH n (step _ t)⟩⟩

theorem crossing (list : ListOK c) (lawH : Feedback.Law V (tap c) H)
    (n : ¬ Fixed H (box (s ·ₗ key c) (key c))) (r : At c H s x) (t : At c H u y)
    (e : Beta x y) : Beta (s ·ₗ x) (u ·ₗ y) := by
  have a : Beta (classifier c ·ₗ packet H s x) (classifier c ·ₗ packet H u y) :=
    (taggedApp _ _ _).symm.trans (r.trans (e.trans (t.symm.trans (taggedApp _ _ _))))
  rcases (list.exactOn _ _).mp a with a|⟨d,_⟩
  · exact (project (project (project a).2).2).1
  exact (missed list lawH n x d).elim

theorem liftSection (list : ListOK c) (lawH : Feedback.Law V (tap c) H)
    (suc : ∀ x, At c H s x → Fixed (V ·ₗ x) (s ·ₗ x)) :
    Fixed H (box (s ·ₗ key c) (key c)) := by
  apply Classical.byContradiction
  intro n
  obtain ⟨B,_,g⟩ := bad list lawH n
  exact (g ident).2 (suc _ (g ident).1)

theorem universal :
    ∃ C k, Feedback.Collapse C k ∧ ∀ V, ∃ H, Feedback.Law V C H ∧ OneToOne H ∧
      (∀ X, Fixed H X → Fixed (V ·ₗ k) (fst X) ∧ Beta X (box (fst X) k)) ∧
      ∀ s, ¬ Fixed H (box (s ·ₗ k) k) →
        ∃ B, OneToOne B ∧ ∀ t,
          Beta (C ·ₗ box H (box (s ·ₗ (B ·ₗ t)) (B ·ₗ t))) (B ·ₗ t) ∧
          ¬ Fixed (V ·ₗ (B ·ₗ t)) (s ·ₗ (B ·ₗ t)) := by
  obtain ⟨c,h⟩ := existsList
  refine ⟨tap c,key c,marked h,fun V =>
    ⟨installH (tap c) V,law _ _,injective h (law _ _),?_,fun _ n => bad h (law _ _) n⟩⟩
  intro X p
  have r := Feedback.fixedTail (law _ _) (marked h) p
  exact ⟨(Spectrum.fixedCongr (.app .refl r) .refl).mp (Feedback.projected (law _ _) p),
    Feedback.fixedShape (law _ _) (marked h) p⟩

end Flyback
#print axioms Flyback.bad
#print axioms Flyback.crossing
#print axioms Flyback.liftSection
#print axioms Flyback.universal
namespace Flyback
open FrontierResearch T Stages LiteralReturn Recurrence
open JointImages Block Test Lift AtCommand
open Injective (box fst snd boxCongr subBox project fstBox sndBox OneToOne it)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {c : Stages.Data} {V H s u v x y z k R a b : Closed}

def Source (H X : Closed) := ∀ Y, ¬ Beta (H ·ₗ Y) X

theorem atMarker (list : ListOK c) (lawH : Feedback.Law V (tap c) H)
    (n : ¬ Fixed H (box z (key c))) : Source H (box z (key c)) := by
  intro y f
  have t := (project ((lawH _).symm.trans f)).2
  have e := (taggedApp _ _ _).symm.trans t
  have fix : Fixed H y := by
    rcases (list.exactOn _ _).mp e with a|⟨a,_⟩
    · have good : accept (raw base ident ident) :=
        (reads _ _ _).mpr ⟨identFixed _,always _⟩
      exact ((reads _ _ _).mp (stable a.symm good)).1
    exact ((reads _ _ _).mp a).1
  exact n ((Spectrum.fixedCongr .refl (fix.symm.trans f)).mp fix)

theorem atMiss (list : ListOK c) (lawH : Feedback.Law V (tap c) H)
    (n : ¬ Fixed H (box (s ·ₗ key c) (key c))) (r : At c H s x) :
    Source H (box (s ·ₗ x) x) := by
  intro y f
  have t := (project ((lawH _).symm.trans f)).2
  have q : Beta (classifier c ·ₗ packet H s x) (classifier c ·ₗ raw base H y) :=
    (taggedApp _ _ _).symm.trans (r.trans (t.symm.trans (taggedApp _ _ _)))
  rcases (list.exactOn _ _).mp q with a|⟨d,_⟩
  · have e := (project (project a).2).2
    exact missed list lawH n x ((reads _ _ _).mpr ⟨(Beta.app .refl e).trans f,always _⟩)
  exact missed list lawH n x d

theorem paths (one : OneToOne H) (p : Source H x) (q : Source H y)
    (i j : Nat) (e : Beta (it H i x) (it H j y)) : i = j ∧ Beta x y := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨rfl,e⟩
    | succ j => exact (p _ e.symm).elim
  | succ i ih =>
    cases j with
    | zero => exact (q _ e).elim
    | succ j =>
      obtain ⟨f,g⟩ := ih j (one _ _ e)
      exact ⟨congrArg Nat.succ f,g⟩

theorem familyPaths (list : ListOK c) (lawH : Feedback.Law V (tap c) H)
    (n : ¬ Fixed H (box (s ·ₗ key c) (key c))) :
    ∃ B, OneToOne B ∧ ∀ t u i j,
      Beta (it H i (box (s ·ₗ (B ·ₗ t)) (B ·ₗ t)))
        (it H j (box (s ·ₗ (B ·ₗ u)) (B ·ₗ u))) → i = j ∧ Beta t u := by
  obtain ⟨B,h,d⟩ := bad list lawH n
  refine ⟨B,h,fun t u i j e => ?_⟩
  obtain ⟨a,b⟩ := paths (injective list lawH) (atMiss list lawH n (d t).1)
    (atMiss list lawH n (d u).1) i j e
  exact ⟨a,h _ _ (project b).2⟩

end Flyback
#print axioms Flyback.atMarker
#print axioms Flyback.familyPaths
```
