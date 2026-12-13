import FrontierResearch.DuplicationGroups.Transfer

/-! C022 as a positive control for two axes and a negative control for
    uniform replacements that obey the *bare* canonical layer law. -/
namespace FrontierResearch.DuplicationGroups.Canonical
open T Factor BohmSeed Bohm Generator AllPoints Probes Width Stages
open FrontierResearch.Canonical (outer box inner data)
open FixedDescent.CanonicalSeeds (step program)
local infixl:70 " ·ₗ " => T.app
variable {c : Stages.Data} {m : Choices.Menu} {Y z : Closed} {i : Nat}

def pair (c : Stages.Data) (Y Z : Closed) :=
  box (lam (stage c 0 Y (item c 1 Z ·ₗ gAt c 0)))

def liftBody (a : Body) : T (Option Bool) := ren (Option.map Empty.elim) a

theorem liftSub (s : Bool → Closed) (a : Body) : sub (up s) (liftBody a) = a := by
  rw [liftBody,subRen]
  have e : (fun z : Option Empty => up s (Option.map Empty.elim z)) = var := by
    funext z
    cases z with
    | none => rfl
    | some x => nomatch x
  rw [e,subId]

def fork (c : Stages.Data) : T Bool :=
  let arg (b : Bool) := var none ·ₗ var (some b)
  box (lam (liftBody (fAt c 0) ·ₗ arg false ·ₗ
    (liftBody (fAt c 1) ·ₗ arg true ·ₗ liftBody (gAt c 1) ·ₗ liftBody (gAt c 0))))

theorem forkSub (c : Stages.Data) (Y Z : Closed) :
    sub (BohmSeed.fill Y Z) (fork c) = pair c Y Z := by
  simp only [fork,FrontierResearch.Canonical.subBox,sub,liftSub,up]
  rfl

theorem first (c : Stages.Data) (Y : Closed) :
    Beta (outer c ·ₗ Y) (pair c Y (twice c 0)) := by
  have g := ((left (reachG c) (w (Stages.index c 0))).trans (.step (finalG c 0) .refl)).red
  apply (FrontierResearch.Canonical.expose c Y).par.sound.trans
  rw [inner,outBody]
  exact packCongr (.lam (.app .refl g.sound))

theorem second (c : Stages.Data) (Y : Closed) :
    Beta (outer c ·ₗ Y) (pair c (entry c 0) Y) := by
  apply (FrontierResearch.Canonical.expose c Y).par.sound.trans
  rw [inner,outBody]
  exact packCongr (.lam (Links.advance c 0 Y).sound)

/-- Both literal entries at zero give the same class in C022. -/
theorem axesAt (m : Choices.Menu) :
    Axes (outer (data m)) (entry (data m) 0) (fork (data m)) := by
  intro X x
  have same : Beta (entry (data m) 0) (twice (data m) 0) :=
    Beta.app .refl (constApply _ _).symm
  have a := betaFill (.refl (m := X)) same (fork (data m))
  rw [forkSub,forkSub] at a
  rw [forkSub,forkSub]
  exact ⟨a.trans ((first _ _).symm.trans x),(second _ _).symm.trans x⟩

theorem readLayer (P z : Closed) (i : Nat) :
    Beta (Tail.readSeed P i (layer (compile P) i z)) (P ·ₗ Tail.readSeed P i z) := by
  simp only [Tail.readSeed,closedSelf]
  exact (readCongr (compile P) (constApply _ _)).trans (readPack _ _)

theorem fixedStep {u : Closed} (h : Fixed step u) : Choices.Fpc u := by
  have v := weaken (h.symm.trans (FixedDescent.CanonicalSeeds.asFunction _))
    (some : Empty → Option Empty)
  refine (Beta.app v .refl).trans (Beta.root.trans ?_)
  change Beta (sub (plug Choices.fresh)
    (ren (Option.map some) (Choices.fresh ·ₗ Choices.call u))) _
  rw [subRen]
  have e : (fun x : Option Empty => plug Choices.fresh (Option.map some x)) = var := by
    funext x
    cases x with
    | none => rfl
    | some x => nomatch x
  rw [e,subId]
  exact .refl

theorem bare (h : Beta z (layer (compile program) i z)) :
    Choices.Fpc (Tail.readSeed program i z) := by
  have w := (betaRead h).trans (readLayer program z i)
  exact fixedStep (unpadFixed w.symm)
where
  betaRead {x y : Closed} (u : Beta x y) :
      Beta (Tail.readSeed program i x) (Tail.readSeed program i y) :=
    .app (.app (.app u .refl) .refl) .refl

theorem noEscape (m : Choices.Menu) (k : Nat) (h : Beta z (layer (compile program) i z)) :
    ¬ Beta (FrontierResearch.Canonical.escape (data m) k)
      (Tail.readSeed program i z ·ₗ outer (data m)) :=
  FrontierResearch.Canonical.outside m k (bare h)

/-- Nevertheless one uniform term works at the full application. -/
theorem callPaint (F Y : Closed) (i : Nat) (y : Fixed F Y) :
    Beta (Tail.readSeed program i (paint (const Y)) ·ₗ F) Y := by
  have a := Tail.truncClosed program i 0 (const Y)
  exact (Beta.app a .refl).trans
    ((FixedDescent.CanonicalSeeds.iterate F Y 1).trans y)

theorem strict (m : Choices.Menu) (k i : Nat) :
    let Y := FrontierResearch.Canonical.escape (data m) k
    let z := paint (const Y)
    Beta (Tail.readSeed program i z ·ₗ outer (data m)) Y ∧
    ¬ Beta z (layer (compile program) i z) := by
  have a := callPaint _ _ i (FrontierResearch.Canonical.escapeFixed (data m) k)
  exact ⟨a,fun b => noEscape m k b a.symm⟩

end FrontierResearch.DuplicationGroups.Canonical
