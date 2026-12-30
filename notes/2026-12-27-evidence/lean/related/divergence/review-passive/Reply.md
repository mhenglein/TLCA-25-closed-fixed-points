# Reply.lean

Historical Lean input for related/divergence/review-passive. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean

/- Extra risks, appended to Guard.lean. Is the impossible reply valid with
   exactly one open variable on each side? Does a single closed program
   realize the metalevel out operation on all closed inputs? -/
namespace FrontierResearch.Passive.Audit
open T Factor BohmSeed Bohm OpenLabels.Wait
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app
abbrev O := T (Option Empty)
def liftC (t : Closed) : O := ren some t

theorem inst {A B : Type} {s t : T A} (d : Beta s t) (f : A → T B) :
    Beta (sub f s) (sub f t) := by
  obtain ⟨u,l,r⟩ := churchRosser.mp d
  exact churchRosser.mpr ⟨sub f u, l.map (fun p => p.subst (fun _ => .refl _)),
    r.map (fun p => p.subst (fun _ => .refl _))⟩

theorem pushConst {A B : Type} (f : A → T B) (t : T A) :
    sub f (const t) = const (sub f t) := by
  rw [const,sub,shift]
  rfl

def drive (h m : Closed) := lam (liftC h ·ₗ (liftC m ·ₗ var none))
def responseBody (a m v : Closed) := lam
  (liftC v ·ₗ liftC (const (m ·ₗ a)) ·ₗ const (liftC m ·ₗ var none))

theorem diagonal {a h m v w u t : Closed}
    (fix : Beta (h ·ₗ (m ·ₗ a)) a)
    (left : Beta (liftC v ·ₗ var none ·ₗ liftC w) (liftC h ·ₗ (var none ·ₗ liftC u)))
    (right : Beta (liftC v ·ₗ liftC w ·ₗ var none) (liftC h ·ₗ (var none ·ₗ liftC t)))
    (reply : Beta w (const (m ·ₗ point (responseBody a m v)))) :
    Beta a (point (drive h m)) := by
  have l := inst left (plug (const (m ·ₗ a)))
  simp only [sub,liftC,cancel,plug] at l
  have hit : Beta (point (responseBody a m v)) a := by
    apply Beta.trans (pointFixed _).symm
    apply Beta.trans Beta.root
    simp only [sub,liftC,pushConst,cancel,plug]
    exact (.trans (.app .refl reply.symm) (l.trans
      ((Beta.app .refl (constApply _ _)).trans fix)))
  have eq := reply.trans (constCongr (Beta.app .refl hit))
  have r := inst right (fun _ => const (liftC m ·ₗ var none))
  have subLift (x : Closed) (f : Option Empty → O) : sub f (liftC x) = liftC x := by
    rw [liftC,subRen,renAsSub]
    congr 1
    funext y
    cases y
  simp only [sub,subLift] at r
  have b : Beta (responseBody a m v) (drive h m) := by
    apply Beta.lam
    apply Beta.trans (.app (.app .refl (weaken eq.symm some)) .refl)
    exact r.trans (.app .refl (constApply _ _))
  have d : Beta (delta (responseBody a m v)) (delta (drive h m)) :=
    .lam (.app (weaken b some) .refl)
  exact hit.symm.trans (.app d d)

def uniform (l h w : Closed) : Closed :=
  let a : T (Option (Option Empty)) := packet (var (some none)) (var none)
  lam (lam (closedIn l ·ₗ (closedIn w ·ₗ seed (closedIn (block h w)) a)))

theorem program (l h w q x : Closed) :
    Beta (uniform l h w ·ₗ q ·ₗ x) (out l h w q x) := by
  apply Beta.trans (Beta.app Beta.root .refl)
  simp only [sub,closedSub,seed,packet,Injective.subBox,up,plug]
  apply Beta.trans Beta.root
  simp only [sub,closedSub,closedSelf,Injective.subBox,plug,cancel]
  exact .refl

theorem survives {h w t : Closed} (z : Zero w) (g : Gap h w) (s : Strict h w)
    (e : Beta t w) : Zero t ∧ Gap h t ∧ Strict h t := by
  obtain ⟨y,d⟩ := g
  refine ⟨zBeta e z,⟨y,fun u j => d u (j.trans (.app .refl (.app e .refl)))⟩,?_⟩
  intro l r i j a b p hl hr ui vj
  exact s hl hr (ui.trans e) (vj.trans e)

#print axioms diagonal
#print axioms program
#print axioms survives
end FrontierResearch.Passive.Audit

```
