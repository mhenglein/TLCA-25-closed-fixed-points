import FrontierResearch.OrdinaryInterpolation.Main
import FrontierResearch.JointImages.Block

/-! Generate the two ends of each list link on actual closed program codes.
A name of index n permits changing the tail after the first n+1 rows. -/
namespace FrontierResearch.InterpolationKernel.Print
open T Data D Histories ZeroReturn.Sequence
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E X Y Z H Q R u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (box subBox boxCongr)
local infixl:70 " ⬝ " => Data.E.ap

def cat : D → D → D
  | z, t => t
  | p a b, t => p a (cat b t)

theorem catBuild : Build (pack2 cat) := by
  apply Build.tree _ r r (fun t => p (l (l (l t))) (r (r t)))
  · exact .input
  · exact .right .input
  · exact .right .input
  · exact .pair (.left (.left (.left .input))) (.right (.right .input))
  · intro _ _ _
    rfl

def atDepth (d : D) (_ : D) := listing.word (depth d)

theorem depthBuild : Build (pack2 atDepth) := by
  apply Build.tree _ r r (fun t => listing.advance (r (r t)))
  · exact .fixed _
  · exact .right .input
  · exact .right .input
  · exact listing.nextBuild.after (.right (.right .input))
  · intro _ b _
    exact listing.step (depth b)

def nonempty (a : D) := p (l a) (r a)

def raw (d : D) := box (prog (depth (r (l d)))) (lit (nonempty (l d)))
def more (d : D) := box (prog (depth (r (l d)))) (lit (cat (nonempty (l d)) (r d)))

def term (d : D) := listing.decode (atDepth (r (l (listing.decode (r d)))) z)
def row (d : D) := nonempty (l (listing.decode (r d)))
def payload (d : D) := pick (l d) (row d) (cat (row d) (r (listing.decode (r d))))

theorem termBuild : Build term :=
  listing.decodeBuild.after (depthBuild.two
    (.right (.left (listing.decodeBuild.after (.right .input)))) (.fixed _))

theorem payloadBuild : Build payload := by
  have a : Build (fun t => listing.decode (r t)) := listing.decodeBuild.after (.right .input)
  have b : Build row := .pair (.left (.left a)) (.right (.left a))
  exact .casesD (.left .input) b (catBuild.two b (.right a))

def pair : Closed := lam (lam (box (var (some none)) (var none)))

theorem pairApply (x y : Closed) : Beta (pair ·ₗ x ·ₗ y) (box x y) := by
  apply Beta.trans (Beta.app Beta.root .refl)
  apply Beta.trans Beta.root
  rw [subBox,subBox]
  change Beta (box (sub (plug y) (ren some x)) y) _
  rw [cancel]
  exact .refl

def run (u v : Closed) : Data.E :=
  Data.E.c pair ⬝ (Data.E.c Interpret.read ⬝ (Data.E.c u ⬝ Data.E.v 0)) ⬝
    (Data.E.c v ⬝ Data.E.v 0)

theorem applyRun (a : Realizes u term) (b : Realizes v payload) (d : D) :
    Beta (fn (run u v) ·ₗ lit d) (box (Interpret.term (term d)) (lit (payload d))) := by
  apply (use1 _ _).trans
  exact (Beta.app (Beta.app .refl ((Beta.app .refl (a d)).trans
    (Interpret.readSound _))) (b d)).trans (pairApply _ _)

def key (k : Nat) := listing.decode (listing.word k)

def Prints (m : Stages.Data) :=
  ∀ k, Beta (Stages.entry m k) (raw (key k)) ∧ Beta (Stages.twice m k) (more (key k))

theorem build : ∃ m, Prints m := by
  obtain ⟨u,a⟩ := buildSound termBuild
  obtain ⟨v,b⟩ := buildSound payloadBuild
  obtain ⟨s,g⟩ := buildSound (Build.pair (.fixed z) (listing.nextBuild.after (.right .input)))
  obtain ⟨f,h⟩ := buildSound (Build.pair (.fixed (p z z)) (.right .input))
  let m : Stages.Data := ⟨fn (run u v),s,f,lit (p z (listing.word 0))⟩
  have index (i : Nat) : Beta (Stages.index m i) (lit (p z (listing.word i))) := by
    induction i with
    | zero => exact .refl
    | succ i ih =>
      rw [listing.step i]
      exact (Beta.app (Beta.refl (m := s)) ih).trans (g _)
  refine ⟨m,fun k => ?_⟩
  have e : Beta (m.d ·ₗ Stages.index m k) (lit (p (p z z) (listing.word k))) :=
    (Beta.app .refl (index k)).trans (h _)
  exact ⟨(Beta.app .refl (index k)).trans (applyRun a b _),
    (Beta.app .refl e).trans (applyRun a b _)⟩

theorem grow {m : Stages.Data} (b : Prints m) (a d t : D) (e : Beta (prog (depth d)) X) :
    Beta (Stages.classifier m ·ₗ box X (lit (p a d)))
      (Stages.classifier m ·ₗ box X (lit (p a (cat d t)))) := by
  obtain ⟨k,h⟩ := listing.covers (p (p a d) t)
  obtain ⟨l,r⟩ := b k
  rw [key,h] at l r
  apply (Beta.app .refl (boxCongr e.symm .refl)).trans
  apply (Beta.app .refl l.symm).trans
  exact (Links.realize m k).trans (Beta.app .refl (r.trans (boxCongr e .refl)))

end FrontierResearch.InterpolationKernel.Print
