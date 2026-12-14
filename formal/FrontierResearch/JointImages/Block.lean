import FrontierResearch.DeedBox.Missed
import FrontierResearch.Links

/-! A one-block instance of the partition construction from a search.
    The program tests a certificate on syntax decoded from the index. -/
namespace FrontierResearch.JointImages.Block
open T Data D E Histories
open DeedBox.Missed (ClosedUnder)
local infixl:70 " ·ₗ " => T.app
local infixl:70 " ⬝ " => E.ap
set_option autoImplicit false
variable {P : Closed → Prop} {u v x y C : Closed} {test : D → D}

def chooseBody (c₀ u : Closed) : E :=
  Data.test (c c₀ ⬝ E.v 0) ⬝ (c Interpret.read ⬝ first (E.v 0)) ⬝ c u

def choice (c₀ u : Closed) := fn (chooseBody c₀ u)

theorem success (h : Realizes C test) (u : Closed) {d : D} (e : test d = z) :
    Beta (choice C u ·ₗ lit d) (Interpret.term (l d)) := by
  let w := consEnv (lit d) base
  have a : Beta (value w (E.v 0)) (lit d) := .refl
  have b := compute h a
  rw [e] at b
  apply (use1 (chooseBody C u) _).trans
  apply (chooseZ b _ _).trans
  exact (Beta.app .refl (firstValue a)).trans (Interpret.readSound _)

theorem fallback (h : Realizes C test) (u : Closed) {d a b : D} (e : test d = p a b) :
    Beta (choice C u ·ₗ lit d) u := by
  let w := consEnv (lit d) base
  have i : Beta (value w (E.v 0)) (lit d) := .refl
  have j := compute h i
  rw [e] at j
  apply (use1 (chooseBody C u) _).trans
  exact chooseP j _ _

theorem menu (s : Search P) (t : ClosedUnder P) (g : P u) :
    ∃ m : Stages.Data, (∀ k, P (Stages.entry m k)) ∧
      (∀ k, Beta (Stages.twice m k) (Stages.entry m 0)) ∧
      ∀ x, P x → ∃ k, Beta (Stages.entry m k) x := by
  obtain ⟨f,b,h⟩ := s
  let check := fun d => f (syntaxOf (Interpret.term (l d))) (r d)
  have k : Build check :=
    b.two (Interpret.codeBuild.after (.left .input)) (.right .input)
  obtain ⟨c₀,hc⟩ := buildSound k
  obtain ⟨d₀,hd⟩ := buildSound EnumData.decodeBuild
  obtain ⟨s₀,hs⟩ := buildSound EnumData.nextBuild
  let e := c (choice c₀ u) ⬝ (c d₀ ⬝ E.v 0)
  let m : Stages.Data := ⟨fn e,s₀,const (lit z),lit z⟩
  have index (i : Nat) : Beta (Stages.index m i) (lit (EnumData.word i)) := by
    induction i with
    | zero => exact .refl
    | succ i ih => exact (Beta.app (Beta.refl (m := s₀)) ih).trans (hs _)
  have run (i : Nat) :
      Beta (Stages.entry m i) (choice c₀ u ·ₗ lit (EnumData.decode (EnumData.word i))) :=
    (Beta.app .refl (index i)).trans ((use1 e _).trans (.app .refl (hd _)))
  refine ⟨m,?_,fun i => Beta.app .refl (constApply _ _),?_⟩
  · intro i
    let d := EnumData.decode (EnumData.word i)
    cases a : check d with
    | z => exact t ((run i).trans (success hc u a)).symm ((h _).mpr ⟨_,a⟩)
    | p _ _ => exact t ((run i).trans (fallback hc u a)).symm g
  intro x hx
  obtain ⟨d,w⟩ := Interpret.covers x
  obtain ⟨cert,j⟩ := (h _).mp (t w.symm hx)
  obtain ⟨i,r⟩ := EnumData.covers (p d cert)
  have a := run i
  rw [r] at a
  exact ⟨i,a.trans ((success hc u (d := p d cert) j).trans w)⟩

def Exact (P : Closed → Prop) (C : Closed) := ∀ x y : Closed,
  Beta (C ·ₗ x) (C ·ₗ y) ↔ Beta x y ∨ P x ∧ P y

theorem partition (s : Search P) (t : ClosedUnder P) (g : P u) : ∃ C, Exact P C := by
  obtain ⟨m,all,r,h⟩ := menu s t g
  let C := Stages.classifier m
  have member {x} (d : P x) : Beta (C ·ₗ x) (C ·ₗ Stages.entry m 0) := by
    obtain ⟨k,e⟩ := h x d
    exact (Beta.app .refl e.symm).trans ((Links.realize m k).trans (.app .refl (r k)))
  refine ⟨C,fun x y => ⟨?_,?_⟩⟩
  · intro e
    apply Links.least (D := fun x y => Beta x y ∨ P x ∧ P y) Or.inl
      (fun d => d.imp Beta.symm And.symm) _ _ e
    · intro a b c l r
      rcases l with l|l <;> rcases r with r|r
      · exact .inl (l.trans r)
      · exact .inr ⟨t l.symm r.1,r.2⟩
      · exact .inr ⟨l.1,t r l.2⟩
      · exact .inr ⟨l.1,r.2⟩
    exact fun k => .inr ⟨all k,t (r k).symm (all 0)⟩
  rintro (e|⟨a,b⟩)
  · exact .app .refl e
  exact (member a).trans (member b).symm

end FrontierResearch.JointImages.Block
