import FrontierResearch.ZeroReturn.Search
import FrontierResearch.Directed.Project
import FrontierResearch.PairedReturn.Read
import FrontierResearch.DiagonalTest.Steps

namespace FrontierResearch.LiteralCoverage.Diagonal
open T Stages Data D Histories Factor
open Directed.Budget
open Directed.Project
open DiagonalTest.Steps
open Injective (box it)
open PairedReturn.Read (boxRed)
open OpenLabels.Wait (Zero)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

def Printed (c : Stages.Data) (Y : Closed) : Prop :=
  ∃ M, End c M ∧ Red M (box Y Y)

def boxCode (x : D) : D := p z (p (p (p z z) x) x)

theorem boxCode_correct (Y : Closed) :
    boxCode (syntaxOf Y) = syntaxOf (box Y Y) := by
  unfold boxCode Injective.box syntaxOf
  change p z (p (p (p z z) (enc Empty.elim Y)) (enc Empty.elim Y)) =
    enc Empty.elim (lam (var none ·ₗ ren some Y ·ₗ ren some Y))
  rw [enc, enc, enc, enc]
  rw [Moves.encRen Empty.elim (liftD Empty.elim) some (fun x => nomatch x)]
  rfl

def indexCode (c : Stages.Data) (d : D) : D :=
  power (syntaxOf c.s) d (syntaxOf c.t)

def entryCode (c : Stages.Data) (d : D) : D :=
  p (syntaxOf c.e) (indexCode c d)

def twiceCode (c : Stages.Data) (d : D) : D :=
  p (syntaxOf c.e) (p (syntaxOf c.d) (indexCode c d))

def endpointCode (c : Stages.Data) (d side : D) : D :=
  pick side (entryCode c d) (twiceCode c d)

def check (c : Stages.Data) (x s : D) : D :=
  EnumData.eqD (Scripts.run (l (r s)) (endpointCode c (l s) (r (r s))))
    (boxCode x)

theorem itIndex (c : Stages.Data) (k : Nat) :
    it c.s k c.t = Stages.index c k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [it, Stages.index, ih]

theorem entryCode_correct (c : Stages.Data) (d : D) :
    entryCode c d = syntaxOf (Stages.entry c (depth d)) := by
  unfold entryCode indexCode Stages.entry
  rw [powerCode, itIndex]
  rfl

theorem twiceCode_correct (c : Stages.Data) (d : D) :
    twiceCode c d = syntaxOf (Stages.twice c (depth d)) := by
  unfold twiceCode indexCode Stages.twice
  rw [powerCode, itIndex]
  rfl

theorem endpointCode_entry (c : Stages.Data) (d : D) :
    endpointCode c d z = syntaxOf (Stages.entry c (depth d)) := by
  unfold endpointCode
  rw [entryCode_correct]
  rfl

theorem endpointCode_twice (c : Stages.Data) (d : D) (a b : D) :
    endpointCode c d (p a b) = syntaxOf (Stages.twice c (depth d)) := by
  unfold endpointCode
  rw [twiceCode_correct]
  rfl

theorem search (c : Stages.Data) : Histories.Search (Printed c) := by
  have hIndex : Build (fun d : D => indexCode c d) := by
    unfold indexCode
    exact (powerBuild (syntaxOf c.s)).two .input (.fixed _)
  have hEntry : Build (fun d : D => entryCode c d) := by
    unfold entryCode
    exact (.pair (.fixed _) hIndex)
  have hTwice : Build (fun d : D => twiceCode c d) := by
    unfold twiceCode
    exact (.pair (.fixed _) (.pair (.fixed _) hIndex))
  have hEndpoint : Build (fun s : D => endpointCode c (l s) (r (r s))) := by
    unfold endpointCode
    exact .casesD (.right (.right .input))
      (hEntry.after (.left .input)) (hTwice.after (.left .input))
  have hBox : Build (fun d : D => boxCode (l d)) := by
    unfold boxCode
    exact .pair (.fixed z)
      (.pair (.pair (.pair (.fixed z) (.fixed z)) (.left .input))
        (.left .input))
  have hRun : Build (fun d : D =>
      Scripts.run (l (r (r d))) (endpointCode c (l (r d)) (r (r (r d))))) := by
    exact Scripts.runBuild.two (.left (.right (.right .input)))
      (hEndpoint.after (.right .input))
  refine ⟨check c, EnumData.eqBuild.two hRun hBox, ?_⟩
  intro Y
  constructor
  · rintro ⟨M, ⟨k, hM | hM⟩, hRed⟩
    · subst M
      obtain ⟨q, hq⟩ := Scripts.runComplete hRed
      refine ⟨p (unary k) (p q z), ?_⟩
      change EnumData.eqD (Scripts.run q (endpointCode c (unary k) z))
        (boxCode (syntaxOf Y)) = z
      rw [endpointCode_entry, depthUnary, boxCode_correct]
      exact (EnumData.eq_ok _ _).mpr hq
    · subst M
      obtain ⟨q, hq⟩ := Scripts.runComplete hRed
      refine ⟨p (unary k) (p q (p z z)), ?_⟩
      change EnumData.eqD
        (Scripts.run q (endpointCode c (unary k) (p z z)))
        (boxCode (syntaxOf Y)) = z
      rw [endpointCode_twice, depthUnary, boxCode_correct]
      exact (EnumData.eq_ok _ _).mpr hq
  · rintro ⟨s, hs⟩
    cases q : r (r s) with
    | z =>
      let M := Stages.entry c (depth (l s))
      obtain ⟨Z, hZ, hcode⟩ := Scripts.runSound (l (r s)) M
      have ht : endpointCode c (l s) (r (r s)) = syntaxOf M := by
        rw [q, endpointCode_entry]
      have heq := (EnumData.eq_ok _ _).mp hs
      have heq' : Scripts.run (l (r s)) (syntaxOf M) = boxCode (syntaxOf Y) := by
        rw [← ht]
        exact heq
      have hZY : syntaxOf Z = syntaxOf (box Y Y) := by
        rw [← hcode, heq', boxCode_correct]
      have hEq : Z = box Y Y :=
        syntaxInj hZY
      subst Z
      exact ⟨M, ⟨depth (l s), Or.inl rfl⟩, hZ⟩
    | p a b =>
      let M := Stages.twice c (depth (l s))
      obtain ⟨Z, hZ, hcode⟩ := Scripts.runSound (l (r s)) M
      have ht : endpointCode c (l s) (r (r s)) = syntaxOf M := by
        rw [q, endpointCode_twice]
      have heq := (EnumData.eq_ok _ _).mp hs
      have heq' : Scripts.run (l (r s)) (syntaxOf M) = boxCode (syntaxOf Y) := by
        rw [← ht]
        exact heq
      have hZY : syntaxOf Z = syntaxOf (box Y Y) := by
        rw [← hcode, heq', boxCode_correct]
      have hEq : Z = box Y Y :=
        syntaxInj hZY
      subst Z
      exact ⟨M, ⟨depth (l s), Or.inr rfl⟩, hZ⟩

def Diagonal (c : Stages.Data) : Prop :=
  ∀ X, Beta (cell c X X) (cell c ident ident)

theorem notIdentity {R : Closed} (z : OpenLabels.Wait.Zero R) : ¬ Beta R ident := by
  intro h
  obtain ⟨Z, p, q⟩ := churchRosser.mp h
  have e : Z = ident := Rigid.eq (normalRigid (m := (ident : Closed)) rfl) q
  exact z _ (e ▸ p)

theorem printed {c : Stages.Data} (d : Diagonal c) {X : Closed}
    (n : ¬ Beta X ident) :
    ∃ M u v, End c M ∧ Red M (box u v) ∧ Red X u ∧ Red X v := by
  obtain ⟨_, p⟩ := compareIff.mp (d X)
  obtain ⟨M, k, _, t, r⟩ := project p
  obtain ⟨u, v, rfl, l, h⟩ := boxRed (erase t)
  rcases k with rfl | w
  · obtain ⟨_, _, q, g, _⟩ := boxRed r
    obtain ⟨rfl, rfl⟩ := LiteralReturn.separateBox q
    exact (n (l.sound.trans g.sound.symm)).elim
  · exact ⟨M, u, v, w, r, l, h⟩

theorem zeroPrinted {c : Stages.Data} (d : Diagonal c) {R : Closed}
    (z : OpenLabels.Wait.Zero R) : ∃ Y, Red R Y ∧ Printed c Y := by
  obtain ⟨M, u, v, e, p, q, r⟩ := printed d (notIdentity z)
  obtain ⟨Y, j, k⟩ := churchRosser.mp (q.sound.symm.trans r.sound)
  have b : Red (box u v) (box Y Y) := by
    unfold Injective.box
    exact .lam (.app (.app .refl (j.map (fun t => t.rename some)))
      (k.map (fun t => t.rename some)))
  exact ⟨Y, q.trans j, ⟨M, e, p.trans b⟩⟩

theorem zero (c : Stages.Data)
    (d : ∀ X, Beta (cell c X X) (cell c ident ident)) :
    ∀ R, OpenLabels.Wait.Zero R → ∃ Y, Red R Y ∧ Printed c Y := by
  intro R z
  exact zeroPrinted d z

end FrontierResearch.LiteralCoverage.Diagonal
