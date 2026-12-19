# Checking finite counts and size bounds

19 December 2026 · [Argument](../notes/finite-index.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7865567115) · Base `338d322ca15e63bf7fcd87cf4b8b30b4fdf89311`

The disjoint [census update](../notes/census-13.md) advanced the branch to `7b8365c5ddbd4c2f74c8409be9e345c4ee32bcf7` during review. No part of the size or computability argument uses its results.

## Proof checks

* **Size.** The two fixed-point projections hold even if the input has no normal form. The power used for a halting time t has t+1 factors. In the size estimate, bracket abstraction is done once on the fixed program. The bit string contributes one fixed application block per bit before the [linear supply](../research/approaches/A043.md#2-two-copies-supply-as-many-leaves-as-needed). Recompiling a variable-size λ-program by general bracket abstraction could lose this bound. The maximum is cumulative. No padding to an exact node count was assumed.
* **Oracles.** The decision from a bound requires a total value even on infinite rows. An independent check confirmed (2), (R) ⇒ (L) and the simultaneous avoidance argument. For this last argument the predicate is reduced to an index set of c.e. sets before applying self-reference. In particular one cannot simply replace the target by a set of syntax codes lacking this invariance. The second level uses cofinite c.e. sets. A table with primitive recursive terms and no bound on fixedness proofs is outside test 3 of §3.
* **Inputs.** The open identity-phase solution in the stopping printers has a common reduct with the operator applied to it. This is enough for an open proof. No pointwise-to-open inference is made. One total effective map with all its values fixed on closed inputs is covered at the higher level.

* **Index dependence.** A second independent reading checked the two branches of §4, the omission example and the lack of a computable sequence on selected infinite rows. It supplied the exact criterion in §5 and proposed using a normal-generator list to exclude decoding. In §6 the bound applies to the first field. Two distinct joint answers have different first fields. A single joint answer and some unrelated output could have the same first field.
* **Cofinality.** The replacement for the tag program uses D₀, obtained by reducing I t under the binders. A literal D₀ D₀ V has no redex consuming V until its immediate operator unfolds. The two head steps therefore extend a full development when the old redexes in V are developed too. An independent rereading of §6 checked the change of generators and the cofinality argument. Finitely many payloads in one finished forest can be normalized without advancing any other levels. The outer letter occurs free in the two generator redex forms even under the outer binder.

## Focused replay

From `formal/` with the repository dependencies available, pass the block below to `lake env lean --stdin` with one thread. The five checks are the exact fixed set of the product on actual terms, the waiting estimate, fixedness and cancellation of the Ω tags, and the propositional step after the self-referential predicate has been obtained. The last check uses `price` for a passed threshold. The individual checks passed. The axiom reports for them and the imported [joint theorem](../formal/FrontierResearch/JointImages/Main.lean) use only the standard Lean axioms printed by Lean, with none for the numerical comparison. No computability theorem or entire census was formalized here.

```lean
import FrontierResearch.JointImages.Main
import FrontierResearch.Contexts
import FrontierResearch.ClosedChoices.Orbit
open FrontierResearch
open FrontierResearch.Injective (box fst snd fstBox sndBox it)
local infixl:70 " ·ₗ " => T.app
open T
namespace FiniteIndex
def prodTerm (f g : Closed) : Closed :=
  lam (box (ren some f ·ₗ fst (var none)) (ren some g ·ₗ snd (var none)))

theorem unfoldPair (f g x : Closed) :
    Beta (prodTerm f g ·ₗ x) (box (f ·ₗ fst x) (g ·ₗ snd x)) := by
  refine Beta.root.trans ?_
  rw [Injective.subBox,sub,sub,cancel,cancel]
  have l : fst (var none : T (Option Empty)) = var none ·ₗ ren some (Factor.K : Closed) := rfl
  have r : snd (var none : T (Option Empty)) =
      var none ·ₗ ren some (const Factor.I : Closed) := rfl
  rw [l,r,sub,sub,cancel,sub,cancel]
  exact .refl

theorem exactPair (f g x : Closed) :
    Fixed (prodTerm f g) x ↔ ∃ a b, Fixed f a ∧ Fixed g b ∧ Beta x (box a b) := by
  constructor
  · intro h
    have eq := h.symm.trans (unfoldPair f g x)
    have l : Fixed f (fst x) := ((Beta.app eq .refl).trans (fstBox _ _)).symm
    have r : Fixed g (snd x) := ((Beta.app eq .refl).trans (sndBox _ _)).symm
    exact ⟨_,_,l,r,eq.trans (Injective.boxCongr l r)⟩
  · rintro ⟨a,b,u,v,e⟩
    apply (Spectrum.fixedCongr (F := prodTerm f g) .refl e).mpr
    exact (unfoldPair _ _ _).trans (Injective.boxCongr
      ((Beta.app .refl (fstBox a b)).trans u)
      ((Beta.app .refl (sndBox a b)).trans v))

theorem timeTest {t n b : Nat} (hn : 2 ≤ n) (hb : n^(t+1) ≤ b) : t < b :=
  Nat.lt_trans (Nat.lt_succ_self t) (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.le_trans (Nat.pow_le_pow_left hn _) hb))

abbrev tag (x : Closed) := ClosedChoices.Orbit.run Factor.omegaTerm ident x
theorem tagFixed (x : Closed) : Fixed Factor.omegaTerm (tag x) := by
  have a : Beta (ident ·ₗ x) x := .root
  exact (ClosedChoices.Orbit.one _ _ _).trans
    (.app .refl (ClosedChoices.Orbit.congr _ _ a)) |>.symm

theorem tagInj (x y : Closed) (h : Beta (tag x) (tag y)) : Beta x y := by
  have id (n : Nat) (z : Closed) : Beta (it ident n z) z := by
    induction n with
    | zero => exact .refl
    | succ n ih => exact Beta.root.trans ih
  obtain ⟨n,d⟩ := (ClosedChoices.Orbit.merge Address.omegaInert).mp h
  exact (id n x).symm.trans (d.trans (id n y))

theorem avoid {source finite certificate price : Prop}
    (sound : certificate → ¬finite) (large : ¬finite → price)
    (diag : finite ↔ certificate ∨ source ∧ price) :
    ¬certificate ∧ (finite ↔ source) ∧ price := by
  have nc : ¬certificate := fun c => sound c (diag.mpr (.inl c))
  have p : price := by
    by_cases f : finite
    · exact ((diag.mp f).resolve_left nc).2
    · exact large f
  exact ⟨nc, ⟨fun f => ((diag.mp f).resolve_left nc).1,
    fun s => diag.mpr (.inr ⟨s,p⟩)⟩,p⟩

#print axioms exactPair
#print axioms timeTest
#print axioms tagFixed
#print axioms tagInj
#print axioms avoid
#print axioms JointImages.Main.universal
end FiniteIndex
```

## Closed redexes

Append this block to the first. It checks the observation criterion used in §6. It passed with `propext` and `Quot.sound`. The cofinal forest and tag calculations applying it are ordinary arguments.

```lean
open FrontierResearch
open T Recurrence BohmSeed
namespace FiniteIndex
def light (k : Nat) {A : Type} : T A → Prop
  | var _ => True
  | lam u => light k u
  | app x y =>
    (∀ (p : T (Option Empty)) (q : Closed),
      app x y = ren Empty.elim (app (lam p) q) → nodes (app x y) ≤ k) ∧
    light k x ∧ light k y

theorem avoidsSeed {A : Type} {m : T A} {k i : Nat} (e : Factor.Program)
    (h : light k m) (l : k ≤ i) : Lacks e i m := by
  induction m with
  | var => trivial
  | lam p ih => exact ih h
  | @app B x y u v =>
    rw [light] at h
    refine ⟨fun a => ?_,u h.2.1,v h.2.2⟩
    have a' : app x y = ren Empty.elim (seed e i) :=
      a.trans (seedRen e i Empty.elim).symm
    have b := h.1 _ _ a'
    rw [a] at b
    exact Nat.not_lt_of_le (Nat.le_trans b l) (seedLarge e i)

theorem observation {F H Z W : Closed} {k : Nat} (s : Contexts.Separates F H)
    (z : Fixed F Z) (v : Beta (app H Z) W)
    (h : ∀ y, Red W y → ∃ u, Red y u ∧ light k u) : Infinite F := by
  apply Contexts.alongSequence s z v (fun i => k+i) (fun _ _ => Nat.add_left_cancel)
  intro i y r
  obtain ⟨u,d,a⟩ := h y r
  exact ⟨u,d,avoidsSeed _ a (Nat.le_add_right ..)⟩
#print axioms observation
end FiniteIndex
```
