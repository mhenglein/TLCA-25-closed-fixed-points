# Review of the two variations

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7773557540) · [Argument](../notes/reversal-powers.md) · Base e409cc5

## Scope and challenges

* **Counting.** The finite list may have duplicates or extra entries. It must cover every closed solution. Only the conclusion on the square of the specific driver is tested below. Neither a general lifting theorem nor a restriction on the size of the fixed set follows.
* **Parameter placement.** The first proposed falsifier had one literal application of F. Argument insertion splits the two roles through the Boolean operands, so the old failure does not refute the square assertion. In the linear test the two insertion counts can differ. Requiring equal counts without rescaling would lose cases.
* **Closed test.** An independent check of §4 confirmed that the two sets of marked sites can be combined because they denote the same rigid zero. The marked replacement has to be uniform. With different replacements in the two occurrences, T t t and E t t could leave different bits despite agreeing at every t. Only one parameter and one replacement I* are used. In particular no ω-rule enters.
* **Standard reducts.** A separate challenge to the induction in §3 required admitting nested E calls in the source. A T opening can create such a call. Erasure alone would lose the signed count, so the internal Ω bits and the effect of moving head contractions are tracked separately. Reductions of P P b need the second-half condition.
* **Survivors.** A further review checked the stronger claim for arbitrary input tuples. Normality is demanded of the endpoint tag. It excludes closed zeros hidden in that tag. Dropping this condition can fail even for the open-constancy assertion. Take B = λt x.P P x. It produces an Ω-solution for any x, and all reducts of P P x can be completed to Ω prefixes on P P x′ with x →* x′. Thus it distinguishes the normal-tag inputs X_I and X_T by cancellation at a common seed, but has arbitrary tags at its outputs. It cannot be constant on a free variable.

These are ordinary proof checks for the obstruction. The argument makes no decision about other operators at finite count.

## Literal controls

Run `python3.12 -B experiments/reversal-powers/trace.py` from the root and compare with [the counts](../results/reversal-powers/check.json). Python 3.12.4, no packages, no random choices. The [script](../experiments/reversal-powers/trace.py) implements labelled substitution. It checks erasure of all 14,776 contractions against [unlabelled substitution](../experiments/regular-separation/probe.py) with a separate [named check](../experiments/fixed-descent/control.py). The 341 towers use zero through four T calls with all pairs of internal Ω colours. The 224 tests place one extra bit at every node of a one-call term, both alone and inside a further call. Additional tests cover the Ω self-step, the two initial seed costs and the location of the identity mark. The first trace attempted to take five head steps through Ω. The last two must be taken in its operand. The corrected traces are local controls, with no bound inferred for arbitrary interleavings.

SHA-256 for the script, probe, named check and result respectively

    018d500d2e7e2e6b7526112928a70f24a6b605004f1d3c8a1d7e29648b4d48ad
    d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b
    1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f
    4fad7731632a7fc4f501bfc1748021d25dd35dd4642d2661bd48eedf1868a584

## Does the family prove collapse for the actual driver?

Lean 4.33.1 checked the following through `lake env lean --stdin` in `formal/`. The [imported family lemma](../formal/FrontierResearch/DemandedSeeds/Collision.lean) uses `Covers` at F and a closed term coding the family on every closed argument. Here `runEq` and `joinEq` check open β, `familyEq` checks the code by substitution, `stays` supplies fixedness, `reset` gives the common value and `install` removes the two identities under binders. The final statement uses the plain driver. The substitution check needed a final definitional equality after simplification. The axiom report for `square` lists `propext`, `Classical.choice` and `Quot.sound`. This test covers neither classifier inseparability nor the labelled proof.

```lean
import FrontierResearch.DemandedSeeds.Collision
namespace FrontierResearch.Turn
open T DemandedSeeds.Collision
local infixl:70 " ∙ " => T.app
variable {A B : Type}
def i : T A := lam (var none)
def l : T A := lam (lam (var (some none)))
def r : T A := lam (lam (var none))
def lift (m : T A) := ren some (ren some (ren some m))
def half (f s t : T A) := lam (lam (lam (
  lift f ∙ (var (some none) ∙
    (lift s ∙ (var (some (some none)) ∙ var (some (some none)) ∙ l ∙
     (var (some (some none)) ∙ var (some (some none)) ∙ r ∙ var none))) ∙
    (lift t ∙ var none)))))
def run (f s t b x : T A) := half f s t ∙ half f s t ∙ b ∙ x
def v (f s t x : T A) := run f s t l x
theorem runEq (f s t b x : T A) : Beta (run f s t b x)
    (f ∙ (b ∙ (s ∙ v f s t (run f s t r x)) ∙ (t ∙ x))) := by
  unfold run
  apply (Beta.app (Beta.app Beta.root .refl) .refl).trans
  simp only [half, lift, sub, BohmSeed.shift, cancel, up, plug, l, r]
  apply (Beta.app Beta.root .refl).trans
  simp only [sub, BohmSeed.shift, cancel, up, plug]
  apply Beta.root.trans
  simp only [sub, cancel, plug, v, run, half, lift, l, r]
  exact .refl

theorem joinEq (f s t x : T A) :
    Beta (v f s t x) (f ∙ (s ∙ v f s t (f ∙ (t ∙ x)))) := by
  have h (a b : T A) : Beta (l ∙ a ∙ b) a := by
    apply (Beta.app Beta.root .refl).trans
    apply Beta.root.trans
    simp only [sub, up, plug, cancel]
    exact .refl
  have e : Beta (run f s t r x) (f ∙ (t ∙ x)) :=
    (runEq ..).trans (.app .refl ((Beta.app Beta.root .refl).trans .root))
  exact (runEq ..).trans (.app .refl ((h ..).trans
    (.app .refl (.app .refl e))))

theorem vSub (f s t x : T A) (g : A → T B) :
    sub g (v f s t x) = v (sub g f) (sub g s) (sub g t) (sub g x) := by
  simp only [v,run,half,lift,l,r,sub,BohmSeed.shift,up]
  rfl

def composite (f x : T A) (s : T A) := v f i s (v f s i x)
def familyCode (f x : Closed) : Closed :=
  lam (composite (ren some f) (ren some x) (var none))
theorem familyEq (f x s : Closed) :
    Beta (familyCode f x ∙ s) (composite f x s) := by
  apply Beta.root.trans
  unfold composite
  simp only [vSub, cancel]
  exact .refl

theorem stays {f x : Closed} (h : Fixed f x) (s : Closed) :
    Fixed f (composite f x s) := by
  have e : Beta (f ∙ (s ∙ v f s i x)) (v f s i x) :=
    ((joinEq f s i x).trans (.app .refl (.app .refl
      (.app .refl ((Beta.app .refl (show Beta (i ∙ x) x from .root)).trans h))))).symm
  exact ((joinEq f i s _).trans ((show Beta (f ∙ (i ∙ _)) _ from
    .app .refl .root).trans (.app .refl (.app .refl e)))).symm

def stop : T A := lam i
theorem reset (f x : Closed) : Beta (composite f x stop) (v f i stop (f ∙ i)) := by
  exact .app .refl ((joinEq ..).trans (.app .refl .root))

theorem collapse {f x y : Closed} {xs : List Closed}
    (c : Covers f xs) (hx : Fixed f x) (hy : Fixed f y) :
    Beta (v f i i (v f i i x)) (v f i i (v f i i y)) := by
  have k {z : Closed} (p : Fixed f z) : Beta (composite f z i) (v f i stop (f ∙ i)) :=
    (family c (familyEq f z) (stays p) i stop).trans (reset f z)
  exact (k hx).trans (k hy).symm

def plain (f : T A) := lam (lam (lam (
  lift f ∙ (var (some none) ∙
    (var (some (some none)) ∙ var (some (some none)) ∙ l ∙
     (var (some (some none)) ∙ var (some (some none)) ∙ r ∙ var none)) ∙
    var none))))
def rev (f x : T A) := plain f ∙ plain f ∙ l ∙ x
theorem install (f x : T A) : Beta (v f i i x) (rev f x) := by
  have a : Beta (half f i i) (plain f) :=
    .lam (.lam (.lam (.app .refl (.app (.app .refl .root) .root))))
  exact .app (.app (.app a a) .refl) .refl
theorem square {f x y : Closed} {xs : List Closed}
    (c : Covers f xs) (hx : Fixed f x) (hy : Fixed f y) :
    Beta (rev f (rev f x)) (rev f (rev f y)) := by
  have j (x : Closed) : Beta (v f i i (v f i i x)) (rev f (rev f x)) :=
    (install ..).trans (.app .refl (install ..))
  exact (j x).symm.trans ((collapse c hx hy).trans (j y))
#print axioms square
end FrontierResearch.Turn
```
