# Checks for symmetric paths

19 December 2026 · [Argument](../notes/symmetric-pins.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7862537707) · Base `b511f1b982fdbd66966f84a5a91c61920f2bc67d`

## Proof checks

* The [previous construction](../notes/selector-blocks.md#1-four-waiting-programs) uses different solutions on its two sides. A direct fourth slot fails. For example if one side needs a and b in positions 1 and 3, the opposite reading needs t in both. At least one of those two earlier comparisons would already have to distinguish the readings in a computation relying on earlier resolved children. The new proof uses **the same** H at two ordered lists of parameters. The two inner calls exchange places as terms, with no need to finish a child evaluation first.
* Two independent checks of the six positions agreed on the unfolding and the argument via the square of the tolerance. For the explicit midpoint in §1 the tuples are (a,p,b,p), (a,q,q,p), (p,b,p,a). Each of the two successive changes uses only the three undirected edges. The term at the end of the Lean proof composes the gates on exactly these changes and their reversals.
* The simultaneous construction uses 2k+1 edges per row for k moves. The swapped indices are **pairs** of positions of the same row, including its two ends. Each program uses all the selected rows. In the proof of failure all selected rows receive their replies in one joint event. An unselected row has no role in the step lists, although its terms may occur as constants in the programs. The proof does not require a specified row's distance to stay large when arbitrary other rows supply edges. Independent review confirmed the row indices and that a lower bound at a removal survives all later removals.
* For powers of relations the shortest distance between connected points becomes ⌈L/j⌉, by grouping a path and by expanding each new step. The strict bound L > n(n−1) ensures this integer equals n with the selected j. Keeping just the new path's edges can increase distances. Only the lower bounds and the selected equality are needed. A separate check of the history search confirmed it needs the **first** success and no distinctness across columns.
* The no-abstraction assumption on the open product is necessary for the subgroup conclusion. For p(x,y) = λz.x(y z), take the image of h(x) = λz.x z. This is a closed retract and p is associative by β. Its unit is I. Inside it take e = λa b c.a b c and s = λa b c.a c b. Both are unchanged by h, they are different normal forms and e²=e, es=se=s, s²=e. This is a subgroup with its own identity e. The open p(x,y) is already an abstraction.
* In the comparison for (3), the β proofs providing the split product programs are used at ordinary representatives. The equations equating the two interior products can be used afterwards in the quotient. The finite subtheory argument needs only commutation and the two recovery equations, so it does not require enumeration of the ambient theory. Independent review confirmed that the stronger strict inclusion (4) uses two applications of Φ and clean waits. We assert it over β only.

## Replay

The question for Lean was whether two different closed classes **always** admit a failing input for the symmetric four-place test. The proof uses the existing [search over comparisons](../formal/FrontierResearch/RepresentedActions/TestPair.lean#L93), [finite syntax compiler](../formal/FrontierResearch/Data.lean) and [fixed point unfolding](../formal/FrontierResearch/Stages.lean).

In the numerical search the first input x is offered as a guess of the program d. The two pins are the projections of a recursive pair parameterized by x. `replies` shows their equations even for an incorrect guess. When x=d, `collapse` rules out the six-place laws. `avoid` turns this diagonal contradiction into a single x at which **every** guess d fails on those pins. Thus no primitive oracle for waiting, equality or choosing a witness is assumed. The returned pins in this replay need not be zeros.

Run with the pinned Lean 4.33.1 from `formal/`, using existing imports. The two theorems concern the actual inductive conversion relation at finite terms. The zero refinement, paths of general length, history construction and product applications are ordinary proofs. This check does not rebuild the imports.

```sh
awk '/^```lean$/ {yes=1; next} /^```$/ {yes=0} yes' ../reviews/symmetric-pins.md | LEAN_NUM_THREADS=1 lake env lean --stdin
```

```text
'FrontierResearch.SymmetricPins.six' depends on axioms: [propext, Quot.sound]
'FrontierResearch.SymmetricPins.four' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```lean
import FrontierResearch.RepresentedActions.TestPair
import FrontierResearch.Stages
namespace FrontierResearch.SymmetricPins
open T Data Data.E
open Injective (fst snd)
local infixl:70 " ·ₗ " => T.app
local infixl:70 " ⬝ " => E.ap
set_option autoImplicit false

def fn3 (e : E) := fn2 (bindE e)
theorem use3 (e : E) (s t u : Closed) :
    Beta (fn3 e ·ₗ s ·ₗ t ·ₗ u)
      (value (consEnv u (consEnv t (consEnv s base))) e) :=
  (Beta.app (use2 _ _ _) .refl).trans (bindApply _ _ _)

def fn4 (e : E) := fn3 (bindE e)
theorem use4 (e : E) (r s t u : Closed) :
    Beta (fn4 e ·ₗ r ·ₗ s ·ₗ t ·ₗ u)
      (value (consEnv u (consEnv t (consEnv s (consEnv r base)))) e) :=
  (Beta.app (use3 _ _ _ _) .refl).trans (bindApply _ _ _)

def fn5 (e : E) := fn4 (bindE e)
theorem use5 (e : E) (h r s t u : Closed) :
    Beta (fn5 e ·ₗ h ·ₗ r ·ₗ s ·ₗ t ·ₗ u)
      (value (consEnv u (consEnv t (consEnv s (consEnv r (consEnv h base))))) e) :=
  (Beta.app (use4 _ _ _ _ _) .refl).trans (bindApply _ _ _)

def fn6 (e : E) := fn5 (bindE e)
theorem use6 (e : E) (d h r s t u : Closed) :
    Beta (fn6 e ·ₗ d ·ₗ h ·ₗ r ·ₗ s ·ₗ t ·ₗ u)
      (value (consEnv u (consEnv t (consEnv s (consEnv r (consEnv h (consEnv d base)))))) e) :=
  (Beta.app (use5 _ _ _ _ _ _) .refl).trans (bindApply _ _ _)

def recBody := v 5 ⬝ v 3 ⬝ v 2
  ⬝ (v 4 ⬝ v 3 ⬝ v 2 ⬝ v 1 ⬝ v 0)
  ⬝ (v 4 ⬝ v 2 ⬝ v 3 ⬝ v 0 ⬝ v 1) ⬝ v 1 ⬝ v 0

def H (d : Closed) := Stages.Y ·ₗ (fn6 recBody ·ₗ d)
def call (d r s t u : Closed) := H d ·ₗ r ·ₗ s ·ₗ t ·ₗ u
theorem run (d r s t u : Closed) :
    Beta (call d r s t u)
      (d ·ₗ r ·ₗ s ·ₗ call d r s t u ·ₗ call d s r u t ·ₗ t ·ₗ u) :=
  (Beta.app (.app (.app (.app (Stages.fixedUnroll _).red.sound .refl) .refl) .refl) .refl).trans
    (use6 recBody d (H d) r s t u)

def response (a b : Closed) :=
  let p := v 1 ⬝ c Factor.K
  let q := v 1 ⬝ c (const Factor.I)
  let h := c Stages.Y ⬝ (c (fn6 recBody) ⬝ v 2)
  v 0 ⬝ (h ⬝ c a ⬝ p ⬝ q ⬝ c b) ⬝ (h ⬝ p ⬝ c a ⬝ c b ⬝ q)

def pair (a b x : Closed) := Stages.Y ·ₗ (fn3 (response a b) ·ₗ x)

theorem replies (a b x : Closed) :
    let z := pair a b x
    Beta (fst z) (call x a (fst z) (snd z) b) ∧
    Beta (snd z) (call x (fst z) a b (snd z)) := by
  let z := pair a b x
  have step (w : Closed) : Beta (z ·ₗ w)
      (w ·ₗ call x a (fst z) (snd z) b ·ₗ call x (fst z) a b (snd z)) :=
    (Beta.app (Stages.fixedUnroll _).red.sound .refl).trans (use3 (response a b) x z w)
  exact ⟨(step Factor.K).trans ((Beta.app .root .refl).trans (constApply _ _)),
    (step (const Factor.I)).trans ((Beta.app (constApply _ _) .refl).trans .root)⟩

def Six (a b p q d : Closed) :=
  Beta (d ·ₗ a ·ₗ p ·ₗ p ·ₗ q ·ₗ q ·ₗ b) a ∧
  Beta (d ·ₗ p ·ₗ a ·ₗ q ·ₗ p ·ₗ b ·ₗ q) b

theorem changeD {a b p q x y : Closed} (e : Beta x y) (w : Six a b p q x) :
    Six a b p q y :=
  ⟨(Beta.app (.app (.app (.app (.app (.app e.symm .refl) .refl) .refl) .refl) .refl) .refl).trans w.1,
   (Beta.app (.app (.app (.app (.app (.app e.symm .refl) .refl) .refl) .refl) .refl) .refl).trans w.2⟩

theorem collapse (a b d : Closed)
    (w : Six a b (fst (pair a b d)) (snd (pair a b d)) d) : Beta a b := by
  let z := pair a b d
  let p := fst z
  let q := snd z
  obtain ⟨l,r⟩ := replies a b d
  have u : Beta p a := l.trans ((run d a p q b).trans
    ((Beta.app (.app (.app (.app .refl l.symm) r.symm) .refl) .refl).trans w.1))
  have v : Beta q b := r.trans ((run d p a b q).trans
    ((Beta.app (.app (.app (.app .refl r.symm) l.symm) .refl) .refl).trans w.2))
  have pq : Beta p q :=
    l.trans ((Beta.app (.app (.app (.app .refl u.symm) u) v) v.symm).trans r.symm)
  exact u.symm.trans (pq.trans v)

open RepresentedActions.TestPair
theorem six (a b : Closed) (ne : ¬ Beta a b) :
    ∃ p q, ∀ d, ¬ Six a b p q d := by
  have z := app (lit Stages.Y) (app (lit (fn3 (response a b))) first)
  have p := app z (lit Factor.K)
  have q := app z (lit (const Factor.I))
  have check : Find (fun x y => Six a b (fst (pair a b x)) (snd (pair a b x)) y) :=
    both (RepresentedActions.TestPair.eq
      (app (app (app (app (app (app second (lit a)) p) p) q) q) (lit b)) (lit a))
     (RepresentedActions.TestPair.eq
      (app (app (app (app (app (app second p) (lit a)) q) p) (lit b)) q) (lit b))
  obtain ⟨x,k⟩ := avoid check
    (fun x _ e w => ne (collapse a b x (changeD e.symm w)))
    (fun _ _ _ e w => changeD e w)
  exact ⟨_,_,k⟩
#print axioms six

def Four (a b p c₀ : Closed) :=
  Beta (c₀ ·ₗ a ·ₗ p ·ₗ b ·ₗ p) a ∧ Beta (c₀ ·ₗ p ·ₗ b ·ₗ p ·ₗ a) b

theorem four (a b : Closed) (ne : ¬ Beta a b) :
    ∃ t, ∀ g, ¬ Four a b t g := by
  obtain ⟨p,q,s⟩ := six a b ne
  by_cases test : ∃ g, Four a b p g
  · obtain ⟨g,l,r⟩ := test
    let m := g ·ₗ a ·ₗ q ·ₗ q ·ₗ p
    refine ⟨m,?_⟩
    rintro h ⟨u,w⟩
    let e := c h ⬝ (c g ⬝ c a ⬝ v 3 ⬝ v 0 ⬝ c p)
      ⬝ (c g ⬝ v 5 ⬝ v 1 ⬝ v 2 ⬝ v 4)
      ⬝ (c g ⬝ v 4 ⬝ v 0 ⬝ v 3 ⬝ v 5)
      ⬝ (c g ⬝ c a ⬝ v 2 ⬝ v 1 ⬝ c p)
    exact s (fn6 e) ⟨(use6 e a p p q q b).trans
      ((Beta.app (.app (.app (.app .refl l) .refl) r) .refl).trans u),
      (use6 e p a q p b q).trans
      ((Beta.app (.app (.app (.app .refl .refl) r) .refl) l).trans w)⟩
  · exact ⟨p,fun g h => test ⟨g,h⟩⟩
#print axioms four
end FrontierResearch.SymmetricPins
```
