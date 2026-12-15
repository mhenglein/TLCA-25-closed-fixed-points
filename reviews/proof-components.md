# Review of calls in fixedness proofs

15 December 2026 · [Proof](../notes/proof-components.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7729659331) · base `2fa5a37ca7c0c0960551de3c4b33e30e82075861`

## Proof checks

* A first approach tried reading an arbitrary label when a differently represented binder and caller eventually meet. The reverse orientation could discard the label and the approach did not cover matching calls. An independent check found the head arity obstruction in §1 even for the applied version of the decoding law. Thus the proof in §3 uses a family chosen separately from the representation changes.
* One reading traced a substituted query variable through the packet exchanges. It may occur in either label but the label is ignored. The comparison keeps addresses, heights and the pending status at the same slots of the two projections. It does not put terms related by packet exchange in the same β-class. The change to a common record in §3 requires **both** input projections.
* A further reading of §§1–4 and 6 checked the order of the preimage and cutoff choices. A head can be transferred from the Ω calculation without entering its terminal. This also gives the finite-depth variant. The note now separates failure for one D₂ witness from failure at the depth required by a given collision. The second may require different depths for different collisions.
* Independent checks of the moment argument gave the geometric ratio 4^(bq)/rᵈ and confirmed prefix rounding via the last retained visit. The local matrix is determined by G together with the tree. A ground application with a nonground operand earns no charge. The estimates require actual finite count, and an arbitrary cutoff inside a query is outside the prefix assertion.
* The [weighted estimate](../notes/paired-inputs.md#4-a-bound-on-paths-of-all-lengths) concerns all ordinary periodic solutions including those with hidden nonnormal behavior. We apply it to a closed colored periodic term after erasing the annotations. The stronger matching test in §4 uses no matrix estimate. The original problem is open.

## Checking the active change

Do arbitrary open binder bodies still give the intended contraction after changing a binder and its caller? From `formal/` feed the following to `lake env lean --stdin` on v4.33.1, one thread. The first draft had a redundant rfl after simp. Removing it gives PASS. The two axiom reports list only propext and Quot.sound. This checks the particular pair wrapper against [capture-free substitution](../formal/FrontierResearch.lean). The graph, lifting by induction, trace argument and count implications are ordinary proofs.

```lean
import FrontierResearch
open FrontierResearch T
variable {A B : Type}
def fstArg (A : Type) : T A := lam (lam (var (some none)))
def mark (f t : T A) : T A :=
  lam (app (app (var none) (ren some f)) (ren some t))
theorem markSub (f t : T A) (s : A → T B) :
    sub s (mark f t) = mark (sub s f) (sub s t) := by
  simp only [mark, sub, up, subRen, renSub]
theorem unmark (f t : T A) : Beta (app (mark f t) (fstArg A)) f := by
  apply Beta.trans Beta.root
  simp only [sub, plug, cancel]
  apply Beta.trans (Beta.app Beta.root Beta.refl)
  exact constApply f t
theorem matched (b : T (Option A)) (t a : T A) :
    Beta (app (app (mark (lam b) t) (fstArg A)) a) (sub (plug a) b) :=
  .trans (.app (unmark _ _) .refl) .root
#print axioms markSub
#print axioms matched
```

## Finite controls

Run `python3.12 -B experiments/proof-components/trace.py` under Python 3.12.4. No randomness. SHA-256 for [source](../experiments/proof-components/trace.py) and [output](../results/proof-components/trace.json) respectively

    91812037dcd09c7097f02259d890dabeeb63db018841b208b386b573d887d6d9
    f4ad63234ab7d87e37b244505490dc37f17178c6dca5702578db5ff5aa85682c

The graph tuples give initial vertices including 0, connections counting duplicates, resulting components including the ground component, and translation tests. Every subset of the free components is encoded with each of the labels I and Ω. There are 560 tests across eleven joins. For each step erase the origin annotations and compare the result to de Bruijn and fresh-name contraction in the unchanged `regular-separation` and `fixed-descent` helpers. Check the corresponding one or four contractions of the translation and equality at the translated join. Tests cap site allocation at 99,999 and the machine at 10,000 visits per segment. Exhaustion would be unknown.

1. At Z = Ω read 128 successive self calls with retained environments at descent. The first draft stopped on entry to the right half's Ω only. The left half occurs first so that run hit the cap. The control now recognizes either occurrence and checks both are ground. It stops before evaluating Ω each time. The proof supplies permanence separately. Durations run from 2 through 129.
2. For the constant singleton at m = 0 through 6 observe durations 2,5,8,11,14,17,20 at the initial application. The display binder is ground and every fired pair matches.
3. With F = I and X = (λx.x x) I join at I I. The subsequent pop has two different nonground colors. In the active example of §1 join after both steps. Verify the input copy's binder belongs to the component of the inner x x, then recover I, K, Ω and Ω I from the respective translations in ten head steps each.
4. The last graph contracts an open operand underneath a binder and moves it across another binder. A separate source reading checked the graph and translation sites, the mismatch and active examples and the duration conventions.
