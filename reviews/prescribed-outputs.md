# Review of prescribed answers on a union of rows

16 December 2026 · [Plan and scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7775717516) · Base a5747bd · [Argument](../notes/prescribed-outputs.md)

## Proof checks

* A first proposal asked for arbitrary prescribed values on disjoint computably enumerable saturated sets. For any A ≠ B even two singleton classes may fail this. By [Guard.outside](../formal/FrontierResearch/AxisWeight/Guard.lean#L56) choose a zero t with Test A B t. The classes of t A and t B differ by cancellation, but Guard.noReader excludes a program returning A,B there. This does not cover the bare row problem where the input key is accessible.
* The finite range assumption in §4 is on R only. It gives finite range on all keys by precomposition with a selector. In the auxiliary congruence each row collapses and the choice of W makes membership invariant for that congruence. The final equality within one W row is in β by the list proof. If no answer belongs to W the count argument stops. The separate exposed construction uses **extra** zero links suggested by an independent reader. The special W and the choice of the printer both matter.
* The depth argument was checked independently with a skeleton of opaque nodes χ(u). An exterior substitution may put one such node inside another parameter. The inner filling must then change as well. The open stage has no last weak-head step, so the factorization [to an exact endpoint](../formal/FrontierResearch/WeakHead.lean#L284) can stop only with a pending redex. Each body and operand of that stop has an independent suffix. Test (2) is directional. First apply it on literal iterates, then take a common reduct with the proposed answer. No closure of the test under converting the source was used.
* An independent check of the bare row argument identified the uniform gate size bound (3) and the two waiting probes in §6. Comparing entire binder words counts each substituted occurrence. A count of **different initial numbers** alone would fail after copying. The mask and independent zero links are additions here. A zero cannot become a pair solution or a terminal that exposes such a pair. The mask operator can reduce indefinitely, so its operand is recovered via a positive search for the stop.
* The conditional argument relies on the earlier stage and history proofs as detailed in §5. We have not independently checked all of the [96-section manuscript](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md). In particular our positive claim assumes (224), the two readings and the indicated gate preparation, and the early-input and projection results, with their instantiations given here. No bound on the number of all fixed points of that operator is assumed.
* A third independent check tested circular choices made using L in the first field. A closed family of solutions of the row condition obtained by replacing that whole field with an arbitrary program still has one answer. This is stronger than testing constant first fields alone. It does not transform a syntactic SK gate into such a family.

## Finite checks

Run the [trace](../experiments/prescribed-outputs/trace.py) with Python 3.12.4 and no external packages or random inputs.

```sh
python3.12 -B experiments/prescribed-outputs/trace.py | diff - results/prescribed-outputs/check.json
shasum -a 256 experiments/{fixed-descent/control,regular-separation/probe,labelled-cut/trace,prescribed-outputs/trace}.py results/prescribed-outputs/check.json
```

The [recorded result](../results/prescribed-outputs/check.json) counts 1,876 labelled β steps. At each contracted term the erasure was checked against de Bruijn and fresh-name substitution by the [existing checker](../experiments/labelled-cut/trace.py). Histories themselves use a single implementation. We adapted the [decoding paths](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/experiments/overnight-coupled-r2/program_gate.py) with a κ shortcut on closed subtrees. An initial whole-term replay without this shortcut was stopped due to cost. The smaller version also replays steps locally, checking the composed endpoints separately. A wrong address for the final Ω loop in that version was corrected to descend past the body application. The 5,000-step checking limit raises an error on exhaustion.

Take the **control** J = λx a.Ω(a x). Use key Ω directly and after one padding, and key I with mask Ω. The observed gate sizes are 599, 624 and 662. Check that only the root contracts, coverage misses exactly the two indicated sites, the child contains neither number, (3) holds, decoding returns the literal program and the next Q word is unchanged on the child in the actual field. The three recursive word lengths are large because copies are counted with multiplicity. The trace does not construct the self-referential list, decide the gate predicate or try to test inequality of arbitrary solutions.

```text
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  control.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  probe.py
f97970e1df65949da775ca1ba1a7a3f1b2446678761fa2c47acd88dce53fc765  labelled-cut/trace.py
7068786f35b33cbb002f6d42a3d51754cea8d91717d39bd4b041a48b05fbb8c5  prescribed-outputs/trace.py
28de4b12c13d2dc154857f705a131d915cc3f8b20a5bf51e27f3d2aecb902e6f  check.json
```

## Focused formal check

In formal/ use Lean 4.33.1 with the existing imports and `LEAN_NUM_THREADS=1 lake env lean --stdin`. The following checks the masked implication using actual Closed, Beta, Extend and the unrestricted-key [finite range theorem](../formal/FrontierResearch/DemandedSeeds/Collision.lean). The constant ident function is λv.I. The pair operation may be arbitrary. The row selector, composite code, finite cover on R, W-row uniqueness and one hit in W are hypotheses. The conclusion covers every closed x in both directions. The test for the existence of a suitable zero is separate. No proof of the printer, depth argument or gate is formalized by this check.

```lean
import FrontierResearch.AxisWeight.Guard
import FrontierResearch.DemandedSeeds.Collision
namespace FrontierResearch.RowTest
open T Equations
local infixl:70 " ∙ " => T.app
def eq (z : Closed) := Extend z (const ident)
def row (pair z j b x : Closed) := Beta (pair ∙ b ∙ (z ∙ (j ∙ x))) x
variable {pair z j l s g B : Closed}
theorem mask {x y b : Closed}
    (p : row pair z j b x) (q : row pair z j b y) : eq z x y := by
  have clear (v : Closed) : eq z (z ∙ v) ident :=
    .chain (.apply (.add ⟨rfl,rfl⟩) (.base .refl)) (.base (constApply ..))
  exact .chain (.base p.symm) (.chain
    (.apply (.base .refl) (.chain (clear _) (.flip (clear _)))) (.base q))

theorem exclude {A : Closed} (ne : ¬ Beta A B) :
    ∃ z, OpenLabels.Wait.Zero z ∧ ¬ eq z A B := by
  obtain ⟨w,h,t⟩ := AxisWeight.Guard.protectedZero ne
  exact ⟨w,h,t _⟩

theorem feedback (sel : ∀ b, row pair z j b (s ∙ b))
    (unique : ∀ b x, eq z b B → row pair z j b x → Beta x (s ∙ b))
    (code : ∀ b, Beta (g ∙ b) (l ∙ (s ∙ b)))
    (fin : ∃ a : List Closed, ∀ b x, row pair z j b x →
      ∃ y ∈ a, Beta (l ∙ x) y)
    (hit : ∃ b x, row pair z j b x ∧ eq z (l ∙ x) B) :
    ∃ X, ∀ x, row pair z j (l ∙ x) x ↔ Beta x X := by
  obtain ⟨a,cov⟩ := fin
  have k : ∀ t, ∃ y ∈ a, Beta (g ∙ t) y := by
    intro t
    obtain ⟨y,h,e⟩ := cov _ _ (sel t)
    exact ⟨y,h,(code t).trans e⟩
  let d := g ∙ ident
  have same (b) : Beta (l ∙ (s ∙ b)) d :=
    (code b).symm.trans (DemandedSeeds.Collision.range k b ident)
  have allEq (b x) (p : row pair z j b x) : eq z (l ∙ x) d :=
    .chain (.apply (.base .refl) (mask p (sel b))) (.base (same b))
  obtain ⟨b,y,r,h⟩ := hit
  have w : eq z d B := .chain (.flip (allEq b y r)) h
  refine ⟨s ∙ d, fun x => ⟨fun p => ?_, fun e => ?_⟩⟩
  · have t := unique _ _ (.chain (allEq _ x p) w) p
    exact t.trans (.app .refl ((Beta.app .refl t).trans (same _)))
  · have v := (Beta.app (m := l) .refl e).trans (same d)
    exact (Beta.app (.app .refl v) (.app .refl (.app .refl e))).trans
      ((sel d).trans e.symm)
#print axioms feedback
#print axioms exclude
end FrontierResearch.RowTest
```

Lean reported propext, Classical.choice and Quot.sound for feedback, and propext and Quot.sound for exclude. No full formal build.
