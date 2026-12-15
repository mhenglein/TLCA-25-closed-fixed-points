# Review of recursion up to rotation

15 December 2026 · [Proof](../notes/cyclic-quotients.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7728807486) · base `9aa83c01f7fb6c17a0c478b8e943639d354d0dde`

## Proof obligations

1. The [prior direct swap](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0b4a3504251cfa4216943f9b3fa3140135a239/notes/route-c-clocks.md#a-field-which-moves) proves infinitude by comparing developments. The new obligation is a single closed injection, with labels and arbitrary reductions in a state implementing the rotation. I checked the historical argument from the linked revision. That revision was unavailable in one reader's local checkout.
2. Independent readers questioned an exact iterate at a pending state. Indeed G z may have contracted to z applied to its selector. Section 1 now uses a reduct of an iterate and completes the control **after** supplying its tuple. The type argument excludes wrappers even below a binder. The decoding prefix is treated separately before typing the expanded G.
3. For §3 and §5 an independent count gave 2 + (n+6) + (n+1) + 2. A second reading caught the reversed index on the pending operator. Its head is the right half with label v. The step argument protects the entire pending application but edits only its operand. The same label need not survive in every new copy. The exclusion in §4 is uniform in the label. It requires an individual c for each U. There is no use of a lower bound on the cost of joining two arbitrary reducts.
4. A further review of §6 confirmed that the choice of depth precedes the choice of U. It proposed an enumeration tree against the inference that every common descendant set should be finite. The stack implementation in the note gives explicit terms. The earlier I example tests the opposite case.
5. The general problem is open. These are ordinary proofs. The following kernel check concerns just one prerequisite. Neither the injection nor the count has been formalized.

## Substitution test

Does complete development commute literally with simultaneous filling when no value starts with a binder? Test the exact syntax in the existing [development library](../formal/FrontierResearch/FastestPoint/Development.lean). From `formal/` pass the following to `lake env lean --stdin` on v4.33.1 with one thread. The first draft tried an unavailable congruence lemma and left the negative branch of dev implicit. Exposing both applications before rewriting resolved both issues. The final output lists only propext and Quot.sound.

```lean
import FrontierResearch.FastestPoint.Development
open FrontierResearch T FrontierResearch.FastestPoint.Development
def outer {A : Type} : T A → Prop
  | lam _ => False
  | _ => True

theorem developFill {A B : Type} (m : T A) (s : A → T B)
    (h : ∀ x, outer (s x)) :
    dev (sub s m) = sub (fun x => dev (s x)) (dev m) := by
  induction m generalizing B with
  | var => rfl
  | lam a ih =>
    have p : ∀ x, outer (up s x) := by
      intro x
      cases x with
      | none => trivial
      | some y =>
        have e := h y
        cases k : s y <;> simp only [k, outer] at e <;> simp [up,k,ren,outer]
    have q : (fun y => dev (up s y)) = up (fun x => dev (s x)) := by
      funext y
      cases y with
      | none => rfl
      | some y => exact devRen (s y) some
    rw [sub, dev, ih _ p, q]
    rfl
  | app a b l r =>
    cases a with
    | var y =>
      have e := h y
      cases k : s y <;> simp only [k, outer] at e <;> simp [sub,k,dev,r s h]
    | app =>
      have e := l s h
      simp only [sub, dev] at e ⊢
      rw [e,r s h]
    | lam a =>
      have w := l s h
      simp only [sub, dev] at w
      rw [sub,sub,dev,dev,contractSub,r s h,T.lam.inj w]
#print axioms developFill
```

## Bounded controls

Run `python3.12 -B experiments/cyclic-quotients/trace.py` using Python 3.12.4. No randomness. SHA-256 for [source](../experiments/cyclic-quotients/trace.py) and [output](../results/cyclic-quotients/trace.json) respectively

    3b3323e44edf4b1027c3c265aaeb3326ff6c8901f16a9600fd1dd970322e7714
    b9b45a08da7ad0accaf03ceda6a949cdd5c485a687f76fc55fa3a6ef69936870

For every step taken, compare de Bruijn contraction with the fresh-name implementation. Compare recursive full development against replaying all original redexes deepest first. Helpers are unchanged in `regular-separation` and `fixed-descent`.

* Start with two rotations of a tuple of distinct free names. Use lengths 2,3,4 in that order, direct then decoded. Visit each state at distance at most four and head reduce under binders from each one. All yield the exact rotated tuple at first exposure. Output gives state count, edges from distances below four, edges under binders and maximum extra exposure steps. Across six searches the totals are 200 states, 307 edges and 166 under binders. Maximum exposure cost was 36. The cap of 100 iterations would give unknown.
* On all binary words at lengths 2 through 6 count words with nontrivial rotational symmetry, then those among them that are nonconstant. At length four exactly the two alternating words survive the second test.
* For m = 2,3,4 use the alternating fields x,I starting with x. For each of (n,t) = (0,I), (1,I K), (2,Ω), check direct and decoded one-block boundaries. The pair of costs gives total contractions and contractions in the final full development of a separate test with left label I K and right label I (I I), after a head prefix. An independent source check confirmed the formulas. This control tests a particular prefix. The proof of the edit for arbitrary reductions uses §5. The two-block boundary was tested only for the direct m = 2, n = 0, label K.
