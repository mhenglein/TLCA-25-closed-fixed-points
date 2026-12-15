# Review of the closed argument test

15 December 2026 · [Proof](../notes/closed-arguments.md) · [Issue](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7735922055) · [Experiment](../experiments/closed-arguments/trace.py) · [Output](../results/closed-arguments/trace.json)

## Questions and revisions

Can a single fixed equation isolate two answers agreeing at every closed argument? First examine the case where a fresh variable identifies a payload. Test the shape of an entire operation after one return, then try to transport arbitrary equations through those codes. Separately test two requirements on the same unknown. Try a single operator with one periodic representative of the resulting form, accounting for all other solutions too.

* The comparison in [§1](../notes/closed-arguments.md#1-the-coding) needs a protected occurrence of z even in an unfinished forest. All copies of the original pair remain arguments of a. A second payload cannot contain its own free reference to this outer a. Thus an extra pair inside u does not create ambiguity.
* Independent review checked the outer zero, its prefixes and the arities in the forest. The recursive outside zero in §3 falsifies dropping the width premise. The extra z operand for the diagonal search lets the target be any abstraction. For the main application Ω without this operand gives a constant answer.
* The [application proof](../notes/contractive-tails.md#closing-the-changed-payloads) needs an erasure lemma. Here the paired argument itself survives inside every reduct of the applied mark. A changed printed payload may still affect the calculation. Use one expansion at its own position and the universal kernel on the next tail. For K and L use the closed congruence on all tails, with an equation between **whole abstractions**.
* The [first route](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7736224891) used open axes at a collision of normal labels. Independent review suggested the stronger argument in §4. Apply the one-hit rule to F at W after proving F W is deep. A finite endpoint for one output guarantees termination of this use of the rule. Protected first fields then let us compare arbitrary labels directly.
* A further reading checked the normal recursive code. Use weak head factorization before identifying the field in an early reduct. Shield only actual redex operators to keep the literal variable-headed call. The cofinal reduction includes all side copies, with independent reducts in the payloads.
* The assembled proof was reviewed again for the pending spine and the uses of closed congruence at nested positions. An entire surrounding expression can be abstracted over the changed closed classifier, keeping its application at the head letter inside. Both individual operations have injections into their fixed sets even for singleton W, by the depth test at I.
* The common count uses the full β-quotient. Failure of transport through a diagonal choice of coding concerns that coding. No finite count above one for a single operator follows.

## Finite controls

Run `python3.12 -B experiments/closed-arguments/trace.py` at the repository root with only the standard library. The test imports the [normal generator controls](../experiments/contractive-tails/trace.py), using independent substitution by fresh names at each contraction. Use both endpoint expressions equal to the index, or constant normal expressions for one link. This does not implement the unbounded self-referential lists.

Five calls include Ω, Ω K and a classifier abstraction as inputs. All take six steps to expose the binder and five further identity contractions to recover the exact template. The probe locates the binder's occurrence by depth, checks the two pair heads and reads the literal recursive call. At all six pending stops for I and Ω it checks every possible next step, 56 cases. Three finite links meet by expanding a tail against a root. On fresh arguments 12 expansions keep the designated payload once. These controls do not decide β-inequality.

## Lean experiment on the earlier route

Test cancellation of two axes given the one-hit rule, including possible loss of variation. In this abstraction A is the space of closed classes, ok means representability by a closed binary term, s is a coded point and E the injection. Ax asks for a binary term whose two axes at s both have action f. Hit allows an entire axis to be constant. Link includes the implication on equalities needed for composition. An axis for f is impossible if the recovered varying g cannot have one.

Lean stdin in formal/ with the pinned environment and one thread. Rewriting initially failed on lambda applications in the two hypotheses. After exposing them with `change`, all three declarations passed with no axiom dependencies. These tests concern the auxiliary comparison only. No Lean result here proves Hit for terms, the injection, the list argument or the counts.

```lean
import Std
namespace Reading
variable {A : Type} {E : A → A} {s : A}
  {ok : (A → A → A) → Prop}

def Ax (ok : (A → A → A) → Prop) (s : A) (f : A → A) :=
  ∃ m, ok m ∧ (∀ x, m x s = f x) ∧ (∀ x, m s x = f x)

def Hit (ok : (A → A → A) → Prop) (s : A) (E : A → A) :=
  ∀ m, ok m → ∀ a, m s s = E a →
    (∀ x, m x s = m s s) ∨ (∀ x, m s x = m s s) ∨
      ∃ n, ok n ∧ ∀ x y, m x y = E (n x y)

theorem strip (hit : Hit ok s E) (inj : ∀ x y, E x = E y → x = y)
    {f : A → A} (varies : ∃ x y, f x ≠ f y)
    (h : Ax ok s (fun x => E (f x))) : Ax ok s f := by
  obtain ⟨m,p,l,r⟩ := h
  change ∀ x, m x s = E (f x) at l
  change ∀ x, m s x = E (f x) at r
  obtain ⟨x,y,ne⟩ := varies
  rcases hit m p (f s) (l s) with a|a|⟨n,b,d⟩
  · exact (ne (inj _ _ (by rw [←l, ←l, a x, a y]))).elim
  · exact (ne (inj _ _ (by rw [←r, ←r, a x, a y]))).elim
  · exact ⟨n,b,fun t => inj _ _ ((d t s).symm.trans (l t)),
                 fun t => inj _ _ ((d s t).symm.trans (r t))⟩

def Link (ok : (A → A → A) → Prop) (s : A) (f g : A → A) :=
  (∀ x y, f x = f y → g x = g y) ∧
  ((∃ x y, g x ≠ g y) → Ax ok s f → Ax ok s g)

theorem trans {f g h : A → A} (l : Link ok s f g) (r : Link ok s g h) :
    Link ok s f h := by
  refine ⟨fun x y e => r.1 _ _ (l.1 x y e), ?_⟩
  rintro ⟨x,y,d⟩ p
  exact r.2 ⟨x,y,d⟩ (l.2 ⟨x,y,fun e => d (r.1 _ _ e)⟩ p)

theorem noPath {f g : A → A} (l : Link ok s f g)
    (v : ∃ x y, g x ≠ g y) (h : ¬ Ax ok s g) : ¬ Ax ok s f :=
  fun p => h (l.2 v p)
#print axioms strip
#print axioms trans
#print axioms noPath
end Reading
```

## Lean check on the final route

The following independent stdin check uses an infinite sequence of first fields for depth. It tests the transfer from a period to F itself. The first alternative of `power` concerns only points fixed by **that** power. The input to `read` requires both w and F w to be deep. The two alternatives supplied by the syntactic analysis of §4 are assumptions of this check. Lean reported no axiom dependencies.

```lean
import Std
namespace ActionTest
variable {A : Type}

def deep (C : A → A → A) (x : A) : Prop :=
  ∃ w : Nat → A, w 0 = x ∧ ∀ n, ∃ b, w n = C (w (n+1)) b

def iter (f : A → A) (n : Nat) (x : A) : A :=
  match n with
  | 0 => x
  | k+1 => f (iter f k x)

theorem commute (f : A → A) (n : Nat) (x : A) :
    iter f n (f x) = f (iter f n x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

def many (f : A → A) : Prop :=
  ∃ g : A → A, (∀ x y, g x = g y → x = y) ∧ ∀ x, f (g x) = g x

theorem deepOutput {C : A → A → A} {w : A} {n : Nat} {f : A → A}
    (pt : deep C w) (r : iter f (n+1) w = w)
    (power : (∀ x, iter f (n+1) x = x → deep C x) ∨ many f)
    (read : deep C w → deep C (f w) → (∀ x, deep C (f x)) ∨ many f) :
    (∀ x, deep C (f x)) ∨ many f := by
  rcases power with p|q
  · apply read pt
    exact p (f w) (by rw [commute, r])
  · exact Or.inr q
#print axioms deepOutput
end ActionTest
```
