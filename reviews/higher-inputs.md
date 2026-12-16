# Review of higher-order erasure

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7786368038) · [Ordinary proofs](../notes/higher-inputs.md) · Base fa1e1433fe1b7210d8c043df21e7510c8eb2a162 on codex/tlca-25-20261214.

The claim concerns the entire fixed set under a sufficient condition on one particular closed input. The counterexample concerns proposals to get the condition for free. Neither settles the finite spectrum.

## Adversarial checks

* An independent check proposed carrying each operand through the partial prefix in §3. This uses the fresh head and linear use of retained fields. With repeated retained positions, following a contraction in just one copy would require more work. Prefixes in §3 have no such repetition. The program for an operand not advancing the set of tests is provided directly. Recursing on an unchanged subset in the finite list construction would fail.
* The check of §2 required **separate** reinstatement of bracket fields after copying, even under binders. Brackets are never used as bare p. The constructor ignores its own field, with p available in the program that reconstructs that field. Open surjectivity at I uses longness. The injection at W uses the ordinary proof of [guarded separation](../notes/erasing-arguments.md#2-guarding-a-variable-gives-a-closed-injection) with its waiting construction and auxiliary theory. Getting an open power instead needs a specific recursive term, chosen before testing its loss. None of these implications presumes a classifier for arbitrary solutions.
* The independent check of §4 highlighted the distinction between the cost in one derivation and the union of active positions. Take f₁(f₂(…(fₙ a))) and in test j set fⱼ to K I and all other functions to Ω. Each test has an erasure in one contraction at a different site. We use the sum, never a maximum over positions across different tests. The review of the written argument checked that child goals for a single operand use a common subject, including the case of empty requirements. A global bound on proof size is unnecessary.
* A separate negative test used (f (λu₁…uₙ₊₁.I)) I … I a with n copies of I. At f = I the spine requires n+2 parallel rounds, despite a single box sufficing. For a fixed finite list of successful generators a uniform parallel erasure bound persists to any ordinary normal form generated at free f,a. Indeed reduce that list in parallel inside the context. Project across the path to the normal form specialized at I using parallel diamonds. The specialized normal form can still erase within the same budget. This excludes a finite list for all successes, even those with box bound one. Section 5 separately excludes a list even when parallel cost is bounded by two. There is no inference from one cost bound to the other.
* Independent review of the orbit checked the unreduced last argument, the exact exponent of two, and collapse at K Ω. Inspection after a further argument suggested using the entire observation H with the program parameter free. Erasure lifts to the free parameter because the chosen input Ω cannot supply a binder. An independent check of this extension suggested replacing the blocked operator with one using a fresh Y. This gives the open power itself. The reverse implications use that the actual term Fⁿ is a program and the generic solution is a fixed point of F.

## Literal traces

From the repository root use `python3.12 -B experiments/higher-inputs/trace.py | diff - results/higher-inputs/check.json`. [Source](../experiments/higher-inputs/trace.py) and [recorded counts](../results/higher-inputs/check.json). Python 3.12.4 and 3.13.13 agree. No randomness. The [reduction driver](../experiments/argument-shift/trace.py) skips identical subtrees and Ω, with a limit of 240 steps per path. A blocked goal or reaching the limit fails the run.

Both sides of (2) after forming the long terms in the opening example reach a common term with p and Z free, using the explicit program in omission(). Also checked are the closed input applied through F, six free powers, four binary nestings in the identity test, the two paths of a fixedness join at R = (λw.Ω(w w))(λw.Ω(w w)), and the free-terminal and C controls at 1,…,6. All 1,013 contractions were checked by [indices and fresh names](../experiments/fixed-descent/control.py) via the [existing step function](../experiments/regular-separation/probe.py) and [template encoder](../experiments/printed-answers/trace.py). These traces do not check the generator algorithm or establish any negative result.

SHA-256

```
1a296fd4c46f43c8dee926820fb5cb4984c90dca06a28e202207cc180f97a3e5  experiments/higher-inputs/trace.py
43ed763e969671dce34fe840568636d1d70308f5a0a2deb9b4ae0853fe2587cc  experiments/argument-shift/trace.py
e62d7d4b390747940e8e8c83ff791a240dc4af310f1f03cf097c853c98a7231d  experiments/printed-answers/trace.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  experiments/regular-separation/probe.py
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  experiments/fixed-descent/control.py
```

## Lean probe

Can the projection deleting boxes lift any parallel step, including one that contracts a redex exposed by stripping multiple boxes from an operator? From formal run `lake env lean --stdin` with Lean 4.33.1 and LEAN_NUM_THREADS=1. The report on liftPar gave propext and Quot.sound. The first attempt to invert the boxed lambda directly failed in the successor case. The lemma body now performs that inversion independently. Each derivation uses finitely many box counts but P below imposes no predetermined bound. The confluence argument for a fixed bound, the erasure and counting arguments, and the typing construction are ordinary proofs. No new Lean files or full build.

```lean
import FrontierResearch
namespace FrontierResearch.BoxProbe
variable {A B : Type}
inductive U : Type → Type 1 where
  | v {A : Type} : A → U A
  | ap {A : Type} : U A → U A → U A
  | l {A : Type} : U (Option A) → U A
  | b {A : Type} : U A → U A
open U

def plain {A : Type} : U A → T A
  | v x => .var x
  | ap m n => .app (plain m) (plain n)
  | l m => .lam (plain m)
  | b m => plain m

def rn {A B : Type} (f : A → B) : U A → U B
  | v x => v (f x)
  | ap m n => ap (rn f m) (rn f n)
  | l m => l (rn (Option.map f) m)
  | b m => b (rn f m)

def under (s : A → U B) : Option A → U (Option B)
  | none => v none
  | some x => rn some (s x)

def fill {A B : Type} (s : A → U B) : U A → U B
  | v x => s x
  | ap m n => ap (fill s m) (fill s n)
  | l m => l (fill (under s) m)
  | b m => b (fill s m)

def slot (n : U A) : Option A → U A
  | none => n
  | some x => v x

theorem forgetRn (f : A → B) (m : U A) :
    plain (rn f m) = ren f (plain m) := by
  induction m generalizing B <;> simp_all only [rn, plain, ren]

theorem forgetUnder (s : A → U B) :
    (fun x => plain (under s x)) = up (fun i => plain (s i)) := by
  funext i
  cases i with
  | none => rfl
  | some => exact forgetRn some _

theorem forgetFill (s : A → U B) (m : U A) :
    plain (fill s m) = sub (fun x => plain (s x)) (plain m) := by
  induction m generalizing B <;> simp_all only [fill, plain, sub, forgetUnder]

theorem forgetSlot (n : U A) (m : U (Option A)) :
    plain (fill (slot n) m) = sub (plug (plain n)) (plain m) := by
  have e : (fun x => plain (slot n x)) = plug (plain n) := by
    funext i
    cases i <;> rfl
  rw [forgetFill, e]

def boxes (m : U A) : Nat → U A
  | 0 => m
  | k+1 => b (boxes m k)

inductive P : {A : Type} → U A → U A → Prop where
  | var {A : Type} (x : A) : P (v x) (v x)
  | app {A : Type} {m n p q : U A} : P m p → P n q → P (ap m n) (ap p q)
  | lam {A : Type} {m p : U (Option A)} : P m p → P (l m) (l p)
  | box {A : Type} {m n : U A} : P m n → P (b m) (b n)
  | root {A : Type} (k : Nat) {m p : U (Option A)} {n q : U A} :
      P m p → P n q → P (ap (boxes (l m) k) n) (fill (slot q) p)

theorem strip (m : U A) {t : T (Option A)} (e : plain m = .lam t) :
    ∃ k w, m = boxes (l w) k ∧ plain w = t := by
  induction m with
  | v | ap => contradiction
  | l w => exact ⟨0, w, rfl, T.lam.inj e⟩
  | b _ ih =>
    obtain ⟨k,w,rfl,h⟩ := ih e
    exact ⟨k+1,w,rfl,h⟩

theorem body (k : Nat) (w : U (Option A)) (z : U A)
    {t : T (Option A)} (r : P (boxes (l w) k) z) (e : plain z = .lam t) :
    ∃ w', P w w' ∧ plain w' = t := by
  induction k generalizing z with
  | zero =>
    rw [boxes] at r
    cases r with
    | lam h => exact ⟨_,h,T.lam.inj e⟩
  | succ k ih =>
    rw [boxes] at r
    cases r with
    | box r => exact ih _ r e

theorem liftPar (m : U A) {t : T A} (h : Par (plain m) t) :
    ∃ n, P m n ∧ plain n = t := by
  induction m with
  | v x => cases h; exact ⟨_,.var x,rfl⟩
  | b _ ih =>
    obtain ⟨_,p,rfl⟩ := ih h
    exact ⟨_,.box p,rfl⟩
  | l _ ih =>
    cases h with
    | lam p =>
      obtain ⟨_,r,rfl⟩ := ih p
      exact ⟨_,.lam r,rfl⟩
  | ap u _ ih jh =>
    rw [plain] at h
    generalize e : plain u = a at h
    cases h with
    | app p q =>
      rw [← e] at p
      obtain ⟨_,r,rfl⟩ := ih p
      obtain ⟨_,s,rfl⟩ := jh q
      exact ⟨_,.app r s,rfl⟩
    | root p q =>
      obtain ⟨_,s,rfl⟩ := jh q
      have h := Par.lam p
      rw [← e] at h
      obtain ⟨k,w,rfl,_⟩ := strip _ e
      obtain ⟨z,r,tz⟩ := ih h
      obtain ⟨_,a,b⟩ := body k w z r tz
      cases b
      exact ⟨_,.root k a s,forgetSlot _ _⟩
#print axioms liftPar
end FrontierResearch.BoxProbe
```
