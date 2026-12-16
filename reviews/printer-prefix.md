# Printer-prefix review

16 December 2026 · [Note](../notes/printer-prefix.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7771461824) · Base 7861df5

## Proof checks

The construction is independent of the unverified parts of the long coupled draft. It uses the normal generators and term enumeration method of [A123](../notes/finite-without-return.md), the head factorization of [C019](../research/claims/C019.md) and the smaller-join argument of [A139](../notes/fixed-traces.md). The stream index, the open-tail restriction and the unliftable family are ordinary arguments.

* An independent reader tested arbitrary indices after masking. Each wrapper travels as a single slot. The root index persists by the five-step blocks. The argument does not require sⱼ to normalize or distinguish levels. Score conservation by itself would not identify the old payload.
* A second check covered the recursion generating Wᵢ. Earlier outputs remain fixed with the **same** new tail because the current triple receives itself as parameter. The fair program checks only the open proof. Requiring a certificate of its closed specialization there would be circular. This clarification is now explicit in §5.
* The simplest replacement proposal changed a running stream including its numeral. This risks firing or copying a partially evaluated index. Moving the mark to the bare self-application alone handles the successor even under the pending binder. The resulting comparison reads a single finite reduction. It does not identify origins from two independent reductions.
* Another independent reader audited the injection for nonnormal tags. Cofinal waves end in a literal gate with just its tag possibly reduced. The generator of the stream has two binders and the separately stored gate half has four. A change inside a tag need not be excluded. Its gate still exposes the closed root index. Before the last tag is consumed the exact head suffix gives its own reduct, and after consumption the unfinished stages permit strict descent.
* Freeing the two halves instead would allow open proofs for every member of the injection. The statement about collapse applies specifically to cutting the running stream. Neither it nor the counterexample settles whether a different list can have exactly two closed solutions.

## What does a finite cut preserve?

The following stdin test checks replay **given** a path with the indicated marks. Use a natural number as the generation of a marked bare application in an otherwise closed term. An ordinary parallel step can duplicate it. A firing at generation j inserts a body with the next marker under arbitrary binders. The context c can have other markers. Lean checks the reading for an arbitrary terminal term, including one with free names. Representability of an actual reduction by this path relies on normality of the halves as in §3. The display argument is separate.

Run with `lake env lean --stdin` in `formal/`. Lean 4.33.1 accepted the following using the cached base import and reported `propext` and `Quot.sound`.

```lean
import FrontierResearch
open FrontierResearch FrontierResearch.T

inductive Run (body : T Unit) (N : Nat) : T Nat → T Nat → Prop where
  | stop (m) : Run body N m m
  | beta {m n p} : Par m n → Run body N n p → Run body N m p
  | fire (c : T (Option Nat)) {j p} : j < N →
      Run body N (sub (plug (ren (fun _ => j+1) body)) c) p →
      Run body N (sub (plug (var j)) c) p

def depthRead {A : Type} (b : T Unit) (v : T A) : Nat → T A
  | 0 => v
  | k+1 => sub (fun _ => depthRead b v k) b

theorem cutRun {A : Type} (b : T Unit) (v : T A) {N : Nat} {m p : T Nat}
    (h : Run b N m p) :
    let s := fun j => depthRead b v (N-j)
    Red (sub s m) (sub s p) := by
  let s := fun j => depthRead b v (N-j)
  change Red (sub s m) (sub s p)
  induction h with
  | stop => exact .refl
  | beta e _ ih => exact .step (e.subst (fun x => Par.refl (s x))) ih
  | @fire c j p l _ ih =>
    rw [subSub] at ih ⊢
    have e : (fun x => sub s (plug (var j) x)) =
        (fun x => sub s (plug (ren (fun _ => j+1) b) x)) := by
      funext x
      cases x with
      | some => rfl
      | none =>
        simp only [plug, sub, subRen, s]
        rw [show N-j = N-(j+1)+1 by omega, depthRead]
    rw [e]
    exact ih
#print axioms cutRun
```

## Bounded controls

```sh
python3.12 experiments/printer-prefix/trace.py | diff - results/printer-prefix/check.json
```

The [trace](../experiments/printer-prefix/trace.py) checks both list expansions on four streams, including Ω. It opens an actual first update at a free tail, with its two choices and last projection. It checks the gate with an actual normal half and a free half at five tags, including Ω and the marked application itself. The small stream program in the replay tests is the identity on its next call. The 64 paths vary how far the call advances before copying and in each copy, including steps under pending binders. Each of the [541 contractions](../results/printer-prefix/check.json) was checked with both de Bruijn and fresh-name substitution. The fixture does not execute the universal verifier or decide inequivalence by bounded reduction.
