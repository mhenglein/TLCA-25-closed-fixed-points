# Review of return projections

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7780005738) · [Argument](../notes/key-projection.md) · Base 7eea5a6

## What was checked

* The recurrence uses b first, then the previous path projected through a and restricted to U. The direction of a graph edge is from the binder reading on a at U to the one on b at U. An independent check found it important to keep the exact path inside that wrapper after exterior completion. It also supplied the refinement counting just the reachable pairs of generation and step instead of the product bound.
* Full developments everywhere would ignore the price schedule. Use the selective development at protected sites. The cofinal argument for a lifted site is separate, in the open forest. Zero price is to a common reduct. There is no need to price the given open path itself at zero after substitution.
* Two independent attempts considered extra registers advancing a countdown. The original Scott index can pay for the known successor prefix while the final zero step stays blocked. This is insufficient for a uniform price bound. The new left spine forces the entire sequence of identity steps after the base supplies the head. An open lift of the whole comparison, with an open B source at the stated site, suffices. Choosing a variable for an occurrence only at the destination gives no such result.
* A further independent review of §§3–5 checked the combination of the lifts at the disjoint sites of the finished field and the three examples. C₀ is taken from the supplied site paths.
* The larger program changes the syntax of both lists and the gate. The statement on separation and that on an upper bound concern different choices of allowed negatives. We use the previous [dependencies](stored-keys.md) including the earlier construction, cut and interval arguments. No full audit or kernel proof of those dependencies is claimed. The tests do not rule out a return class where a charged cycle and a forced specialization occur at the same site.

## Replays

Python 3.12.4, no third-party libraries or randomness. Run at the repository root.

```sh
python3.12 -B experiments/key-projection/trace.py | diff - results/key-projection/check.json
shasum -a 256 experiments/{fixed-descent/control,regular-separation/probe,labelled-cut/trace,stored-keys/trace,key-projection/trace}.py results/key-projection/check.json
```

The [replay](../experiments/key-projection/trace.py) uses [these templates](../experiments/stored-keys/trace.py) and [ordered labels](../experiments/labelled-cut/trace.py) with unlabelled substitution checked by [indices](../experiments/regular-separation/probe.py) and [fresh names](../experiments/fixed-descent/control.py). The [result](../results/key-projection/check.json) includes the following controls.

1. Project by explicit addresses. A redex in the body loses two address components. A redex in the argument is copied at exactly the occurrences of the bound variable. Coincident redexes disappear. Develop the chosen sets deepest first. Check both boundary orders down to exact ordered histories and compare the calculated paths with the direct predicted terms. Project the six-step turn with constant key I and then with key the input datum, through four successive returns each. In the former case there are zero projected key steps. In the latter case 6+12+18+24 = 60. The two cases differ on the graph with all steps as seeds. These are simple pair controls for the recurrence. They do not implement the self-referential F.
2. For the earlier Scott register with concrete identity decoder, project the five-step advance for two levels, checking the original index and literal key. This gives 5+10 = 15 key steps with all steps counted. Across the three cases check 888 labelled squares and membership in the predicted origin sets at 135 step occurrences. The graph check at exactly the number of binders is a control on these concrete examples. In the argument one checks all cycles on paths to a site, including longer lengths.
3. For indices 0 through 3 use the new spine, with C returning its index. Check the ten required I I steps and their pending arities. Separately enumerate all exact reducts of V(sʲ(z)) for j from 0 to 3, with z free. Deduplicate syntactically within each run. The search exhausts 43 states and 93 edges. For each edge, substitute N₀ for z before and after and compare the actual step. Normalize the specialized operator and check that it is one of N₀ through Nⱼ. Check the terminal neutral terms. There are 5,009 individual substitution replays across the combined checks. This is finite evidence for the scheduling and specialization, independent of the general argument.

```text
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  control.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  probe.py
f97970e1df65949da775ca1ba1a7a3f1b2446678761fa2c47acd88dce53fc765  labelled-cut/trace.py
a4b17adbdfff775fb977a0f46e7c6fc112e33337a3bbd0e8bc6a248f20de9d04  stored-keys/trace.py
d8b1f8af895e1dfe172b5b85ed1dadbb31a4181e51ef45751dcb8800c677f779  key-projection/trace.py
da4b7c2a3800cc819f3bd28fb969fe8dab8d79b28835e8bccadf788b46ddff56  check.json
```

## Lean stdin

Is the successor operation valid modulo pure β, and can an operator equal to a numeral be charged as an identity? From formal/ with cached [Factor](../formal/FrontierResearch/Factor.lean) and [FrontierResearch](../formal/FrontierResearch.lean) run Lean 4.33.1 via `LEAN_NUM_THREADS=1 lake env lean --stdin`. Both nextIndex and safe reported only propext and Quot.sound. These are syntax results on arbitrary terms convertible to a numeral. The use for closed numeral operators is direct. For open terms one must still check every closing instance. Neither result proves an arbitrary lift or the full price estimate.

```lean
import FrontierResearch.Factor
namespace FrontierResearch.GuardIndex
open T Factor
variable {A : Type}

def chain : Nat → T (Option A)
  | 0 => app (var none) I
  | n+1 => app (chain n) I

theorem rigid (i : Nat) : normal (chain (A := A) i) = true := by
  induction i with
  | zero => rfl
  | succ n ih =>
    have e : absHead (chain (A := A) n) = false := by cases n <;> rfl
    simp only [chain, normal, e, ih]
    rfl

def next (m : T A) := lam (app (app (ren some m) (var none)) I)

theorem nextIndex {m : T A} {i : Nat} (h : Beta m (lam (chain i))) :
    Beta (next m) (lam (chain (i+1))) :=
  .lam (.app (openBinder h) .refl)

theorem safe {m : T A} {i : Nat} (h : Beta m (lam (chain i))) :
    ¬ Beta m I := by
  intro bad
  obtain ⟨u, a, b⟩ := churchRosser.mp (h.symm.trans bad)
  have s := Rigid.eq (normalRigid (show normal (lam (chain (A := A) i)) = true
    from rigid _)) a
  have t := Rigid.eq (normalRigid (show normal (I : T A) = true from rfl)) b
  have q := s.symm.trans t
  cases i <;> simp [chain, I] at q
#print axioms nextIndex
#print axioms safe
end FrontierResearch.GuardIndex
```
