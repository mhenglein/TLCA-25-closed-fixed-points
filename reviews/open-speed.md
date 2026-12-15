# Review of the one-step classification

15 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7732658501) · [Note](../notes/open-speed.md) · base 5d9ac5871a93db4e6b184d73aee62ba57fb6afc9

## Scope and checks on the proof

* Rate zero would follow at some fixed class of every finite example from arbitrarily fast **open fixed points**. Proper open periods give the wrong premise. Alternating two self applications that hand over a continuation as operator still charges the next binder on insertion. Counting β-equivalent records as sequential work also fails, as witnessed by A(A X) in §3. Requiring the fresh supply edge, then shifting that specific edge, avoids this error.
* The prior [A133 test](../notes/bare-seed.md#1-reading-two-labels-per-layer) also recognizes Curry. It uses information inside the binder labels and works for arbitrary productive terms. The present test drops that information using a shift, even one obtained at a closed specialization. [Peng §3](https://hexagonmath.org/pdf/2612.01327v1#page=5) gives the projection with records. The additions here are the fresh token, the semantic stopping rule and their use to classify solutions with at most one step per layer. No claim of priority. The paper's main theorem is not an assumption.
* Independent review of §3 highlighted that tokens on the firing binder must **not** pass on. Tokens on the replaced variable and the application do pass on. A separate check of the semantic stop used preservation of both having and lacking a binder reduct on the two sides of a reduction. The observation may already stop at a nonnormal operator. A finite trace below uses only displays known by the guard equations, with no claim of a computable stop rule for arbitrary terms.
* The first conclusion in [the issue](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7733045818) was the rate lower bound. An independent reading isolated the consequence for the finite halves of Curry's term. The [stronger statement](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7733132963) and [closed version](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7733203169) were checked again. For a closed zero the left operators in guards can diverge. The nested right depth is still invariant under β, as every open operator on that path has a filling without a binder reduct. A separate reading of the pointwise extension checked that Ω cannot create a head contraction before the free output. Its filled occurrence cannot be mistaken for a literal Ω at a productive free head.
* A further review checked the Ω test in §5. It suffices to pull back the first event of Ω. The two appearances of δ matter because the operand of the bound head can also be a demand on the unknown input. Every positive-arity row contains an inseparable family. The invariant only promises termination on the classes in (1). The general question in §6 is open. Neither bound nor separation has been transferred to arbitrary closed operators.

## Lean control

Question for Lean v4.33.1 through stdin with one thread in formal/ using `lake env lean --stdin`. Do the local supply restrictions force an infinite run with consecutive edges, including gaps with no head contraction? Assign zero to an empty layer. The assumption inside says that an incoming token q for the next event predates p **or** there is a direct edge from i. An initial version wrongly required every q earlier than i to predate p. The argument can carry other old tokens into the direct edge, so that stronger premise was discarded. The proof below passed. The separate depth arithmetic also passed. Both use propext and Quot.sound only. The reduction and token semantics and the hypotheses themselves are ordinary arguments.

```lean
import Std
namespace Layer
-- The final order obstruction excludes a later supplier inside an old body.
theorem tail (c : Nat) (r : Nat → Nat) (edge : Nat → Nat → Prop)
    (large : ∀ d, ∃ i, r i ≥ d)
    (prior : ∀ j, r j > 0 → ∃ i, edge i j ∧ r i + 1 = r j)
    (ordered : ∀ i j, edge i j → i < j ∧ r i < r j)
    (shift : ∀ i j, edge i j → r i ≥ c → edge (i+1) (j+1))
    (inside : ∀ p i j q, edge p i → edge i j → edge q (i+1) →
        edge (i+1) (j+1) → q < p ∨ edge i (i+1)) :
    ∃ i, ∀ n, edge (i+n) (i+n+1) ∧ c+n ≤ r (i+n) := by
  obtain ⟨j, high⟩ := large (c+2)
  obtain ⟨i, second, h⟩ := prior j (by omega)
  obtain ⟨p, first, hp⟩ := prior i (by omega)
  have e := shift p i first (by omega)
  have a := shift i j second (by omega)
  have b := inside p i j (p+1) first second e a
  have link : edge i (i+1) := b.resolve_left (by omega)
  refine ⟨i, ?_⟩
  intro n
  induction n with
  | zero => exact ⟨link, by change c ≤ r i; omega⟩
  | succ n ih =>
    obtain ⟨x, y⟩ := ih
    have z := ordered _ _ x
    exact ⟨shift (i+n) (i+n+1) x (by omega),
      by change c+(n+1) ≤ r (i+n+1); omega⟩

theorem depth (d : Nat) (pos : 0 < d)
    (same : d = d-1+d ∨ d = d-1) : d = 1 := by omega
#print axioms tail
#print axioms depth
end Layer
```

## Finite traces

Use `python3.12 -B experiments/open-speed/trace.py` with Python 3.12.4. SHA-256 values of [source](../experiments/open-speed/trace.py) and [output](../results/open-speed/trace.json) are

    333d4b96b56893d432c0eb43387f12781777a72ce3b6293fa7df6ca3ffe8158c
    eab548493e2f16179a0a961dd3d1c771ed874f47ec75046876b56b37c356e3c7

Replay each contraction on labelled syntax and check erasure against both de Bruijn and fresh-name implementations. For nine open terms, compare twelve layers before and after each of one to four complete developments. Retain exactly the events of rank at least the number of rounds, renumber the survivors, and check all ranks, widths and supply edges between them. All 617 surviving events match. The inputs include Curry, Turing, a proper two-layer generator, an administrative duplication, I on Curry and four arities of self application. The first arity repeats Curry as a control. An initial parenthesis error in the duplication fixture was corrected before generating the results.

For the 72 closed cases use Z in {Ω, Ω I, Ω Ω}, arities one through six and labels I, K, Ω and Ω K. Check the literal one-step unfolding, the separate reduction of the guard to the chosen Z, and eight layers of successive supplies. The guard scripts use 7 to 17 head contractions. All checks are deterministic. Segment and guard limits of 64 and 96 iterations give UNKNOWN on exhaustion. These traces test neither universal transport nor the unrestricted count.
