# Cheap certificates cannot minimize the height

26 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8089756447) · [Single-list calculation](heights.md) · Base `3ea8e0391e570ffb65d716e5a41b263edd00b3f3`

**Update.** [The sharp test](payments.md) raises the bound to eight rounds
for every finite minimum under the field argument, including at zero delay.
An eight-round trial can pass in the same list that prints it. Whether a
list charging for literal text separates the two answers remains open.

**Earlier test.** We tested whether fixedness already pays for comparison of the key with K. Short certificates can coexist with arbitrarily long comparisons. Under the proposed height argument, however, **no certificate with at most four rounds on its left arm can minimize**. The second observation rules out the simplest use of the first.

## 1. Independent costs

Use the notation of [§2](heights.md#2-one-link-per-trial). For every c the default b(c) = R_c R_c admits the literal certificate

    b(c) ⇒¹ F_c(b(c)) ⇐⁰ F_c(b(c)).

Only the root is contracted. For a fixed λ-headed K let C_K = λx.K and take c_h = point(h,C_K) from [Directed.Delay](../../formal/FrontierResearch/Directed/Delay.lean). By `fixed` and the constant rule, c_h =β K. Every reduct of a literal abstraction is an abstraction. By `spent`, every path from c_h to such a reduct costs at least h parallel rounds. Thus even the left key cost alone can exceed any fixed function of the two certificate lengths 1 and 0.

A λ-headed tester can be chosen **before** installation if the starting tester only has the stated equality property. Wrap its output and target alike by W(t) = λz.z t. This preserves and reflects β-equality since applying W(t) to I recovers t. It does not identify the resulting program with one built before the change.

The rejection budget also includes the **index** i. In an arbitrary fixed enumeration, choosing h larger can change i. To see the limitation with actual indices, choose a single enumeration at installation time. At each even i construct the above certificate with h = i+4. At odd indices enumerate all the usual proposals. Use the same self-reference on syntax as in §2 to construct b and F without running their list. The even proposals are valid, and their key comparisons cost at least i+4 against the threshold i+3. This preserves enumeration of all certificates and supplies approved trials with arbitrarily expensive β-equal keys in one program. It makes no claim that these indices occur in another installation.

## 2. Why these examples fail as minimizers

Assume a merger and all the field, cofinality and growth hypotheses of [§§5–8](heights.md#5-the-old-height-and-the-minimum). Let L = a(b(K)) be finite, and let i minimize (1). Then

    a(xᵢ) = L − (Nᵢ+2),       a(vᵢ) = L−1.

Every default b(d) at d =β K already has height L by the default lower bound and ceiling. So does every reduct of it. Equation (6) keeps that height L after any number of further exterior wrappings. Thus the example in §1 cannot be this i, regardless of its key cost.

More generally, any comparison of xᵢ to a term of height L must spend at least 8(Nᵢ+1)+1 rounds on the xᵢ arm. Indeed if it spends s, the common endpoint reduces to Δˢxᵢ by the parallel triangle. Its height is at least L by monotonicity. The growth estimate from §8 bounds the developed height by a(xᵢ) + ceil(s/8). Hence ceil(s/8) ≥ Nᵢ+2.

The saturation bound reaches that height within (Nᵢ+2)pᵢ rounds from xᵢ. Combining the inequalities, equivalently taking u = xᵢ, l = 0, m = 1 and k = Nᵢ+2 in (9), gives

    8(Nᵢ+2) ≤ (Nᵢ+2)pᵢ + 7.

It follows that pᵢ ≥ 5 for every minimizer, and pᵢ ≥ 8 whenever Nᵢ ≥ 6. This only filters possible minimizers. Deleting trials could alter the program and destroy the independent off-key coverage argument.

## 3. Check and stop

With Lean 4.33.1 the following input passed with warnings as errors from `formal/` using `lake env lean -DwarningAsError=true --stdin`. It checks the delay comparison and arithmetic. The application to the list still assumes the ordinary arguments in the height note.

```lean
import FrontierResearch.Directed.Delay
open FrontierResearch FrontierResearch.T FrontierResearch.Directed
open FrontierResearch.Directed.Budget

theorem delayed (K : Closed) (h : Nat) :
    Beta (Delay.point h (FrontierResearch.const K)) K :=
  (Delay.fixed h (FrontierResearch.const K)).symm.trans (constApply K _)

theorem stays {u : T (Option Empty)} {t : Closed} (d : Red (lam u) t) :
    ∃ v, t = lam v := by
  generalize e : (lam u : Closed) = s at d
  induction d generalizing u with
  | refl => exact ⟨_, e.symm⟩
  | step a _ ih =>
    subst_vars
    cases a with
    | lam _ => exact ih rfl

theorem window {u : T (Option Empty)} {s t : Closed} {i h : Nat}
    (l : Rounds i (Delay.point h s) t) (r : Red (lam u) t) : h ≤ i := by
  obtain ⟨v,rfl⟩ := stays r
  obtain ⟨j,e,_⟩ := Delay.spent l
  omega

theorem excludeCheap {N p : Nat} (h : 8*(N+2) ≤ (N+2)*p+7) :
    5 ≤ p ∧ (6 ≤ N → 8 ≤ p) := by
  constructor
  · by_cases a : 5 ≤ p
    · exact a
    have := Nat.mul_le_mul_left (N+2) (show p ≤ 4 by omega)
    omega
  · intro hn
    by_cases a : 8 ≤ p
    · exact a
    have := Nat.mul_le_mul_left (N+2) (show p ≤ 7 by omega)
    omega
#print axioms delayed
#print axioms window
#print axioms excludeCheap
```

The test stops here. It cannot turn the certificate lengths into an upper bound on the cost of the key. To get separation one still needs to rule out a minimizing input with a long enough left arm and an expensive key in the **same** installation.
