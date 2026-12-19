# Independent reading of the size-twelve hand proofs

19 December 2026 · [Review scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/154#issuecomment-7863565451) · [Corrections](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/154#issuecomment-7863593982) · [Text reviewed](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/271620488a145f0e7cbc120a236d7ba513e445d8/notes/passive-shapes.md) · [All syntax](operator-twelve.md)

**Verdict.** I agree with the fixed counts in §§1–6, with the following qualifications.

1. In the opening result and §8 the witnesses Θ F for the two normal fixed point cases **have head normal forms**. Their applications to themselves have none. Each Θ F has no β-normal form.
2. Use Cₙ = nf(G G) only in rows 9–15 of the fifteen-row table. In row 4, G = F p for n=2 satisfies G G →* G G M₁[y := G] by head steps. This prevents a head normal form. That row uses Mₙ alone.
3. Read the recurrences in rows 4, 6 and 7 up to normalization of each substitution by a constant function. In particular (V) gives a normalization argument even when the expression displayed still contains redexes. In the paragraph headed “No normal iterate” the first failure is F² p. F p itself is normalizable.

## Shapes and counting

Assume F closed throughout. To check [the abstraction rules](../notes/passive-shapes.md#2-abstraction-and-resolution), work under arbitrary additional local names. At a c spine remove a prefix only if none of its operands uses those local names. The filled prefix is then a normal neutral with free variable z alone. Abstracting the remaining operands cannot remove any occurrence of a local name. Indeed the first rule removes pieces without local names, and the second can apply to λv.Q only when Q has abstracted to a single constant. By structural induction this means Q used no local names, including v. The new filler at k has a positive number of vacuous binders. Normality of the original syntax prevents such a binder from having an operand before substitution. This proves the claimed abstraction inclusion.

Rename all c and k occurrences independently before replaying a normalization. Copies created by a step retain the same source name. Fill the resulting possibly repeated names consistently, using commutation of reduction with substitution. At k applied to i ≥ 1 arguments, first resolve inside them. A filler with j > i binders gives another vacuum. At j ≤ i it leaves a neutral at c with exactly the final i−j arguments. Both alternatives preserve normality. The choices in the theorem include these cases even when other choices are incompatible across copies. Requiring **all** resolutions in the set is therefore sound. The implementation's overflow and normalization bounds may abandon a proof. An abandoned proof gives no positive certificate.

In R a constant-free shape gives a closed normal form of Fⁿ z. Substitution of every fixed point for z proves uniqueness. In R with repetition and in K with closure, each iterate has a normal form containing z. The [counting argument](operator-audit.md#2-which-arguments-can-be-applied) substitutes Ω and Ω I to get distinct rigid reducts at each depth. The identity varies, and the rigid value at Ω cannot generate arbitrary syntax, so [C014](../research/claims/C014.md) gives infinitely many fixed classes of F itself.

## The hand cases

Write K(V) = λz.V with z fresh, and use p as an open input.

* **Eight substitutions.** In the first seven abstraction-argument rows Φ b = λu.Kʳ(b (Kˢ u)), with (r,s) respectively (1,0), (0,1), (2,0), (1,1), (0,2), (1,0), (0,1). Its kth iteration at a, for k positive, reduces to λu.K^(kr)(a (K^(ks) u)). Apply to a normal argument and the resulting a spine retains that argument verbatim. In the eighth row Φ b = K(b b) stabilizes at K(a a) after one step. Both y y Q at y=a and at y=K(a a) reduce to a a Q. These computations prove the simultaneous induction in n for all k, including k=0. Abstracting over a only introduces the intended outer y.
* **First five multiple calls.** At V=K(a) the first operator applied to V discards the branch at K(V) and leaves a applied to the earlier iterate at V. This is why two argument tests suffice. For the next three the previous iterate Z=λy.y M sends K(b) to b. In all three the argument passed to the outer Z reduces to y y, and substitution of this neutral retains p in M. The fifth uses Z=λy.y M y, giving Z K(y) →* y K(y), also neutral. Base n=1 is supplied by direct application to p.
* **Fifteen-row table.** To read M in the replay below, fill the free function symbol with λy.Mₙ and reduce its applications. In rows 1–3 and 5 the new substitutions in Mₙ use neutral heads. In rows 4, 6 and 7 first normalize Mₙ at K(y) or K(y y) by (V). In rows 4 and 7 the next substitution uses the resulting neutral headed by y. In each of rows 1–4 there is a copy preserving p by neutral substitution. In rows 5–8 there is the older iterate G in the whole form. Row 8 uses Dₙ for Mₙ. Its free y occurrences are all under a vacuous binder as K(y). Substitution of the current iterate, which has no free y, and of D′ introduces no redex there and leaves only the new K(y) with that free name.
* **Descending heads.** In rows 9–11 the new C has the old neutral C at its head. In row 12 the new head G K(G) reduces to Rₙ₋₁. The auxiliary equation in the replay gives Rₙ from Rₙ₋₁ using Cₙ. Start with R₀=p K(p), C₁=p p and compute Rₙ and Cₙ₊₁ together. In rows 13–15 the head G G reduces to Cₙ. All these terminal heads are p. Thus the induction uses a known neutral head before adding any extra arguments.
* **One failure of the iterate test.** For F x y = y (x x) (x K(y)), writing X for a fixed term gives X K(K(y)) =β y and X K(y) =β y y. Conversely at a fixed point of G x y = y (x x) (y y), X K(y) =β y (K(y) K(y)) =β y y. Both directions hold at a free y. Substitution under its binder gives precisely the same fixed set. G satisfies [C023](../research/claims/C023.md).
* **Two normal witnesses.** The proposed projections returning their first arguments are normal and give fixed terms by direct application. For X=Θ F the head computation of X X returns to X X with two more arguments in the first case. In the second put W = X X K(X) X. Then X X →* X W →* X X K(X) X (X X K(W) X) by head steps. This prevents a head normal form at the inner application in each case, hence prevents a normal form of X. Use the [normal fixed point theorem](../research/problem.md) with the two inequivalent closed witnesses.

### Eight divergent cases

My [earlier contribution](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/154#issuecomment-7862790304) is used by the census here. Another reader independently checked these eight cases. For clarity take the following terms B with a free a, in order.

| | B |
|---|---|
| 1 | λy.y y a K(y) |
| 2 | λy.y y (a K(y)) |
| 3 | λy.y y K(y) a |
| 4 | λy.y K(y y) a |
| 5 | λy.y K(y) (y a) |
| 6 | λy.y K(y) y a |
| 7 | λy.y a K(y y) |
| 8 | λy.y a (y K(y)) |

The operator in each case is λx.B[a := x x]. Rotate to G = λa.B B by [T-SELF](../notes/small-census.md#3-transfers). The inverse maps are X ↦ X X and U ↦ B[a := U]. Write T=B B.

In rows 1–4 the head steps give T a K(B), T (a K(B)), T K(B) a and T a a respectively. At row 6 put D=B K(B). Here T gives D B a and D gives D a by head steps. At row 5, if W reaches B by weak head, then B W reaches B (K(W) a) (W a) by weak head. The new first argument again reaches B by weak head. Start with W=B. In particular the operator B (K(B) a) before the final B a is binderless. These infinite head paths exclude an abstraction reduct by weak head factorization. This applies for every filling of a. In rows 1–6 one can therefore split permanent applications to read, respectively,

    a,     a K(B),     a,     a,     B a,     a.

These readings have no abstraction reduct at a=Ω, while at a=K(K(I)) they expose a binder. In row 5 use B a → a K(a) (a a). Each G has a binderless value. Thus [the one-zero theorem](../notes/one-zero-anchor.md#1-the-tests) rules out a finite count. In rows 7–8 two heads give a a R S for suitable operands R,S. [C002](../research/claims/C002.md) applies directly here. This also confirms G K(K(K(I))) =β I in these two rows. No termination of a fixed input has been used anywhere.

## Symbolic replay

Can an extra occurrence or a substitution into its own argument invalidate one of the 15 displayed recurrences? The following focused Lean check treats the parameters as variables. The first eight statements compute the varying part under y, the rest compute the self-application. β-reduction commutes with simultaneous substitution of terms for the free symbols, so the statements can be used at all depths. The interpretations of the forms, normality, retention of p and the counting implication are ordinary arguments. Each of the 16 declarations reported only propext.

Use the pinned toolchain from `formal/`.

```sh
awk '/^```lean$/ {yes=1; next} /^```$/ {yes=0} yes' ../reviews/passive-shapes-12.md | LEAN_NUM_THREADS=1 lake env lean --stdin
```

```lean
import FrontierResearch.FastestPoint.Development
open FrontierResearch T FastestPoint.Development
namespace Shapes12
abbrev E := T Nat
def Y : E := var 0
def M : E := var 1
def G : E := var 2
def C : E := var 3
def abstractY (t : E) := lam (ren (fun x => if x = 0 then none else some x) t)
def K (t : E) := lam (ren some t)
local infixl:70 " •ₗ " => T.app

def loop (t : E) (r : Nat) : E :=
  Nat.rec (motive := fun _ => E) t (fun _ u => dev u) r

theorem develop (t : E) (r : Nat) : Red t (loop t r) := by
  induction r with
  | zero => exact .refl
  | succ r ih => exact ih.trans (.step (FastestPoint.Development.all _) .refl)

theorem step {t u : E} (r : Nat) (eq : loop t r = u) : Red t u :=
  eq ▸ develop t r

def P := abstractY (Y •ₗ (M •ₗ Y))
def Q := abstractY (Y •ₗ Y •ₗ (M •ₗ Y))
def R := abstractY (Y •ₗ (M •ₗ Y) •ₗ G)
def S := abstractY (Y •ₗ G •ₗ (M •ₗ Y))
def B := Y •ₗ (M •ₗ K Y)

theorem row1 : Red (P •ₗ (P •ₗ (P •ₗ K Y)))
    (Y •ₗ (M •ₗ Y) •ₗ (M •ₗ (Y •ₗ (M •ₗ Y)))) := step 2 rfl

theorem row2 : Red (P •ₗ (P •ₗ K Y •ₗ P))
    (Y •ₗ P •ₗ (M •ₗ (Y •ₗ P))) := step 2 rfl

theorem row3 : Red (P •ₗ (P •ₗ K Y) •ₗ P)
    (Y •ₗ (M •ₗ Y) •ₗ P) := step 2 rfl

theorem row4 : Red (Q •ₗ (Q •ₗ K Y))
    (B •ₗ B •ₗ (M •ₗ B)) := step 2 rfl

theorem row5 : Red (R •ₗ (R •ₗ K Y))
    (Y •ₗ G •ₗ (M •ₗ (Y •ₗ G)) •ₗ G) := step 2 rfl

theorem row6 : Red (S •ₗ K (Y •ₗ Y))
    (Y •ₗ Y •ₗ (M •ₗ K (Y •ₗ Y))) := step 2 rfl

theorem row7 : Red (S •ₗ (S •ₗ K Y))
    (B •ₗ G •ₗ (M •ₗ B)) := step 2 rfl

theorem row8 : Red (R •ₗ R •ₗ K Y)
    (M •ₗ R •ₗ (M •ₗ (M •ₗ R)) •ₗ G •ₗ G •ₗ K Y) := step 2 rfl

def U := abstractY (Y •ₗ C •ₗ K Y •ₗ G)
def V := abstractY (Y •ₗ C •ₗ G •ₗ K Y)
def W := abstractY (Y •ₗ K Y •ₗ C •ₗ G)
def X := abstractY (Y •ₗ K Y •ₗ G •ₗ C)
def L := abstractY (Y •ₗ G •ₗ (C •ₗ K Y))
def J := abstractY (Y •ₗ G •ₗ C •ₗ K Y)
def H := abstractY (Y •ₗ G •ₗ K Y •ₗ C)

theorem row9 : Red (U •ₗ U)
    (C •ₗ C •ₗ K C •ₗ G •ₗ K U •ₗ G) := step 2 rfl

theorem row10 : Red (V •ₗ V)
    (C •ₗ C •ₗ G •ₗ K C •ₗ G •ₗ K V) := step 2 rfl

theorem row11 : Red (W •ₗ W)
    (C •ₗ K C •ₗ C •ₗ G •ₗ G •ₗ C •ₗ G) := step 4 rfl

theorem row12 : Red (X •ₗ X)
    (G •ₗ K G •ₗ G •ₗ C •ₗ C •ₗ G •ₗ C) := step 4 rfl

theorem aux12 : Red (X •ₗ K X)
    (G •ₗ K G •ₗ G •ₗ C •ₗ C) := step 3 rfl

theorem row13 : Red (L •ₗ L)
    (G •ₗ G •ₗ (C •ₗ K G) •ₗ (C •ₗ K L)) := step 2 rfl

theorem row14 : Red (J •ₗ J)
    (G •ₗ G •ₗ C •ₗ K G •ₗ C •ₗ K J) := step 2 rfl

theorem row15 : Red (H •ₗ H)
    (G •ₗ G •ₗ K G •ₗ C •ₗ K H •ₗ C) := step 2 rfl

#print axioms row1
#print axioms row2
#print axioms row3
#print axioms row4
#print axioms row5
#print axioms row6
#print axioms row7
#print axioms row8
#print axioms row9
#print axioms row10
#print axioms row11
#print axioms row12
#print axioms row13
#print axioms row14
#print axioms row15
#print axioms aux12
end Shapes12
```
