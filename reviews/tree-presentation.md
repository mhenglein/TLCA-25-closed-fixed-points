# Review of the tree and selector tests

18 December 2026 · [Argument](../notes/tree-presentation.md) · [Original claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7853698154) · [Additional paths](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7854073009) · base `65bfc6d16a135f5d30eca5b82fe91687bdc13da4`

## Tests and review

1. The full table on W arguments has an open return without return rows. The first price test fails even with actual operands, as detailed below.
2. Printing (7) gives the upper bound even before analyzing the list kernel. The attempted separation fails just with constant h. Two independent readers of the proposal found the merger, one using the ordinary self-application point as the fixed certificate.
3. Replacing direct rows by paths cannot avoid the two readings. The new argument uses a top link in a certificate and two child positions. It no longer needs to transport marks over a completion. A reader checked §§1–3, including free variables in the two c.e. tests, repeated targets, pending binders and the multi-call test. The orientation of (7) is now explicit.
4. Returning to the ground rule resolves two previous questions. We checked the restrictions to S,K,I on the actual raw letters, the role of fairness in the hypothetical infinite schedule and that the cheap path is forced only on the support at the specific stop. There is no conclusion that every finite truncation collapses. The earlier finite test, marking criteria and conditional implications remain valid. The previous possibility of separating these constants in this implementation is excluded.
5. The comparison for W must descend over **both** positive powers. Exact weak head factorization leaves the last operand even at the intermediate abstraction in the operator. Comparing the powers with exponents zero explains the exceptional alternatives of (8). A separate reader checked §§4–6 including this descent and suggested the shorter pair of unit tests.
6. Removing commutativity does not help. Both unit laws force equality of the two ordered payloads. Independently the associative identity lifts and also suffices with a nontrivial identity. The corner implication uses the existing [associative argument](../notes/finite-joins.md#2-from-finitely-many-idempotents-to-every-count). There is no claim for an arbitrary payload or a product without this coding.

Freeze this construction. The control question for a general operator is at the end of the [note](../notes/tree-presentation.md#6-unit-laws-suffice). The full spectrum remains open.

## Delaying the unit row

This is a control for the [first price test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7853844916), independent of the merger proof. Use the inlined W of §5, so the chain there has price two. Use a parallel round that contracts any selection of redexes present at the start, developing selected children before contracting their parent.

Given N ≥ 2 one can have **no** join in N rounds on each arm between e and m(e,e), but a chain between them of price two consisting entirely of literal operands of rows. Use the [Scott list](../notes/marker-pairs.md#1-lists-and-old-positions). Put the unit row for e at address zero. For both prints, at free index t and fixed normal bit b for the side, use

    (t I (λp.I)) (λb₁…bₙ.A) I … I t b,           n = N+1

with n successive I arguments and all bᵢ vacuous. Here A is a closed normal guarded compiler taking t and b. A Scott index gives I in the parenthesis. For example compile the two-argument computation into an S,K,I tree and guard each application node with t I (λp.I) in function position, using closed normal combinators as leaves. At free t all applications then have a variable head. Abstract t,b outside the expression applying the guarded tree to t,b, also guarding these applications. Add arbitrary normal padding B inside the abstraction using (t I (λp.I)) K body B. This still computes the same program on indices.

Provisionally replace A by a fresh letter in both prints. Compute a bound on the size of every reduct in at most N parallel rounds of the two provisional terms e,m(e,e). This is a finite effective computation on syntax independent of the compiler. Pad A above that bound. Every reduction within the cap lifts to the provisional one. The closed normal A has no internal step, and each surviving copy keeps at least one of its vacuous binders, as at most one of these binders on a copy can fire per round. Substituting this A reflects literal equality on the provisional endpoints. Against one occurrence of the letter a different subtree would be smaller than A if letter-free, and larger than A if containing a proper occurrence of the letter. So a cheap join would persist on replacing A by λt b.I.

In that dummy list both raw ends always reduce to I. No W argument can agree with any end, since W arguments have no abstraction reduct. Suppose e and m(e,e) agree there. Minimize the size of a common reduct over all positive powers on E and ⟨e,e⟩ as in §5. The outer J certificate cannot contain a link, since the first incident end would have to agree with a W argument. Thus we descend. Both raw inputs have head normal forms and differ in head arity, so all three exceptional equalities are impossible. This contradicts minimality.

Finally the address-zero instruction uses the literal syntax of this padded list, computed from its program text as in §3. It has a proof independent of all later rows, by the front and back expansions and decoding this instruction. A subsequent enumeration can search for a single-step zigzag of closed terms between the two labels and include absorption rows for r[U] for every intermediate U including both ends. Use dummy rows while waiting and include the ordinary schedule after this finite task. The search succeeds by the first row alone. The operands e and m(e,e) can also be included as operands of absorption rows. The resulting finite support of those instructions contains the entire chain of §5. This does not impose a bound on the number of steps in the proof, or delay every proof in every metric.

## Checks

The [replay](../experiments/tree-presentation/replay.py) uses Python 3.12.4. Each actual contraction is checked by de Bruijn substitution and independently by fresh names. It uses the six and four argument presentation with distinct P(t),Q(t), including Ω inside the second. It contracts the abstracted two-argument bridge of §2 against either expansion, testing the other slot at a free name under an outer binder, Ω and a pair containing that name. It also tests the two-step shift for three successive layers on each input. These finite checks are controls only.

```sh
python3.12 -B experiments/tree-presentation/replay.py
```

```text
{"addresses": [0, 1, 2, 3, 4, 5], "open_or_divergent_arms": 36, "two_step_shifts": 9}
3c6cab7d655a2ea183e36b21dd6812e25e15f13aaf02dca37da1fc19113d9d9b  experiments/tree-presentation/replay.py
```

**Lean question.** In the existing C021 implementation, given the two equalities at the next level, does the same explicit two-child expression return the claimed classifier application on each arm for arbitrary closed substitutions? Yes. Lean 4.33.1 reports only `propext` and `Quot.sound` for `twoArms`. This checks the two expansions and all preceding levels. It does not check certificate extraction, the construction of a single abstracted binary term, open substitutions, self-reference, diagonal arguments, price control or the counting theorems.

```sh
cd formal
sed -n '/^```lean$/,/^```$/p' ../reviews/tree-presentation.md | sed '1d;$d' | lake env lean --stdin
```

```lean
import FrontierResearch.Links

namespace FrontierResearch.TreeTest
open T Stages Links Recurrence
local infixl:70 " ·ₗ " => T.app

variable (c : Data) (k : Nat) (X Y : Closed)

theorem front (v : Body) :
    Beta (stage c k X v) (stage c k (entry c k) (item c (k+1) X ·ₗ v)) := by
  have f := (left (reachRow c k X) v).red
  exact f.sound.trans (Red.step (fire (fill c k _ _)).par .refl).sound

theorem back :
    Beta (gAt c k) (item c (k+1) (twice c k) ·ₗ gAt c k) :=
  ((left (reachG c) (w (index c k))).trans (.step (finalG c k) .refl)).red.sound

def above (c : Data) : Nat → Body → Body
  | 0, z => z
  | j+1, z => above c j (stage c j (entry c j) (z ·ₗ gAt c j))

theorem useAbove {v : Body} (h : Beta v (item c k X)) :
    Beta (lam (above c k v)) (classifier c ·ₗ X) := by
  induction k generalizing v with
  | zero => exact (Beta.lam h).trans (applyBody c X).symm
  | succ k ih =>
    exact ih ((Beta.app .refl (.app h .refl)).trans (advance c k X).sound.symm)

def bridge (c : Data) (k : Nat) (X Y : Closed) : Closed :=
  lam (above c k (stage c k (entry c k)
    (item c (k+1) X ·ₗ (item c (k+1) Y ·ₗ gAt c k))))

theorem twoArms {U V : Closed}
    (l : Beta (item c (k+1) U) (item c (k+1) (entry c k)))
    (r : Beta (item c (k+1) V) (item c (k+1) (twice c k))) :
    Beta (bridge c k X V) (classifier c ·ₗ X) ∧
    Beta (bridge c k U Y) (classifier c ·ₗ Y) := by
  constructor
  · apply useAbove
    have q : Beta (item c (k+1) V ·ₗ gAt c k) (gAt c k) :=
      (Beta.app r .refl).trans (back c k).symm
    exact (Beta.app .refl (.app .refl q)).trans (advance c k X).sound.symm
  · apply useAbove
    have f := front c k (entry c k) (item c (k+1) Y ·ₗ gAt c k)
    exact (Beta.app .refl (.app l .refl)).trans (f.symm.trans (advance c k Y).sound.symm)

#print axioms twoArms
end FrontierResearch.TreeTest
```
