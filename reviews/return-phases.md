# Review of reading the input at a root contraction

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7743802247) · [Note](../notes/return-phases.md) · [Script](../experiments/return-phases/trace.py) · [Output](../results/return-phases/trace.json)

Local base a776d47b7597cd5a797650710f5de1d907cdafd1. Ordinary arguments with a focused Lean test. The original count question remains open.

## Objections and checks

1. For F z = P(B z) one can match two readings of an open template against two forward orbits. Offsets need not agree. Advancing both matches to the same index on the template side preserves the separate offsets. Nonrepetition at the center then forces equality on the F side. No subtraction of a delay in the spelling of a term was used.
2. A periodic state need not have a common reader. Independent review first found the swap of a pair ⟨x,V⟩. In that example reading can alternate between the two entries. An explicit assignment to V comes from solving the equation V = P(⟨V,V⟩) first and then defining F from it. This refutes the proposed descent for arbitrary two-axis identities. It alone gives no collision of bare calls.
3. A second reviewer proposed the stream with an actual bare collision. We replaced an effective self-reference argument by the six normal templates in §4. At the checkpoints the only initially reducible applications have both children normal. The finite computations introduced between those checkpoints need not avoid any particular code. The argument only needs to exclude that code at cofinally many endpoints.
4. A delayed comparison via a changing field was set aside. The cost of reading a deep field at a chosen representative may depend on the index. Instead, independent review confirmed the projected joins at arbitrary root stages. A head prefix can skip indices. Projection cannot be assumed to give exactly the original fillings at the common template. Replay with separate reducts of every copy is essential.
5. Keeping two colors alone can lose nested marks for nonnormal labels. We checked the two lists of fillings in §2 with a separate name at each maximal site. On the opposite side an edited label may change its class, but the mixed call remains fixed. Taking p **strictly** larger makes every entry root-active including when it contains the free z.
6. To extend the example to an enumeration, a first proposal treated the proposed values as independent zeros in repeated shifts. Independent review gave the three-input obstruction in §5. It leaves open methods exploiting internal reductions of the proposed values. No implication from several separate failures of the reader test to a common pair of incompatible readings has been used.

A further independent review of the complete note checked the closed self-reference, cofinal redex list, necessity of the original code and label even for divergent labels, and the hypotheses of the last avoidance argument. No unresolved objection to the stated claims was found.

## Finite computations

Use CPython 3.12.4 and `python3.12 -B experiments/return-phases/trace.py`. The script uses no random input. Each of 1456 contractions was checked with de Bruijn indices and independently with fresh names, via [the comparison checker](../experiments/regular-separation/probe.py) and [the substitution checker](../experiments/fixed-descent/control.py). The script checks literal normality, two normal codes, the stream collision for a = I and b = K by directed reduction from the two exposed nodes, and 40 mixed calls including free variables, Ω and nested calls. For i from zero to eight, the intended field in the actual undecoded state reaches z in 3 + 6i head steps. The 36 earlier positions give the first call. An initial 32-step cap on earlier fields was too short. Enlarging it to 120 allowed all the specified finite traces to finish. These calculations test the terms and the direction of the equations, without deciding equality of arbitrary inputs or the count.

## Lean stdin

Can two reductions be continued to actual applications whose four children are matched at possibly different stages and come from a single template? With the repository's [closed zero fillings](../formal/FrontierResearch/OpenLabels/Fill.lean#L141), the specified head conditions and exclusion of non-application template reducts, the following passed using `lake env lean --stdin` in formal/ with pinned Lean 4.33.1 and one thread. The dependencies reported for meet were `propext` and `Quot.sound`. The test uses [exact endpoint factorization](../formal/FrontierResearch/WeakHead.lean#L284). The extension to open zero fillings, the hypotheses, use of a common reader and bare-call comparison are ordinary proof steps.

```lean
import FrontierResearch.WeakHead
import FrontierResearch.OpenLabels.Fill
open FrontierResearch FrontierResearch.WeakHead FrontierResearch.OpenLabels.Fill
open FrontierResearch.T
namespace Phase
variable {A : Type}

def Stops (q : T A) (L R : Nat → T A) :=
  ∀ {m}, Path q m → ∃ i l r, m = app l r ∧ Beta (L i) l ∧ Beta (R i) r

theorem stop {q l r : T A} {L R : Nat → T A} (h : Stops q L R)
    (g : Red q (app l r)) : ∃ i, Beta (L i) l ∧ Beta (R i) r := by
  obtain ⟨m,p,b⟩ := factor g
  obtain ⟨i,u,v,rfl,a,d⟩ := h p
  cases b with
  | app e f => exact ⟨i,a.trans e.red.sound,d.trans f.sound⟩

theorem meet {s t : A → Option Closed} {m a b q r : T A}
    {L R U V : Nat → T A} (hs : Fills s m a) (ht : Fills t m b)
    (ha : Beta a q) (hb : Beta b r) (hq : Stops q L R) (hr : Stops r U V)
    (shape : ∀ {u}, Red m u → ∃ l w, u = app l w) :
    ∃ i j l w x y z k, Red m (app l w) ∧
        Fills s l x ∧ Fills s w y ∧ Fills t l z ∧ Fills t w k ∧
        Beta (L i) x ∧ Beta (R i) y ∧ Beta (U j) z ∧ Beta (V j) k := by
  obtain ⟨_,ax,qx⟩ := churchRosser.mp ha
  obtain ⟨_,by',ry⟩ := churchRosser.mp hb
  obtain ⟨_,c,d⟩ := pull hs ax
  obtain ⟨_,e,f⟩ := pull ht by'
  obtain ⟨u,g,h⟩ := c.confluent e
  obtain ⟨l,w,rfl⟩ := shape (c.trans g)
  obtain ⟨_,p,j⟩ := push d g
  obtain ⟨_,p',j'⟩ := push f h
  cases j with
  | ap m1 m2 =>
    cases j' with
    | ap m3 m4 =>
      obtain ⟨i,m5,m6⟩ := stop hq (qx.trans p)
      obtain ⟨k,m7,m8⟩ := stop hr (ry.trans p')
      exact ⟨i,k,l,w,_,_,_,_,c.trans g,m1,m2,m3,m4,m5,m6,m7,m8⟩
#print axioms meet
end Phase
```
