# Review and replay of the finite graph rule

19 December 2026 · [Note](../notes/forward-certificates.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7866507098) · started at b7c4bfd4536180ea6b3e3ed53f9e4a034114f28e and rechecked above the disjoint census update e78801a471b2478c8292f73dab501482fe0d5f3a.

**Status.** Ordinary proofs, with a focused Lean replay of the counter, the two descents, and the use of directed comparisons. The operator has count ℵ₀. The [unrestricted problem](../research/problem.md) remains open.

## What changed during falsification

* The earlier [full development proposal](../notes/closed-replacements.md#6-the-other-fixed-classes) handles the two normal codes at normal labels by the indicated literal path. At a reducible tag that calculation replaces t by t*. It does not prove the literal return to the same text. The graph test works with the tag left free. It also permits starting with a child already appended, which cannot be removed by forward reduction of that field. We did not assume an arbitrary fixedness proof has the required direction.
* Storing a full tail with extra V children directly in the outer parameters would leave calls in places outside the arbitrary slots of the replacement proof. We changed the K terminal so the parameter can record the same number by a sequence of two-binder redex contractions, with no V in the parameter. In the final program, even after arbitrary changes in the appended payloads at X, the entire changed forest can be requested again.
* A total width estimate gives only two children per wave. The two persistent marks in the decoder are disjoint, so the suffix is strictly to the right of the chosen branch. A front adds nothing there for an old choice. A new root can have more to its right, which is why the proof of the starting bound uses induction on the allowance before minimizing the difference.
* In a first proof of separation of the tags, minimizing the size of a common reduct would have required pulling the selected copies back through the completion to a finished field. The normal driver instead saves a directed round and works at every positive growth, including equal rates. There is no small-endpoint hypothesis.

## Independent checks

One independent read-only reviewer checked the generators, decoder, exact head stops and the replacement proof before and after the neutral counter change. They verified that the surviving suffix must be at level zero, that the marks cannot be substituted into each other, and that a variable head is needed at free t for N. These details are now explicit. A second checked the graph argument and the return family, including the charge at a birth, the uniformity over parameter values and the threshold case. They proposed the normal driver and pointed out the subadditivity and parallel back calculation giving (5) in its sharpened form. Both read the resulting ordinary arguments in their respective scopes. Neither review is a formalization of the list construction.

Compared with [the projected example](../notes/lifted-fiber.md#1-what-survives) the feature here is the simultaneous replacement property, graph rule and strict cost boundary read from positions in the inner list. Compared with [the width bound](../notes/forced-children.md#2-an-elementary-lower-bound-on-a-single-input) there are two lists, a rule paying for non-forward comparisons, and a right-hand suffix that grows once per wave on old choices. No claim of priority outside the project is needed for these proofs.

## How the Lean hypotheses are discharged

Use the repository [parallel budget](../formal/FrontierResearch/Directed/Budget.lean#L52) and [development](../formal/FrontierResearch/FastestPoint/Development.lean#L10). No axioms, proof holes or generated declarations are added to the project.

1. The counter is literal syntax with de Bruijn variables. The replay proves its full development, the reduction supplying the argument, and the simultaneous round bound. For the W comparisons in §5, B in `cannotJoin` consists of the forbidden pairs, either W against X, or two W with inequivalent tags. The zero and next hypotheses are the head-factorization and slot-reading arguments in the note. The Lean proof handles the saving and the descent.
2. Let b denote the integer cutoff, U the normalized raw outputs of K and Z the right targets in §4. `Hits U Z h j` is existence of a raw at directed cost at most h. The first hypothesis in `distinct` is the reading from the first empty layer. A birth at index j+1 gives a strictly smaller allowance. For the second hypothesis we use the following explicit integral ranks to implement the finite graph argument.
3. For a chosen graph with m vertices and padding N, take p > m+N. Give each edge from state i weight p(cᵢ−b)+1. Every simple cycle is strictly negative, hence so is every nonempty closed walk. Give each state the maximum total weight w of a path starting there, allowing the empty path. It suffices to consider simple paths, so 0 ≤ w ≤ p(N−1)+m. For every old successor of rank t,

       p cᵢ + t < w + p b.

   Give the initial raw rank zero. At padding depth l<N give the current term rank l(pb−1). This works across the last padding edge too, since p(N−1)+m < N(pb−1). The relation L consists of the initial term, the remaining padding terms and all the graph instances paired with these ranks. It may have several ranks at one term. Take M to be p times a common upper bound on initial widths plus costs within this submission.
4. At a padding step the comparison at cost zero is to its literal layer, obtainable from the raw or already present. Else use §1. The Lean proof composes it with the current comparison by the directed triangle. The remaining premise reads this field. A fresh selection gives a raw with cost strictly less than c+h. The state has at least one successor, so p c ≤ w+p b. An old selection gives the inequality in (3), hence p(bi) ≤ p h+w+M, and the corresponding instance with rank t. This proves the two alternatives of `entry` by the ordinary list argument.
5. `Run` forgets the terms after that reading. A step without a birth decreases the corrected score p h+w−p b i with a fixed lower bound in that graph. `escape` forces a birth with strictly smaller unscaled score than at the initial raw. `noRaw` rules it out by strong induction. The scaling p and M are **local to one raw**, with no assumption that they are bounded over all trials.

The code does not certify the numerical recursion theorem, compiler, residual reading, construction of ranks from the finite graph, or the entire cardinality theorem. It checks the displayed interfaces under their stated hypotheses.

## Replay

Run in the checkout using the pinned v4.33.1 environment. The following command passes just the Lean block to stdin.

```sh
cd formal
awk '/^```lean$/ {yes=1; next} /^```$/ {yes=0} yes' ../reviews/forward-certificates.md | lake env lean --stdin
```

The replay passed with one Lean thread. The first four printed theorems report `propext` and `Quot.sound`. The last two additionally report `Classical.choice`.

```lean
import FrontierResearch.FastestPoint.Development
import FrontierResearch.Contexts
open FrontierResearch T Directed.Budget FastestPoint.Development
namespace ProofGraphs
local infixl:70 " ⋅ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {s t x y z : T A} {n : Nat}

def D : T A := lam (lam
  (var none ⋅ₗ (var (some none) ⋅ₗ var (some none))))

def R : Nat → T A
  | 0 => D ⋅ₗ D
  | n+1 => lam (var none ⋅ₗ ren some (R n))

theorem tick (i : Nat) : dev (R i : T A) = R (i+1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change lam (var none ⋅ₗ dev (ren some (R i : T A))) = _
    rw [devRen, ih]
    rfl

theorem supply (i : Nat) (z : T A) : Red (R (i+1) ⋅ₗ z) (z ⋅ₗ R i) := by
  rw [R]
  apply Red.trans (.step (.root (.refl _) (.refl _)) .refl)
  simp only [sub,plug,cancel]
  exact .refl

theorem advance (i n : Nat) : Rounds n (R i : T A) (R (i+n)) := by
  induction n generalizing i with
  | zero => exact .done
  | succ n ih =>
    have e := all (R i : T A)
    rw [tick] at e
    rw [show i+(n+1)=i+1+n by omega]
    exact .more e (ih _)


theorem saving (a : Compare (n+1) x y) (b : Red (dev x) z) : Compare n z y := by
  obtain ⟨w,c,e⟩ := a
  cases c with
  | more r v =>
    exact (Compare.left (show Compare n _ y from ⟨w,v,e⟩)
      ((Red.step (finish r) .refl).trans b))

theorem cannotJoin (B : T A → T A → Prop)
    (zero : ∀ a b, B a b → ¬ Red b a)
    (next : ∀ a b, B a b → ∃ z, Red (dev a) z ∧
      ∀ k, Compare k z b → ∃ c d, B c d ∧ Compare k c d)
    (a b : T A) (e : B a b) : ¬ Beta a b := by
  intro eq
  obtain ⟨k,l⟩ := compareIff.mp eq
  clear eq
  induction k generalizing a b with
  | zero =>
    obtain ⟨_,r,v⟩ := l
    cases r
    exact zero _ _ e v
  | succ k ih =>
    obtain ⟨z,r,t⟩ := next _ _ e
    obtain ⟨c,d,u,v⟩ := t k (saving l r)
    exact ih _ _ u v

def Run (P : Nat → Nat → Prop) (b h j : Nat) : Prop :=
  ∃ (p M : Nat) (S : Nat → Nat → Nat → Prop), 0 < p ∧ S h j 0 ∧
    ∀ u i w, S u i w →
      (∃ v, P v (i+1) ∧ p*v < p*u+w+p*b) ∨
      (p*(b*i) ≤ p*u+w+M ∧
        ∃ v t, S v (i+1) t ∧ p*v+t < p*u+w+p*b)

theorem start (P : Nat → Nat → Prop) (b : Nat)
    (first : ∀ h i, P h i → b*i ≤ h ∨ ∃ k, k < h ∧ P k (i+1))
    (h i : Nat) (a : P h i) : b*i ≤ h := by
  induction h using Nat.strongRecOn generalizing i with
  | ind h ih =>
    rcases first h i a with e | ⟨k,l,y⟩
    · exact e
    have z := ih k l _ y
    rw [Nat.mul_succ] at z
    omega

theorem escape (P : Nat → Nat → Prop) {b h j : Nat}
    (r : Run P b h j) : ∃ v i, P v i ∧ v+b*j < h+b*i := by
  obtain ⟨p,M,S,_,s,f⟩ := r
  suffices ∀ n u i w, S u i w → p*u+w+p*(b*j) ≤ p*h+p*(b*i) →
      p*u+w+M < p*(b*i) + n → ∃ v l, P v l ∧ v+b*j < h+b*l by
    exact this (p*h+M+1) h j 0 s (by omega) (by omega)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u i w e l c
    rcases f u i w e with ⟨v,x,y⟩ | ⟨a,v,t,z,y⟩
    · refine ⟨v,i+1,x,Nat.lt_of_mul_lt_mul_left (a := p) ?_⟩
      rw [Nat.mul_add p v, Nat.mul_add p h, Nat.mul_succ, Nat.mul_add p (b*i)]
      omega
    · refine ih (p*v+t+M+1-p*(b*(i+1))) ?_ v (i+1) t z ?_ ?_ <;>
        rw [Nat.mul_succ, Nat.mul_add p (b*i)] <;> omega

theorem noRaw (P : Nat → Nat → Prop) (b : Nat)
    (first : ∀ h i, P h i → b*i ≤ h ∨ ∃ k, k < h ∧ P k (i+1))
    (all : ∀ h j, P h j → Run P b h j)
    (h j : Nat) (e : P h j) : False := by
  suffices ∀ n h j, P h j → h < b*j+n → False from this (h+1) h j e (by omega)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h j u m
    have k := start P b first h j u
    obtain ⟨v,i,d,l⟩ := escape P (all h j u)
    exact ih (h-b*j) (by omega) v i d (by omega)

def Hits (U : T A → Prop) (Z : Nat → T A) (h j : Nat) :=
  ∃ y, U y ∧ Compare h y (Z j)

theorem distinct {U : T A → Prop} {Z : Nat → T A} {b : Nat}
    (first : ∀ h i, Hits U Z h i → b*i ≤ h ∨ ∃ k, k < h ∧ Hits U Z k (i+1))
    (entry : ∀ y, U y → ∃ (p M : Nat) (L : T A → Nat → Prop),
      0 < p ∧ L y 0 ∧ ∀ q w, L q w →
        ∃ (E : T A) (c : Nat), Compare c E q ∧
          ∀ h i, Compare (c+h) E (Z i) →
            (∃ v, Hits U Z v (i+1) ∧ v < c+h ∧ p*c ≤ w+p*b) ∨
            (p*(b*i) ≤ p*h+w+M ∧
              ∃ q' t, L q' t ∧ Compare (c+h) q' (Z (i+1)) ∧ p*c+t < w+p*b))
    (v : T A) (u : U v) (j : Nat) : ¬ Beta v (Z j) := by
  intro eq
  obtain ⟨k,m⟩ := compareIff.mp eq
  refine noRaw (Hits U Z) b first ?_ k j ⟨v,u,m⟩
  rintro h i ⟨y,e,d⟩
  obtain ⟨p,M,L,pos,base,step⟩ := entry y e
  refine ⟨p,M,fun r a w => ∃ q, L q w ∧ Compare r q (Z a),pos,⟨y,base,d⟩,?_⟩
  rintro r a w ⟨q,z,l⟩
  obtain ⟨E,c,cost,read⟩ := step _ _ z
  rcases read r a (cost.right l) with ⟨n,t,s,o⟩ | ⟨g,q',t,l',w',s⟩
  · have h' := Nat.mul_lt_mul_of_pos_left s pos
    rw [Nat.mul_add] at h'
    exact Or.inl ⟨n,t,by omega⟩
  · exact Or.inr ⟨g,c+r,t,⟨q',l',w'⟩,by rw [Nat.mul_add]; omega⟩

#print axioms tick
#print axioms supply
#print axioms advance
#print axioms cannotJoin
#print axioms noRaw
#print axioms distinct
end ProofGraphs
```
