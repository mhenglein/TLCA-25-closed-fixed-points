# Checking leastness and the two axes

19 December 2026 · [Argument](../notes/stable-recursion.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7869842685) · [First test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7869868859) · [Correction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7869898880) · [Arbitrary labels](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7869969142)

Working base 859016f53e50427c9ecca272988ebdd906b549f3. This is a test for [Intrigila's problem](../research/problem.md) in pure λβ. It gives an injection criterion and a control against using semantic uniqueness for a β upper bound. The original finite-count question remains open.

## What the proof uses

The computation of the least fixed point is related to [Graph recursion §3](../notes/graph-recursion.md#3-a-single-fixed-point-combinator). The previous permutation argument uses finite sets of tokens. A first check for stable traces, on minimal supporting sets, suggested that a witness common to the constant function and the identity would have to act as bottom. The proof in the new note bypasses any choice of trace representation.

* The key semantic risk was reversing application. Monotonicity on its own gives no bound on height. A separate review recovered the bound using a monotone lift through the stable retraction. The upper bound on U in §2 matters since abstraction followed by application is only known to be a retraction in one direction. For the two instances we use b and b applied to K²(A), both abstractions. In a restricted function space the cut in §1 needs its own justification. The coherence check uses the entire changed family below the old one in the Egli–Milner preorder.
* Another independent check found the [failure for a constant and the old I](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7869898880). In detail, write all formulas with I in place of Z and G=K(I), t=I. Then b I H reduces to I, b I I reduces to K(I), and Rᵢ(b)=b I I I H reduces to H. Also Sᵢ(G) reduces to I. So b b reaches λk.k H I. This falsifies the proposed nonnormality argument for all labels. The same check accepted the corrected strong normalization calculation for the disjoint labels.
* For arbitrary labels a converging half can enclose a divergent term. An independent review suggested the two grammars. In the first, A I H never has to inspect the operand of its final H at all. A (K²(A)) I is different, since the term on the right of k survives. It always lies in the A grammar under that binder. In a mixed call bᵤ bᵥ, the first and second labels can be completely independent. The R part yields Ω because Z discards two arguments, while the second part gives Sᵥ(G). For this reason restoration at overlaps uses the universal semantic result of §3, even at free variables. No conversion of arbitrary Yᵤ,Yᵥ is needed.
* A third reading of §§4–6 found an argument error in writing out bᵥ (K²(A)) I. The right operand of k contains the fixed k₀ even before the substitution k:=I. The grammar line and both uses in the strong normalization calculation now use k₀. It is normal for the required normal G. This agrees with the argument of Q in the main display and in the kernel check below.
* In the second grammar at identity, k₀=K(I) has a vacuous first binder. It cannot be a literal bᵥ. A waiting λk.k … … has a variable-headed body and is distinct from I by arity. These facts are needed to infer injection from a common reduct of W terms.
* The control uses the exact [Stages.Data and classifier](../formal/FrontierResearch/Stages.lean#L141), [Links.extract and advance](../formal/FrontierResearch/Links.lean#L188), and [weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284). The source blobs at the base are 3e442467c74c191da503f16c0e673f577540223d, d4e813342c1e0c24f9b3294745ff90192bb83a43 and 38f88a20c10a8ad3b1ea89e17a6d3a5cc5db25df respectively. Each original list end is an application with E=K(O), hence β-equivalent to the zero O. A common reduct of the two exposed abstractions would have to yield a smaller common reduct on the very same pair of arguments.

## Scope of the kernel check

The following uses Lean v4.33.1 with Std and no additional imports. Space states the order, compatible meets of application, and the two properties of abstraction used in §2. In particular absOrd only requires monotonicity in Berry's order on functions already obtained by application. One can extend Λ arbitrarily to functions outside its space for this interface. cut requires correct decoding only on the indicated restrictions. Every restriction is checked below the original function in Berry's order in less.

Program uses an arbitrary G, label t, and Z, the combinators K and I and the literal algebraic expansion of b at y,u. The two equations for b and b y as abstractions are explicit. Program.fixed proves the fixed equation. Program.climb gives strictly increasing chains of **all** finite lengths below any A≤b witnessing failure at a prefixed point. Program.Approx is the one use of Scott continuity and approximation. If the value at b is outside the lower interval of z, some finite-height approximant must already give a value outside, since a directed supremum of elements ≤z is ≤z. Program.least therefore compares S with every prefixed point.

Axis takes an arbitrary map H, m and a stable binary operation with the two axis laws. lower proves the formula on the lower square. compatible and above prove (1) and its upper-cone instance, and unique covers any other fixed point of H above m. The application is H=fⁿ, m=d. The construction of the models, the syntax and collision argument supplying these hypotheses, the [normal rotation](../research/claims/C003.md), and the β count of the control are ordinary arguments or explicitly linked dependencies.

The printed dependencies for fixed, compatible and unique are propext. For least they are propext, Classical.choice and Quot.sound. lower has no axioms. No new axioms or proof holes are used.

## Replay

From the checkout, with the pinned toolchain on PATH, run

```sh
cd formal
awk '/^```lean$/ {yes=1; next} /^```$/ {yes=0} yes' ../reviews/stable-recursion.md | LEAN_NUM_THREADS=1 lake env lean --stdin
```

```lean
import Std
namespace Stable25
set_option autoImplicit false
universe u

class Space (D : Type u) where
  le : D → D → Prop
  glb : D → D → D
  low : D
  ap : D → D → D
  lam : (D → D) → D
  refl : ∀ x, le x x
  tr : ∀ {x y z}, le x y → le y z → le x z
  anti : ∀ {x y}, le x y → le y x → x = y
  min : ∀ x, le low x
  left : ∀ x y, le (glb x y) x
  right : ∀ x y, le (glb x y) y
  pair : ∀ {x y z}, le x y → le x z → le x (glb y z)
  mono : ∀ {x y u v}, le x u → le y v → le (ap x y) (ap u v)
  st : ∀ {x y a b u v}, le x u → le y u → le a v → le b v →
    ap (glb x y) (glb a b) = glb (ap x a) (ap y b)
  absOrd : ∀ {x y}, (∀ a b, le a b → ap x a = glb (ap x b) (ap y a)) →
    le (lam (ap x)) (lam (ap y))
  cut : ∀ x a c, ap (lam (fun t => glb (ap x (glb t a)) c)) =
    fun t => glb (ap x (glb t a)) c

open Space
variable {D : Type u} [Space D]
local infix:50 " ⊑ " => Space.le
local infixl:65 " ⊓ " => Space.glb
local infixl:73 " ∙ₐ " => Space.ap

theorem idem {x y : D} (h : x ⊑ y) : x ⊓ y = x :=
  anti (left ..) (pair (refl x) h)
theorem idem' {x y : D} (h : x ⊑ y) : y ⊓ x = x :=
  anti (right ..) (pair h (refl x))
theorem gm {x y a b : D} (h : x ⊑ y) (e : a ⊑ b) : x ⊓ a ⊑ y ⊓ b :=
  pair (tr (left ..) h) (tr (right ..) e)

theorem stay {x y a b : D} (p : x ⊑ y) (q : a ⊑ b) :
    x ∙ₐ a = x ∙ₐ b ⊓ y ∙ₐ a := by
  have r := st p (refl y) (refl b) q
  rwa [idem p, idem' q] at r

theorem meetFun (u : D) {x y z : D} (h : x ⊑ z) (j : y ⊑ z) :
    u ∙ₐ (x ⊓ y) = u ∙ₐ x ⊓ u ∙ₐ y := by
  have r := st (refl u) (refl u) h j
  rwa [idem (refl u)] at r

theorem meetOp (a : D) {x y z : D} (h : x ⊑ z) (j : y ⊑ z) :
    (x ⊓ y) ∙ₐ a = x ∙ₐ a ⊓ y ∙ₐ a := by
  have r := st h j (refl a) (refl a)
  rwa [idem (refl a)] at r

def Bound (x : D) := ∃ b, x ⊑ b ∧ lam (ap b) = b
def sect (x a c : D) := lam (fun t => (x ∙ₐ (t ⊓ a)) ⊓ c)
def restore (x a c : D) := x ⊓ sect x a c

theorem encoded (x a c : D) : lam (ap (sect x a c)) = sect x a c := by
  unfold sect
  rw [cut]

theorem less (x a c : D) : sect x a c ⊑ lam (ap x) := by
  rw [← encoded x a c]
  apply absOrd
  intro s t h
  simp only [sect, cut]
  have e : s ⊓ (t ⊓ a) = s ⊓ a := by
    exact anti (pair (left ..) (tr (right ..) (right ..)))
      (pair (left ..) (pair (tr (left ..) h) (right ..)))
  have j : x ∙ₐ s ⊓ x ∙ₐ (t ⊓ a) = x ∙ₐ (s ⊓ a) := by
    rw [← meetFun x h (left t a), e]
  rw [← j]
  apply anti
  · exact pair (pair (tr (left ..) (right ..)) (right ..)) (tr (left ..) (left ..))
  · exact pair (pair (right ..) (tr (left ..) (left ..))) (tr (left ..) (right ..))

theorem sectMono (x a : D) {c d : D} (p : c ⊑ d) : sect x a c ⊑ sect x a d := by
  rw [← encoded x a c, ← encoded x a d]
  apply absOrd
  intro s t h
  simp only [sect, cut]
  exact anti (pair (gm (mono (refl x) (gm h (refl a))) (refl c)) (gm (refl _) p))
    (pair (tr (right ..) (left ..)) (tr (left ..) (right ..)))

theorem back {x : D} (h : Bound x) (a c y : D) :
    restore x a c ∙ₐ y = (x ∙ₐ (y ⊓ a)) ⊓ c := by
  obtain ⟨b,h,e⟩ := h
  have j : lam (ap x) ⊑ b := e ▸ (absOrd (x:=x) (y:=b) (fun _ _ q => stay h q))
  unfold restore
  rw [meetOp y h (tr (less x a c) j)]
  simp only [sect, cut]
  exact idem' (tr (left ..) (mono (refl x) (left ..)))

theorem backAt {x a c : D} (h : Bound x) (p : c ⊑ x ∙ₐ a) :
    restore x a c ∙ₐ a = c := by
  rw [back h, idem (refl a), idem' p]

inductive Height : D → Nat → Prop
  | base (x : D) : Height x 0
  | more {x y n} : Height x n → x ⊑ y → x ≠ y → Height y (n+1)

theorem extend {x y : D} {n} (p : Height x n) (q : x ⊑ y) : Height y n := by
  cases p with
  | base => exact .base _
  | @more z _ m e f g =>
    refine .more e (tr f q) ?_
    exact fun h => g (anti f (h.symm ▸ q))

theorem carry {x a : D} (h : Bound x) {y : D} {n}
    (p : Height y n) (e : y ⊑ x ∙ₐ a) : Height (restore x a y) n := by
  induction p with
  | base => exact .base _
  | @more c d _ _ cd ne ih =>
    refine .more (ih (tr cd e)) (gm (refl _) (sectMono _ _ cd)) ?_
    intro bad
    have j := backAt h (tr cd e)
    rw [bad, backAt h e] at j
    exact ne j.symm

theorem liftHeight {x a : D} {n} (h : Bound x)
    (p : Height (x ∙ₐ a) n) : Height x n :=
  extend (carry h p (refl _)) (left ..)

theorem cutBack {x a : D} {n} (h : Bound x)
    (p : Height (x ∙ₐ a) n) (q : ¬ Height x (n+1)) (y : D) :
    x ∙ₐ y = x ∙ₐ (y ⊓ a) := by
  have e : restore x a (x ∙ₐ a) = x := by
    apply Classical.byContradiction
    exact fun ne => q (.more (carry h p (refl _)) (left ..) ne)
  have r := back h a (x ∙ₐ a) y
  rw [e, idem (mono (refl x) (right ..))] at r
  exact r

structure Program (D : Type u) [Space D] where
  G : D
  I : D
  K : D → D
  b : D
  t : D
  Z : D
  i : ∀ x, I ∙ₐ x = x
  k : ∀ x y, K x ∙ₐ y = x
  body : ∀ y u, b ∙ₐ y ∙ₐ u =
    u ∙ₐ (y ∙ₐ t ∙ₐ Z ∙ₐ I ∙ₐ (K (K I))) ∙ₐ (y ∙ₐ (y ∙ₐ (K (K y)) ∙ₐ I) ∙ₐ (K G))
  fst : lam (ap b) = b
  snd : ∀ y, lam (ap (b ∙ₐ y)) = b ∙ₐ y

namespace Program
variable (P : Program D)
def J := P.K P.G
def B (a : D) := a ∙ₐ P.K (P.K a)
def Q (a : D) := P.B a ∙ₐ P.I
def W (a : D) := P.b ∙ₐ a ∙ₐ P.J
def S := P.W P.b

theorem outer (a : D) : P.W a = P.G ∙ₐ (a ∙ₐ P.Q a ∙ₐ P.J) := by
  simp only [W,J,P.body,P.k,Q,B]

theorem equalAux (a : D) :
    P.b ∙ₐ P.K (P.K a) ∙ₐ P.I = a ∙ₐ P.I ∙ₐ P.K (P.K P.I) ∙ₐ a := by
  simp only [P.body,P.k,P.i]

theorem contract {a : D} (h : a ⊑ P.b) : P.Q a ⊑ a := by
  have j : P.b ∙ₐ P.I ∙ₐ P.K (P.K P.I) = P.I := by rw [P.body, P.k, P.k]
  have g := mono (mono h (refl P.I)) (refl (P.K (P.K P.I)))
  rw [j] at g
  have z := mono g (refl a)
  rw [P.i] at z
  have l := mono (mono h (refl (P.K (P.K a)))) (refl P.I)
  rw [P.equalAux] at l
  exact tr l z

theorem fixed : P.S = P.G ∙ₐ P.S := by
  have j : P.Q P.b = P.b := by
    unfold Q B
    rw [P.equalAux, P.body, P.k, P.k, P.i]
  have p := P.outer P.b
  rw [j] at p
  exact p

theorem key (x : D) : (P.J ⊓ P.I) ∙ₐ x = low := by
  have h := stay (left P.J P.I) (min x)
  have l : (P.J ⊓ P.I) ∙ₐ x ⊑ P.G := by
    have r := mono (left P.J P.I) (refl x)
    unfold J at r
    rwa [P.k] at r
  rw [show P.J ∙ₐ low = P.G from P.k _ _, idem l] at h
  have r := mono (right P.J P.I) (refl low)
  rw [P.i] at r
  exact anti (tr (leq h.symm) r) (min _)
where
  leq {a b : D} (p : a = b) : a ⊑ b := p ▸ refl _

include P in
theorem lowApp (x : D) : low ∙ₐ x = low := by
  have h := mono (min (P.K low)) (refl x)
  rw [P.k] at h
  exact anti h (min _)

theorem vanish (y : D) : (P.b ∙ₐ y) ∙ₐ (P.J ⊓ P.I) = low := by
  rw [P.body, P.key, P.lowApp]

theorem zeroCost {a : D} {n : Nat} (h : a ⊑ P.b) (eq : P.Q a = a)
    (p : Height a n) (q : ¬ Height a (n+1)) : a ∙ₐ a ∙ₐ P.J = low := by
  have ha : Bound a := ⟨P.b,h,P.fst⟩
  have hb : Bound (P.B a) := ⟨_,mono h (refl _),P.snd _⟩
  have e : Height (P.B a ∙ₐ P.I) n := (show Height (P.Q a) n from eq.symm ▸ p)
  have g : Height (P.B a) n := liftHeight hb e
  have t : ¬ Height (P.B a) (n+1) := fun hx => q (liftHeight ha hx)
  have l : a ∙ₐ a ⊑ P.B a := by
    rw [cutBack ha g q a]
    exact mono (refl _) (right ..)
  have h0 := cutBack hb e t P.J
  have l' : P.B a ∙ₐ P.J ⊑ low := by
    rw [h0, ← P.vanish (P.K (P.K a))]
    exact mono (mono h (refl _)) (refl _)
  exact anti (tr (mono l (refl _)) l') (min _)

theorem climb {z : D} (closed : P.G ∙ₐ z ⊑ z) (n : Nat)
    {a : D} (h : a ⊑ P.b) (bad : ¬ P.W a ⊑ z) : Height a n := by
  induction n generalizing a with
  | zero => exact .base _
  | succ n ih =>
    have r : ¬ a ∙ₐ P.Q a ∙ₐ P.J ⊑ z := by
      intro j
      apply bad
      rw [P.outer]
      exact tr (mono (refl _) j) closed
    have qa := P.contract h
    have v := ih (tr qa h) (fun u => r (tr (mono (mono h (refl _)) (refl _)) u))
    by_cases eq : P.Q a = a
    · rw [eq] at v r
      apply Classical.byContradiction
      intro no
      apply r
      rw [P.zeroCost h eq v no]
      exact min _
    · exact .more v qa eq

def Approx (b : D) : Prop :=
  ∀ k z, (¬ b ∙ₐ b ∙ₐ k ⊑ z) → ∃ a n, a ⊑ b ∧ (¬ Height a n) ∧ (¬ b ∙ₐ a ∙ₐ k ⊑ z)

theorem least (h : Approx P.b) {z : D} (p : P.G ∙ₐ z ⊑ z) : P.S ⊑ z := by
  apply Classical.byContradiction
  intro q
  obtain ⟨a,n,l,e,r⟩ := h P.J z q
  exact e (P.climb p n l r)

#print axioms fixed
#print axioms least
end Program

structure Axis (H : D → D) (m : D) where
  M : D → D → D
  hor : ∀ x, M x m = H x
  ver : ∀ y, M m y = H y
  sm : ∀ {x y u v}, x ⊑ u → y ⊑ v → M x y ⊑ M u v
  ss : ∀ {x y a b u v}, x ⊑ u → y ⊑ u → a ⊑ v → b ⊑ v →
    M (x ⊓ y) (a ⊓ b) = M x a ⊓ M y b

namespace Axis
variable {m : D} {H : D → D} (A : Axis H m)
include A

theorem hm {x y : D} (h : x ⊑ y) : H x ⊑ H y := by
  rw [← A.hor, ← A.hor y]
  exact A.sm h (refl _)

theorem diagonal {x : D} (h : x ⊑ m) : A.M x x = H x := by
  have q := A.ss h (refl m) (refl m) h
  rwa [idem h, idem' h, A.hor, A.ver, idem (refl _)] at q

theorem lower {x y : D} (h : x ⊑ m) (p : y ⊑ m) :
    A.M x y = H (x ⊓ y) := by
  have a := A.ss h (refl m) (refl m) p
  have b := A.ss h p (refl m) (refl m)
  rw [idem h, idem' p, A.hor, A.ver] at a
  rw [idem (refl m), A.hor, A.hor, A.hor] at b
  exact a.trans b.symm

theorem compatible {x z : D} (a : x ⊑ z) (b : m ⊑ z) : H x = H (x ⊓ m) := by
  have u : m ⊓ x = x ⊓ m :=
    anti (pair (right ..) (left ..)) (pair (right ..) (left ..))
  have e := A.ss a b b a
  rwa [u, A.diagonal (right x m), A.hor, A.ver, idem (refl _), eq_comm] at e

theorem above {x : D} (h : m ⊑ x) : H x = H m := by
  rw [A.compatible (refl x) h, idem' h]

theorem unique {x : D} (f : H m = m) (p : H x = x) (h : m ⊑ x) : x = m :=
  p.symm.trans ((A.above h).trans f)
#print axioms lower
#print axioms compatible
#print axioms unique
end Axis
end Stable25
```
