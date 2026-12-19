# Checks on the carried paths

19 December 2026 · [Argument](../notes/carried-activations.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7863364257) · Based on `809818d0e4a031ee91bdbdcc776d169b9235fcfb` with the disjoint census updates through `271620488a145f0e7cbc120a236d7ba513e445d8`.

## Mathematical review

The question was whether the comparison already paid for the decoder when it enters the payload. Paying for an arbitrary completion of that payload could use extra work. Two independent readers checked the different parts.

* At an apparent counterexample with the final argument waiting, the positive display through the application stop is essential. Extend **before** descending to keep one choice remaining even past the original terminal. Normalize both pieces at once and compare labels at the common reduct. If the decoded payload is then abandoned, use the first subsequent fresh raw, wherever the intervening default choices go. The approval reached from there also contradicts the starting minimum. The first reader checked this argument and proposed the two extra rounds in (2).
* Keep the old birth indices from cᵢ on their actual paths. For new births in waves, the parent index is normal and no price for normalizing its input is needed. The second reader checked the zero-price default, S guards and wave construction. Indeed the old A A I default would have redexes inside both halves, so cancellation of a forced first step there would be unjustified.
* A second pass checked the bound on the excess. At Bᵢ=0, repeating Eᵢ is possible because its indicated payload **is** xᵢ. In (8) the case k ≥ d still spends at least (k+1)/2 since k+1 ≤ 2d. In (7) the use of i+1 inside the multiple of Bᵢ is important. A large coefficient at an unbounded address cannot be used to estimate R until the contributing addresses have been bounded.
* The [test on field length](../notes/return-across-prints.md#finding-all-cycles-below-a-bound) also works after bounding all comparisons per period and their addresses. Sum the depth costs around the period. Each decoding can restore at most five after ten choices. This would bound all the intervening choices. The new part of the search is that (3)–(7) give the required first bound from **only** the prescribed excess on positive-cost visits. Merely summing the earlier depth costs does not impose (3) on the actual firing paths.

The activation price has a separate proof in Lean on the unlabelled syntax. The correspondence of paths, coverage on all fixed inputs, negative trials and the infinite route arguments are ordinary mathematical proofs. No separation result is inferred.

## Replay

The first question is whether one may debit H+2 even when the outer firing simultaneously develops the body of a binder. `Guard.fired` uses the [existing definition of the serial delay](../formal/FrontierResearch/Directed/Delay.lean) and the `spine` and `consume` part of the [previous replay](../experiments/bounded-reading/trace.py). There are i operator rounds, one firing with a specified parallel body step, and j remaining rounds. The common reduct has price at most j from the decoded side. The premise `decode` starts immediately after firing the normal code. The proof assumes the stated reductions to the preparation and from that contractum, with no condition on other reduction orders.

The second question is whether the two accounts suffice to give a finite search bound, even if a long run on a zero-cost visit is omitted in (6). `CyclePrice.eq8` checks the local depth calculation. `CyclePrice.cycle` takes a finite list with the sum of next values equal to the sum of departing values. It uses the upper bound on charges from (4) with the extra w omitted, and the depth bounds (1) and (8). It proves bounds on both the sum of address weights and the total comparisons. For larger guards the lower bound (5) suffices for this premise. The inputs b,m are the two maxima in §6 of the argument, with b*T = R. No claim of finding such a cycle is part of the test. The separate `CyclePrice.growth` checks the two local inequalities of §7 with r equal to the next price plus the next guard. The subsequent product induction is the one in the [earlier replay](return-across-prints.md#numerical-replay).

From `formal/` with the pinned toolchain run

```sh
awk '/^```lean$/ {yes=1; next} /^```$/ {yes=0} yes' ../reviews/carried-activations.md | LEAN_NUM_THREADS=1 lake env lean --stdin
```

```text
'Guard.fired' depends on axioms: [propext, Quot.sound]
'CyclePrice.growth' depends on axioms: [propext, Quot.sound]
'CyclePrice.eq8' depends on axioms: [propext, Quot.sound]
'CyclePrice.cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```lean
import FrontierResearch.Directed.Delay

namespace Guard
open FrontierResearch T Factor Directed Directed.Budget Directed.Delay
local infixl:70 " ·ₗ " => T.app
variable {i j : Nat} {m y a u : Closed} {t : T (Option Empty)}

def spine (h : Nat) (a : Closed) := chain h (suspend h I) ·ₗ a

theorem consume (h : Nat) (n : normal a = true) (d : Rounds i (spine h a) (lam t)) :
    ∃ k, i = k+h ∧ Rounds k (I ·ₗ a) (lam t) := by
  induction h generalizing i with
  | zero => exact ⟨i,rfl,d⟩
  | succ h ih =>
    unfold spine at d
    rw [chain,suspend] at d
    have tickI := ((tick (suspendNormal h (m := I) rfl)).spine h).arg n
    obtain ⟨k,g,p⟩ := tickI.spend d
    obtain ⟨l,e,q⟩ := ih p
    exact ⟨l,by omega,q⟩

theorem identityTick (n : normal a = true) : Tick (I ·ₗ a) a := by
  refine ⟨rfl,?_⟩
  intro v d
  cases d with
  | app l r =>
    left
    rw [normalRigid (m := I) rfl l,normalRigid n r]
  | root l r =>
    right
    rw [normalRigid (m := var (A := Option Empty) none) rfl l,normalRigid n r]
    rfl

theorem fired {w t' : T (Option Empty)} (h : Nat)
    (n : normal (lam w) = true) (prep : Red m (spine h (lam w)))
    (decode : Red (sub (plug I) w) y)
    (p : Rounds i m (lam t)) (fire : Par t t')
    (tail : Rounds j (sub (plug I) t') u) :
    h + 2 + j ≤ i + 1 + j ∧ Compare j y u := by
  obtain ⟨v,z,g⟩ := rectangle p prep
  obtain ⟨l,hl⟩ := count g
  obtain ⟨v',rfl,d⟩ := Budget.binder hl
  obtain ⟨k,e,z'⟩ := consume _ n z
  obtain ⟨r,f,z''⟩ := (identityTick n).spend z'
  have a := Rigid.eq (normalRigid n) (erase z'')
  injection a with he
  subst v'
  obtain ⟨t'',d',g'⟩ := (erase d).strip fire
  have ne : normal w = true := n
  have hh := normalRigid ne d'
  subst t''
  have part : Red (sub (plug I) t') (sub (plug I) w) :=
    g'.map (f := sub (plug I)) (fun l => l.contract (.refl _))
  have chain : Compare j (sub (plug I) t') u := ⟨_,tail,.refl⟩
  exact ⟨by omega,chain.left (part.trans decode)⟩

#print axioms fired
end Guard

namespace CyclePrice

structure Visit where
  i : Nat
  A : Nat
  B : Nat
  k : Nat
  f : Nat
  C : Nat
  D : Nat
  next : Nat

def total (g : Visit → Nat) : List Visit → Nat
  | [] => 0
  | v::vs => g v + total g vs

def excess (v : Visit) := if v.B = 0 then 0 else v.k - v.f
def paid (v : Visit) := v.B * v.k + v.C
def spent (v : Visit) := v.C + v.B * (v.f + v.i + 1) + v.i + 3
def calls (v : Visit) := v.k + 1
def mass (v : Visit) := v.i + 3

theorem eq8 (d k N z next : Nat)
    (h : k+1 ≤ 2*d) (n : z ≤ N) (p : next+1 ≤ d-(k+1)+z) :
    2*next + k+1 ≤ 2*(N+d) := by omega

theorem member (g : Visit → Nat) {vs : List Visit} {v : Visit} (h : v ∈ vs) :
    g v ≤ total g vs := by
  induction vs with
  | nil => simp at h
  | cons w ws ih =>
    rw [total]
    rcases List.mem_cons.mp h with rfl|l
    · omega
    · exact Nat.le_trans (ih l) (Nat.le_add_left _ _)

theorem budget {vs : List Visit} {T b : Nat} (limit : total excess vs ≤ T)
    (cap : ∀ v ∈ vs, v.i < T → v.B ≤ b) :
    total paid vs + total mass vs ≤ total spent vs + b * total excess vs := by
  induction vs with
  | nil => simp [total]
  | cons v vs ih =>
    have hx : excess v ≤ T := Nat.le_trans (member excess (by simp : v ∈ v::vs)) limit
    have unit : paid v + mass v ≤ spent v + b * excess v := by
      unfold paid mass spent
      by_cases hr : v.k ≤ v.f + v.i + 1
      · have := Nat.mul_le_mul_left v.B hr
        omega
      by_cases hb : v.B = 0
      · simp [hb]
        omega
      simp only [excess,if_neg hb] at hx ⊢
      have small := cap v (by simp) (by omega)
      have m := Nat.mul_le_mul_right (v.k - v.f) small
      have bound := Nat.mul_le_mul_left v.B
        (show v.k ≤ v.f + v.i + 1 + (v.k - v.f) by omega)
      rw [Nat.mul_add] at bound
      omega
    rw [total] at limit
    have h := ih (by omega) (fun w hw => cap w (by simp [hw]))
    simp only [total,Nat.mul_add]
    omega

def priceOK (v : Visit) : Prop :=
  if v.B = 0 then 2*v.next + calls v ≤ 2*v.D
  else v.next ≤ v.D + (v.A-1) * calls v ∧ 1 ≤ v.A

theorem tailCost {vs : List Visit} {T R m : Nat}
    (limit : total excess vs ≤ T) (bound : total mass vs ≤ R)
    (cap : ∀ v ∈ vs, v.i < R → 2*v.A*(v.f+T+1) ≤ m)
    (ok : ∀ v ∈ vs, priceOK v) :
    2*total Visit.next vs + total calls vs ≤ 2*total Visit.D vs + m * total mass vs := by
  induction vs with
  | nil => simp [total]
  | cons v vs ih =>
    have hx : excess v ≤ T := Nat.le_trans (member excess (by simp : v ∈ v::vs)) limit
    have hm : mass v ≤ R := Nat.le_trans (member mass (by simp : v ∈ v::vs)) bound
    have one := ok v (by simp)
    have cost : 2*v.next + calls v ≤ 2*v.D + m * mass v := by
      unfold priceOK at one
      split at one
      · omega
      next b =>
        simp only [excess,if_neg b] at hx
        have cm := cap v (by simp) (by unfold mass at hm; omega)
        have h := Nat.mul_le_mul_left (2*v.A)
          (show calls v ≤ v.f+T+1 by unfold calls; omega)
        have e : 2*v.A*calls v = 2*((v.A-1)*calls v) + 2*calls v := by
          conv => lhs; arg 1; arg 2; rw [← Nat.sub_add_cancel one.2]
          rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.mul_assoc]
        have mm := Nat.mul_le_mul_left m (show 1 ≤ mass v by unfold mass; omega)
        omega
    rw [total] at limit bound
    have h := ih (by omega) (by omega)
      (fun w hw => cap w (by simp [hw])) (fun w hw => ok w (by simp [hw]))
    simp only [total,Nat.mul_add]
    omega

theorem cycle {vs : List Visit} {T b m : Nat} (limit : total excess vs ≤ T)
    (cap : ∀ v ∈ vs, v.i < T → v.B ≤ b)
    (cap' : ∀ v ∈ vs, v.i < b*T → 2*v.A*(v.f+T+1) ≤ m)
    (ok : ∀ v ∈ vs, priceOK v)
    (roundTrip : total Visit.next vs = total Visit.D vs)
    (account : total spent vs ≤ total paid vs) :
    total mass vs ≤ b*T ∧ total calls vs ≤ m * (b*T) := by
  have h := budget limit cap
  have l := Nat.mul_le_mul_left b limit
  have q : total mass vs ≤ b*T := by omega
  have c := tailCost limit q cap' ok
  have := Nat.mul_le_mul_left m q
  omega

theorem growth (D E p r h a b k f c : Nat)
    (credit : r + 2 ≤ p + b*k + c)
    (size : k+1 ≤ 2*D) (head : h ≥ c + b*f + (a-1)*(f+1))
    (cost : E+5 ≤ D + (a-1)*(k+1))
    (free : b = 0 → 2*E + k+1 ≤ 2*D) :
    ((b=0 ∨ k ≤ f) → E+r < D+p+h) ∧
    E+r+1 < (2*(a+b)+1)*(D+p+h+1) := by
  constructor
  · rintro (zero|small)
    · have := free zero
      simp only [zero,Nat.zero_mul] at credit
      omega
    · have := Nat.mul_le_mul_left b small
      have := Nat.mul_le_mul_left (a-1) (show k+1 ≤ f+1 by omega)
      omega
  · have u := Nat.mul_le_mul_left b (show k ≤ 2*D by omega)
    have v := Nat.mul_le_mul_left (a-1) size
    have w := Nat.mul_le_mul_right (2*D) (show a-1 ≤ a by omega)
    have z := Nat.mul_le_mul_left (2*(a+b)) (show D ≤ D+p+h+1 by omega)
    rw [Nat.add_mul,Nat.one_mul]
    conv at z =>
      lhs
      rw [Nat.mul_add,Nat.add_mul, Nat.mul_comm 2 a, Nat.mul_comm 2 b,
        Nat.mul_assoc,Nat.mul_assoc]
    omega

#print axioms growth
#print axioms eq8
#print axioms cycle
end CyclePrice
```
