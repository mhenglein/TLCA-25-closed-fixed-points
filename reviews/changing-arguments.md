# Review of repeated calls with changing arguments

15 December 2026 · [Plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7734298816) · [Proof](../notes/changing-arguments.md) · local base 68a71fb0f2a33b03ecdc937aa7d787fb36953102

## Attempts and independent checks

* Trying to subtract the head delay while keeping the current stack literal runs into the [parallel sibling example](../notes/regular-separation.md#why-a-delay-in-the-spelling-need-not-pay-for-the-next-comparison). Allowing the arguments to move still leaves a target that might itself reach the pending call, including in a segment with no intervening displays. This motivated counting actual pending copies.
* In the [first family](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7734454530), the third special binder λa.Q J (N N Q a) can expose more binders. A bare count would be wrong there. The [repair](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7734654217) was to put the code last. Iterating a single matching in this form suggested linear width. The [new family](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7734879794) permits switching a whole fixed self-application inside a reduct. The final result uses only this latter construction.
* One independent check examined the doubling step, including where the seeds came from. An unmarked occurrence with identical syntax does not count as a projected activation. Another checked inverse alignment and recovery of the open components. A separate reading of the nonnormal case checked that a nested opposite mark inside an ignored label cannot contribute an activation. The two halves may have reduced differently, as tested in the traces. The reversal uses the projected correspondence and β at whole leaves. There is no claim of a forward path for recoloring.
* A final reading of the note caught a missing case in §6. An operator unable to expose a binder may reach a rigid head if it has free local names. In that case we descend by the trailing argument count. Only the genuinely divergent case needs cofinality. For a jump one can extend the prefix before entering the stored argument. The proof does not assert that the original early prefix already contained the copied events.
* [A131](../notes/hidden-demand.md#1-results) uses lengths and a chosen gate to prove an earlier call of the final arity. [Power estimates](../notes/pointed-tests.md#4-what-a-finite-list-forces) concern aggregate visits. Here the selected activations for an entire ancestry are related at every column, with no direct supply across the resulting rows. The method of [open-speed](../notes/open-speed.md#2-transporting-a-supply-of-an-argument) uses [Peng §3](https://hexagonmath.org/pdf/2612.01327v1#page=5). No claim of priority. The argument does not exclude all computations obeying this bound or all fixed sets with no access to the terminal variable. The original count remains open.

## Checks on actual reductions

Run `python3.12 -B experiments/changing-arguments/trace.py`. Python 3.12.4. SHA-256 for [source](../experiments/changing-arguments/trace.py) and [output](../results/changing-arguments/trace.json) respectively

    367b2e402a833d670fd057f53e9b7a66d9edf43cecbf788f474fd9443a068748
    724380388b84b39e6e68dca258e60ae3c0127179942a6ece58c20475b9211cb5

The [label tracker](../experiments/open-speed/trace.py) checks erasure with the [two implementations](../experiments/regular-separation/probe.py), using indices and fresh names. Each explicit contraction uses both substitutions. The eight setup steps agree for all 144 mixed pairs from four operators and six labels, including nested and divergent ones.

At F = λx a.a (x I), a trace through the thirteenth activation has the same ranks, tokens, stack lengths and segments at four different tags. The first stack is empty, all later ones contain I. After one to four complete developments there are 177, 175, 172 and 168 retained events respectively. Their positions among survivors and every direct supply edge between them agree. To distinguish siblings from ancestors use F = λx a.a x x, L = λr s.I and the receiver λu v.u (λk z.v L). The three observed activations at positions 0, 15 and 30 have ranks 0, 1 and 1. The latter two have exactly the first as supplier. The head bound of 384 gives UNKNOWN on exhaustion.

### A genuine collision with inactive leaves

For the collision alone use another normal code. The setup in (1) needs only Q I =β F. Put E = λl r.I and write P_i(a) for the normal half with the i-th Boolean tag and code Q(a). All binders are fresh.

    Q(a) = λj.j a a j
    H_i(a,j,x) = j (λs.x) (j P_i(a) P_i(a))
    A = λa j x.j E H₀(a,j,x) H₁(a,j,x)
    Q = Q(A),   U_i = P_i(A) P_i(A),   F = Q I
    B(x) = E ((λs.x) U₀) ((λs.x) U₁).

Thus F x →* B(x) →* I. Each U_i reaches B(U_i) in 18 steps. In arm i contract (λs.U_i) U_i to its body, retaining the original recursive mark. Reduce that body to B(U_i), then to (λs.I) U_i, still retaining that mark by taking the second arm's body. In the opposite arm reduce the body to I. Both sides reach the same B(I) in 59 steps. The two marks are at different positions.

Replacing both leaves repeats the join and gives 2, 4, 8 and 16 syntactic leaves at depths one to four. The code checks the two actual paths to B(I), counts the leaves of the iterated expressions and verifies the two-step erasure at the join. No marked leaf is activated there. Therefore the control exercises both reductions and the distinction between syntax and demanded calls. It does not witness arbitrarily deep demand under a collision.

## Lean control

Tested via `lake env lean --stdin` with Lean 4.33.1, one thread, in formal/. Given the partial projections indexed by words W, do their inverses along the selected longest prefix force separate rows, consecutive ranks and a simultaneous representative of **each** row at every middle rank? The earlier single matching calculation was replaced by this family version. Here d = mc and 2d = b. The assumptions in Routes include disjoint origins in the final calculation, coverage of the selected positions by the chosen inverse, and existence of preimages of suppliers of projected positions. The set W can be all binary words of length m. The width theorem gives an injection of W into the positions at rank l. The application to concrete reductions and the arithmetic count of words remain ordinary.

The following input passed after replacing an unavailable choice tactic by Classical.choose. Lean reported no axioms for separate, propext and Quot.sound for copies, uniform and middle, and those two with Classical.choice for width.

```lean
import Std
namespace Matched
variable {α : Type} {r : α → Nat} {s : α → α → Prop} {c n : Nat} {p : Nat → α}

-- r and s are ranks and supply edges in the history read back.
structure Trace (r : α → Nat) (s : α → α → Prop) : Prop where
  prev : ∀ x, 0 < r x → ∃ y, s y x ∧ r y + 1 = r x
  inc : ∀ x y, s x y → r x < r y

structure Copy (r : α → Nat) (s : α → α → Prop)
    (c n : Nat) (p : Nat → α) : Prop where
  lo : ∀ j, c < j → j ≤ n → j ≤ r (p j) + c
  hi : ∀ j, c < j → j ≤ n → r (p j) ≤ j + c
  link : ∀ i j, c < i → i < j → j ≤ n → s (p i) (p j)
  only : ∀ j x, c < j → j ≤ n → 2*c < r x → s x (p j) →
      ∃ i, c < i ∧ i < j ∧ x = p i

theorem next (t : Trace r s) (b : Copy r s c n p)
    {j : Nat} (h : 3*c+1 ≤ j) (e : j < n) :
    r (p (j+1)) = r (p j) + 1 := by
  have a := b.lo (j+1) (by omega) e
  have d := t.inc _ _ (b.link j (j+1) (by omega) (by omega) e)
  obtain ⟨x,g,w⟩ := t.prev (p (j+1)) (by omega)
  obtain ⟨i,k,l,rfl⟩ := b.only (j+1) x (by omega) e (by omega) g
  by_cases u : i = j
  · subst i
    omega
  · have := t.inc _ _ (b.link i j k (by omega) (by omega))
    omega

theorem uniform (t : Trace r s) (b : Copy r s c n p)
    {j m : Nat} (h : 3*c+1 ≤ j) (e : j + m ≤ n) :
    r (p (j+m)) = r (p j) + m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, next t b (by omega) (by omega), ih (by omega)]
    omega

theorem middle (t : Trace r s) (b : Copy r s c n p)
    {l : Nat} (hl : 4*c+1 ≤ l) (hn : l+c ≤ n) :
    ∃ j, 3*c+1 ≤ j ∧ j ≤ n ∧ r (p j) = l := by
  let a := 3*c+1
  have x := b.lo a (by unfold a; omega) (by unfold a; omega)
  have y := b.hi a (by unfold a; omega) (by unfold a; omega)
  change a ≤ r (p a) + c at x
  have ha : a = 3*c+1 := rfl
  refine ⟨a + (l-r (p a)), by omega, by omega, ?_⟩
  rw [uniform t b (by omega) (by omega)]
  omega
#print axioms uniform
#print axioms middle
-- Each w determines a partial projection into the final trace.
variable {W B : Type} {d : Nat} {e : Nat → α} {v : W}
    {R : W → α → B → Prop} {t : B → Nat} {u : B → B → Prop}
    {a : W → Nat → α} {q : W → Nat → B}

structure Routes (r : α → Nat) (s : α → α → Prop)
    (t : B → Nat) (u : B → B → Prop) (R : W → α → B → Prop)
    (d n : Nat) (v : W) (e : Nat → α) (a : W → Nat → α)
    (q : W → Nat → B) : Prop where
  start : ∀ j, j ≤ n → r (e j) = j
  inside : ∀ i j, i < j → j ≤ n → s (e i) (e j)
  parents : ∀ j x, j ≤ n → s x (e j) → ∃ i, i < j ∧ x = e i
  high : ∀ x, d < r x → ∃ y, R v x y
  pull : ∀ w x y z, R w x y → u z y → ∃ h, R w h z
  back : ∀ w x y z, R w x z → R w y z → x = y
  forth : ∀ w x y z, R w x y → R w x z → y = z
  low : ∀ w x y, R w x y → r x ≤ t y + d
  up : ∀ w x y, R w x y → t y ≤ r x + d
  edge : ∀ w x y h z, R w x y → R w h z → (s x h ↔ u y z)
  proj : ∀ w j, 2*d < j → j ≤ n → R w (e j) (q w j)
  inv : ∀ w j, 2*d < j → j ≤ n → R v (a w j) (q w j)
  split : ∀ w l i j, w ≠ l → 2*d < i → i ≤ n → 2*d < j → j ≤ n →
    q w i ≠ q l j ∧ ¬u (q w i) (q l j)

theorem separate (p : Routes r s t u R d n v e a q)
    {i j : Nat} {w l : W} (h : w ≠ l)
    (hi : 2*d < i) (ei : i ≤ n) (hj : 2*d < j) (ej : j ≤ n) :
    a w i ≠ a l j ∧ ¬s (a w i) (a l j) := by
  obtain ⟨x,y⟩ := p.split w l i j h hi ei hj ej
  have b := p.inv w i hi ei
  have c := p.inv l j hj ej
  exact ⟨fun g => x (p.forth _ _ _ _ (g ▸ b) c),
    fun g => y ((p.edge _ _ _ _ _ b c).mp g)⟩

theorem copies (p : Routes r s t u R d n v e a q) (w : W) :
    Copy r s (2*d) n (a w) := by
  constructor
  · intro j h k
    have := p.start j k
    have := p.low _ _ _ (p.proj w j h k)
    have := p.up _ _ _ (p.inv w j h k)
    omega
  · intro j h k
    have := p.start j k
    have := p.up _ _ _ (p.proj w j h k)
    have := p.low _ _ _ (p.inv w j h k)
    omega
  · intro i j h k g
    have b := (p.edge _ _ _ _ _ (p.proj w i h (by omega))
      (p.proj w j (by omega) g)).mp (p.inside i j k g)
    exact (p.edge _ _ _ _ _ (p.inv w i h (by omega))
      (p.inv w j (by omega) g)).mpr b
  · intro j x h k y z
    obtain ⟨b,f⟩ := p.high x (by omega)
    have link := (p.edge _ _ _ _ _ f (p.inv w j h k)).mp z
    obtain ⟨b',g⟩ := p.pull _ _ _ _ (p.proj w j h k) link
    have edge := (p.edge _ _ _ _ _ g (p.proj w j h k)).mpr link
    obtain ⟨i,l,rfl⟩ := p.parents _ _ k edge
    have := p.low _ _ _ f
    have := p.up _ _ _ g
    have := p.start i (by omega)
    have h' : 2*d < i := by omega
    have eq := p.forth _ _ _ _ g (p.proj w i h' (by omega))
    subst b
    exact ⟨i,h',l,p.back _ _ _ _ f (p.inv w i h' (by omega))⟩

theorem width (g : Trace r s) (p : Routes r s t u R d n v e a q)
    {l : Nat} (hl : 4*(2*d)+1 ≤ l) (hn : l+2*d ≤ n) :
    ∃ f : W → α, (∀ w, r (f w) = l) ∧
      ∀ w k, w ≠ k → f w ≠ f k ∧ ¬s (f w) (f k) := by
  have h := fun w => middle g (copies p w) hl hn
  let j := fun w => Classical.choose (h w)
  have b : ∀ w, 3*(2*d)+1 ≤ j w ∧ j w ≤ n ∧ r (a w (j w)) = l :=
    fun w => Classical.choose_spec (h w)
  refine ⟨fun w => a w (j w),fun w => (b w).2.2,?_⟩
  intro w k hk
  have := b w
  have := b k
  exact separate p hk (by omega) (b w).2.1 (by omega) (b k).2.1

#print axioms separate
#print axioms copies
#print axioms width
end Matched
```
