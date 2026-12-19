# Checking repeated residuals

19 December 2026 · [Argument](../notes/repeated-residuals.md) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7863720355) · Base `daee69ffb9ce1e665beaab02a7cf065f07956414` updated through the disjoint `dc3ef9cedc4271b79431507f61b3ec996e34db3a`.

## What was checked

The target was to bound the work of one repeated comparison in the tagged one-list proposal. The [parallel budget](../notes/carried-activations.md#5-a-single-account-for-a-whole-itinerary) alone charges up to kB per visit. The new test bounds a height for **every** k, including when the total number of contractions exceeds any fixed constant. There is a price for using this result as a restriction. The datum proof exposes new fixed classes of the resulting operator. It uses a rate bound and a strict bound at other wrappers as in (10). We have no proof that the unrestricted proposal excludes a merger.

Two independent readers examined disjoint parts of the ordinary argument in two passes.

* For (4) the opposite path must have artificial zeroes, even for common contractions. Count peaks on **individual** steps. An application-root prefix during copying cannot raise the immediate binder of a remaining old redex. In (5) an old redex copied inside a substituted argument must already carry the lower bound. Following only newly created redexes would miss this case. A second pass checked the terminal and offset argument. In §6 the initial display must already be exposed. For example `((λv.I) I) Xₘ(t)` admits a display, but its initial step of type (3) cannot be free. The wording now specifies the exposed endpoint.
* The exterior induction gives a common endpoint containing the **projected** interior paths. The endpoint of q need not reduce back to untouched payloads in the bare waves. The second reading, to a given target, keeps the exact number of remaining fields. The check that partial block steps are free now explicitly supplies only I in every remaining parameter, so even a shorter erased prefix could not leave a divergent argument. The reader also checked the two successive uses of the waves in (16). The first fixes the full eₖ₊₁ prefix on the old slot. Only the second projection needs the h−H suffix budget.
* I checked the two examples against the actual return recursions. In the first a positive mark can be renewed by syntax in the controller. In the second the return can supply arbitrarily many (3) steps by projection over a bare preparation. No universal bound per finite comparison follows just from the finite source of b, even though no new address in the list has been activated. The argument against (10) uses a second comparison along the **same infinite route**. An unqualified comparison at two different choices would not justify reading the common data.

## Finite replay

Run `python3.12 -B experiments/repeated-residuals/trace.py` at the repository root. Python 3.12.4, [source](../experiments/repeated-residuals/trace.py) Git blob `5b5784a6bd19a3d6e54dd734d22f4638f2d82754`. There is no random input. The script uses [residual squares](../experiments/key-projection/trace.py) and [labelled substitution](../experiments/labelled-cut/trace.py) from the base. Each weighted step checks its erasure against an ordinary step.

The controller uses I placeholders for the closed tag, the two generators and the first numeral. No block is opened. The test keeps the actual recursive update, argument locations, and identity guards. Its starting assignment marks all I roots in both controller copies, including those in the inert placeholders. Free steps on b are the self-application of a half whose operand cannot normalize to I, a pair constructor with rigid head after supplying its last parameter, or applications of I. The final erasure is charged. For each repetition count the output lists that count, the two zero-start heights and the projected height at the last prepared entry.

```text
{"repetitions_balanced_unbalanced_guard": [[1, 1, 1, 0], [2, 1, 2, 1], [3, 1, 3, 2], [5, 1, 5, 4], [8, 1, 8, 7]], "squares": 3309}
```

This checks a particular finite assignment, its failure on the second controller, the literal endpoints and the indicated projected charges. The proof that **no** assignment works for the second comparison uses (8) and (11) for unbounded k.

## Kernel check by stdin

Can the actual closed datum make one turn, and does a join of the two indicated offsets need at least n−1 **ordinary parallel rounds** on the earlier side, for arbitrary n and j? Yes. This checks that part of (11) in the repository's syntax, with arbitrary reductions on the other side. It does not formalize the marked price, the route proof or the fixed-class count.

Lean 4.33.1, `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, one thread. From `formal/` with the pinned toolchain run

```sh
awk '/^```lean$/ {yes=1; next} /^```$/ {yes=0} yes' ../reviews/repeated-residuals.md | lake env lean --stdin
```

Both printed declarations list only `propext` and `Quot.sound`. The proof uses [Compare](../formal/FrontierResearch/Directed/Budget.lean#L54), [Tick](../formal/FrontierResearch/Directed/Delay.lean#L87) and the ordinary λ-term substitution definitions. In `read`, removing the pair binder substitutes I for its fresh name **after** the comparison. The exact round count is preserved.

```lean
import FrontierResearch.Directed.Delay
namespace FrontierResearch.Directed.DataCost
open T Factor Budget Delay
local infixl:70 " ·ₗ " => T.app
variable {m n u v : Closed} {i j k : Nat}

def pair (a b : Closed) : Closed :=
  lam (var none ·ₗ ren some a ·ₗ ren some b)

theorem read {p : Closed} (r : Rounds i (pair m n) p) :
    ∃ a b, p = lam (var none ·ₗ a ·ₗ b) ∧
      Rounds i m (sub (plug I) a) ∧ Rounds i n (sub (plug I) b) := by
  obtain ⟨_,rfl,h⟩ := binder r
  have aux {t a b : T (Option Empty)}
      (g : Rounds i (var none ·ₗ a ·ₗ b) t) :
      ∃ l r, t = var none ·ₗ l ·ₗ r ∧ Rounds i a l ∧ Rounds i b r := by
    clear h r
    induction i generalizing t a b with
    | zero => cases g; exact ⟨_,_,rfl,.done,.done⟩
    | succ k ih =>
      cases g with
      | more p q =>
        cases p with
        | app d e =>
          cases d with
          | app x y =>
            cases x
            obtain ⟨_,_,z,l,r⟩ := ih q
            exact ⟨_,_,z,.more y l,.more e r⟩
  obtain ⟨a,b,f,l,r⟩ := aux h
  have stripSub {a b : T (Option Empty)} (p : Rounds i a b) :
      Rounds i (sub (plug I) a) (sub (plug I) b) :=
    Budget.map _ (fun q => q.subst (fun _ => .refl _)) p
  have l' := stripSub l
  have r' := stripSub r
  rw [cancel] at l' r'
  exact ⟨a,b,by rw [f],l',r'⟩

theorem splitPair (c : Compare i (pair m n) (pair u v)) :
    Compare i m u ∧ Compare i n v := by
  obtain ⟨_,l,r⟩ := c
  obtain ⟨_,r⟩ := count r
  obtain ⟨a,b,rfl,l₁,l₂⟩ := read l
  obtain ⟨d,e,h,r₁,r₂⟩ := read r
  cases h
  exact ⟨⟨_,l₁,erase r₁⟩,⟨_,l₂,erase r₂⟩⟩

def succ (w : Closed) : Closed :=
  lam (ren some w ·ₗ lam (var (some none)) ·ₗ I)
def half : Closed :=
  lam (lam (lam (var none ·ₗ (var (some none) ·ₗ I) ·ₗ
    (var (some (some none)) ·ₗ var (some (some none)) ·ₗ
      lam (var (some (some none)) ·ₗ lam (var (some none)) ·ₗ I)))))
def stream (w : Closed) := half ·ₗ half ·ₗ w

theorem expose (w : Closed) : Red (stream w) (pair (w ·ₗ I) (stream (succ w))) := by
  apply Red.trans (Red.app Generator.fire .refl)
  apply Red.trans Generator.fire
  simp only [pair,stream,succ,sub,plug,ren,up,renRen,half,I,Option.map]
  exact .refl

def advance : Nat → Closed → Closed
  | 0, w => w
  | k+1, w => advance k (succ w)
def pref : Nat → Closed → Closed
  | 0, w => w
  | k+1, w => pair I (pref k w)
def datum := stream I

theorem pairRed (l : Red m u) (r : Red n v) : Red (pair m n) (pair u v) :=
  .lam (.app (.app .refl (.map (fun p => p.rename some) l))
    (.map (fun p => p.rename some) r))

theorem turn : Red datum (pref 1 datum) := by
  apply Red.trans (expose I)
  have z : Red (succ I) I := by
    exact .lam (.trans (.app Generator.fire .refl) Generator.fire)
  exact pairRed Generator.fire (.app .refl z)

theorem entry (w : Closed) (k : Nat)
    (c : Compare i (stream w) (pref (k+1) datum)) :
    Compare i (advance k w ·ₗ I) I := by
  induction k generalizing w with
  | zero => exact (splitPair (c.left (expose w))).1
  | succ k ih => exact ih _ (splitPair (c.left (expose w))).2

theorem peel (k : Nat) (w z : Closed) :
    Red (advance k w ·ₗ z) (chain k (w ·ₗ suspend k z)) := by
  induction k generalizing w z with
  | zero => exact .refl
  | succ k ih =>
    apply Red.trans (ih (succ w) z)
    rw [chain, suspend]
    apply chainRed
    apply Red.trans Generator.fire
    simp only [sub,up,plug,cancel]
    exact .refl

theorem paid (k : Nat) (c : Compare i (chain k (suspend k I)) I) :
    k ≤ i := by
  obtain ⟨z,q,w⟩ := c
  have hh : z = I := Rigid.eq (normalRigid rfl) w
  subst z
  clear w
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [chain,suspend] at q
    obtain ⟨j,e,t⟩ := ((tick (suspendNormal k (m:=I) rfl)).spine k).spend q
    have := ih t
    omega

theorem gap (n j : Nat)
    (c : Compare i (pref j datum) (pref (j+n) datum)) :
    n ≤ i+1 := by
  induction j with
  | succ j ih =>
    rw [Nat.succ_add] at c
    exact ih (splitPair c).2
  | zero =>
    rw [Nat.zero_add] at c
    cases n with
    | zero => omega
    | succ k =>
      have h := (entry I k c).left (peel k I I)
      have a : Red (I ·ₗ suspend k I) (suspend k I) := Generator.fire
      exact Nat.succ_le_succ (paid k (h.left (chainRed k a)))

#print axioms turn
#print axioms gap
end FrontierResearch.Directed.DataCost
```
