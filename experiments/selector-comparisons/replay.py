"""Finite checks and a Lean stdin test for notes/selector-comparisons.md."""

from itertools import product
import json
from pathlib import Path
import runpy
import sys


core = runpy.run_path(str(Path(__file__).resolve().parents[1] / "fixed-descent/control.py"))
app, lam, run, check = (core[k] for k in ("app", "lam", "run", "check"))
I, K, omega, tag = (core[k] for k in ("I", "K", "omega", "tag"))


def examples():
    # Rigid words in the counterexample of section 7.
    start = omega
    p = app(start, K)
    t = app(start, I)
    check(run(p, (0,)) == p and run(t, (0,)) == t)
    # Record possible changes by the marked-word rule. This checks the
    # finite distances, without using a bounded search for beta-inequality.
    front = {()}
    lengths = {(): 0}
    for j in range(1, 13):
        new = set()
        for w in front:
            new.add((K,) + w)
            if w and w[0] == K:
                new.add((I,) + w[1:])
        front = new.difference(lengths)
        for w in front:
            check(w.count(K) + 2 * w.count(I) == j)
            lengths[w] = j
    check(all(lengths[(I,) * i] == 2*i for i in range(7)))

    def e(x):
        # x is closed here.
        return lam(1, app(0, x, omega))

    # D = lambda d f v. f (d d f v). Check one complete tag cycle.
    d = lam(3, app(1, app(2, 2, 1, 0)))
    cases = [I, K, tag(6), omega, p]
    cycle = ((0, 0), (0,), (), ())
    for x in cases:
        check(run(app(e(x), K), (), (0,), ()) == x)
        call = app(d, d, I, x)
        check(run(call, *cycle) == call)
    # Open specialization at the two effective codes I and F.
    # e(z) with one fresh outer z.
    field = lam(1, app(0, 1, omega))
    f = lam(2, app(0, app(1, K), omega))
    check(run(app(I, field, K), (0,), (), (0,), ()) == 0)
    check(run(app(f, field, K), (0,), (), (0,), (), (), (0,), ()) == 0)
    return dict(word_count=len(lengths), target_distance=lengths[(I, I)],
                tag_cycles=len(cases), effective_codes=2)


def check_ladders():
    # Suffix/core/prefix supports as actual directed pairs. The proof
    # checks an unbounded length by induction. This finite test compares
    # set calculations with an independent pointwise generator test.
    def join(a, b):
        return a | b | {(i, j) for i, h in a for m, j in b if h == m}

    def supports(n, k):
        suffix = {(i, n) for i in range(n-k, n)}
        middle = {(i, j) for i in range(1, n)
                  for j in range(i+1, min(n, i+k+1))}
        head = {(0, i) for i in range(1, k+1)}
        return suffix, middle, head

    cases = 0
    for k in range(1, 20):
        for n in range(2*k+1, 3*k+5):
            s, m, p = supports(n, k)
            a, b, c = supports(n, 1)
            check(a | b | c == {(i, i+1) for i in range(n)})
            if 2*(k+1)+1 <= n:
                u, v, w = supports(n, k+1)
                check(join(p, a) == p | a)
                check(join(m, a) == u | m)
                check(join(p, b) == w | b)
                check(join(m, b) == v)
            if n == 2*k+1 or n >= 3*k+1:
                last = 1 if n == 2*k+1 else 2
                reply = [0]*(k+1) + [1]*(n-2*k-1) + [last]*(k+1)
                check(len(reply) == n+1)
                check(all(reply[i] == reply[j] for i, j in s | p))
                check(all(0 <= reply[j] - reply[i] <= 1 for i, j in m))
            elif n == 3*k:
                reply = [0]*(k+1) + [1]*(k-1) + [2]*(k+1)
                check(any(reply[j] - reply[i] == 2 for i, j in m))
            cases += 1
    return cases


def permutations():
    # Verify cross-row swaps never use two moves from the same row.
    rows = swaps = 0
    for length in range(1, 6):
        for sizes in product(range(1, 4), repeat=length):
            word = [(letter, row) for row, size in enumerate(sizes)
                    for letter in [0]*size + [1] + [2]*size]
            for j in range(1, len(word)):
                while j and word[j-1][0] > word[j][0]:
                    a, b = word[j-1], word[j]
                    check(a[1] != b[1] and a[0] != 0 and b[0] != 2)
                    word[j-1], word[j] = b, a
                    swaps += 1
                    j -= 1
            check(word == sorted(word))
            check([i for t, i in word if t == 1] == list(range(length)))
            rows += 1
    return rows, swaps


LEAN = r"""import Std
namespace Ladder
abbrev Edge := Nat → Nat → Prop
abbrev Rel (X : Type) := X → X → Prop

def SE (N r : Nat) : Edge := fun i j => j = N ∧ i < N ∧ N ≤ i+r
def PE (N r : Nat) : Edge := fun i j => i = 0 ∧ 0 < j ∧ j < N ∧ j ≤ r
def ME (N r : Nat) : Edge := fun i j => 0 < i ∧ i < j ∧ j < N ∧ j ≤ i+r
def adj (N : Nat) : Edge := fun i j => j = i+1 ∧ j ≤ N
def unionE (D E : Edge) : Edge := fun i j => D i j ∨ E i j

structure Rules {X : Type} (N : Nat) (R : Edge → Rel X) : Prop where
  mono {D E : Edge} : (∀ i j, D i j → E i j) → ∀ {x y}, R D x y → R E x y
  split {D E F : Edge} : (∀ i j, D i j → E i j ∨ F i j) →
    ∀ {x z}, R D x z → ∃ y, R E x y ∧ R F y z
  fuse {D E G : Edge} :
    (∀ i j, D i j → 0 < j ∧ j < N) →
    (∀ i j, E i j → 0 < i ∧ i < N) →
    (∀ i j, D i j → G i j) → (∀ i j, E i j → G i j) →
    (∀ i j k, D i j → E j k → G i k) →
    ∀ {x y z}, R D x y → R E y z → R G x z

variable {X : Type} {R : Edge → Rel X} {N : Nat}

theorem combine (h : Rules N R) (D E F G : Edge)
    (ok1 : ∀ i j, D i j → 0 < j ∧ j < N)
    (ok2 : ∀ i j, E i j → 0 < i ∧ i < N)
    (left : ∀ i j, D i j → F i j ∨ G i j)
    (right : ∀ i j, E i j → F i j ∨ G i j)
    (both : ∀ i j k, D i j → E j k → F i k ∨ G i k)
    {x y z} (p : R D x y) (q : R E y z) : ∃ b, R F x b ∧ R G b z :=
  h.split (D := unionE F G) (fun _ _ a => a)
    (h.fuse (G := unionE F G) ok1 ok2 left right both p q)

inductive Steps (L : Rel X) : Nat → X → X → Prop where
  | zero (x) : Steps L 0 x x
  | next {n x y z} (p : Steps L n x y) (q : L y z) : Steps L (n+1) x z

theorem incl {D E : Rel X} (h : ∀ {x y}, D x y → E x y) {n x y}
    (p : Steps D n x y) : Steps E n x y := by
  induction p with
  | zero x => exact .zero _
  | next _ q ih => exact .next ih (h q)

theorem move {D E G : Rel X}
    (h : ∀ {x y z}, D x y → E y z → ∃ b, E x b ∧ G b z)
    {n x y z} (p : Steps D n x y) (q : E y z) : ∃ b, E x b ∧ Steps G n b z := by
  induction p generalizing z with
  | zero x => exact ⟨_, q, .zero _⟩
  | next p f ih =>
    obtain ⟨_, a, c⟩ := h f q
    obtain ⟨_, d, e⟩ := ih a
    exact ⟨_, d, .next e c⟩

set_option maxHeartbeats 800000 in
theorem boundaries (h : Rules N R) {k : Nat} (big : 2*k+1 ≤ N) (pos : 1 ≤ k)
    {x y} (p : Steps (R (adj N)) k x y) :
    ∃ v w, Steps (R (SE N k)) k x v ∧ R (ME N k) v w ∧ Steps (R (PE N k)) k w y := by
  induction p with
  | zero x => omega
  | @next r x y z prev edge ih =>
    obtain ⟨a, sa, e⟩ := h.split (D := adj N) (E := SE N 1)
      (F := unionE (ME N 1) (PE N 1)) (by unfold adj SE unionE ME PE; intros; omega) edge
    obtain ⟨b, mb, pb⟩ := h.split (D := unionE (ME N 1) (PE N 1))
      (E := ME N 1) (F := PE N 1) (fun _ _ a => a) e
    by_cases hr : r = 0
    · subst r
      cases prev
      exact ⟨a, b, .next (.zero _) sa, mb, .next (.zero _) pb⟩
    obtain ⟨v, w, sv, mw, pw⟩ := ih (by omega) (by omega)
    obtain ⟨c, sc, pc⟩ := move (D := R (PE N r)) (E := R (SE N 1)) (G := R (PE N r))
      (combine h (PE N r) (SE N 1) (SE N 1) (PE N r)
      (by unfold PE; intros; omega) (by unfold SE; intros; omega)
      (fun _ _ a => .inr a) (fun _ _ a => .inl a) (by unfold PE SE; intros; omega)) pw sa
    obtain ⟨d, sd, md⟩ := combine h (ME N r) (SE N 1) (SE N (r+1)) (ME N r)
      (by unfold ME; intros; omega) (by unfold SE; intros; omega) (fun _ _ a => .inr a)
      (by unfold SE; intros; left; omega) (by unfold ME SE; intros; left; omega) mw sc
    obtain ⟨f, mf, pf⟩ := move (D := R (PE N r)) (E := R (ME N 1)) (G := R (PE N (r+1)))
      (combine h (PE N r) (ME N 1) (ME N 1) (PE N (r+1))
      (by unfold PE; intros; omega) (by unfold ME; intros; omega)
      (by unfold PE; intros; right; omega) (fun _ _ a => .inl a)
      (by unfold PE ME; intros; right; omega)) pc mb
    have mm : R (ME N (r+1)) d f :=
      h.fuse (D:= ME N r) (E:= ME N 1) (G:= ME N (r+1))
        (by unfold ME; intros; omega) (by unfold ME; intros; omega)
        (by unfold ME; intros; omega) (by unfold ME; intros; omega)
        (by unfold ME; intros; omega) md mf
    exact ⟨d, f, .next (incl (D:=R (SE N r)) (E:=R (SE N (r+1))) (h.mono (D:= SE N r) (E:= SE N (r+1))
      (by unfold SE; intros; omega)) sv) sd, mm,
      .next pf (h.mono (D:= PE N 1) (E:= PE N (r+1)) (by unfold PE; intros; omega) pb)⟩

#print axioms boundaries
end Ladder"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN)
    elif not sys.argv[1:]:
        print(json.dumps(dict(**examples(), ladders=check_ladders(),
                              row_lists_and_swaps=permutations()), sort_keys=True))
    else:
        raise SystemExit("usage: replay.py [--stdin]")
