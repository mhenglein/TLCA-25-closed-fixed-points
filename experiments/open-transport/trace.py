"""Two free-variable laws and an independent parallel path search."""
from collections import Counter, deque
from functools import cache
from itertools import product
import json
from pathlib import Path
from runpy import run_path
import sys


base = run_path(str(Path(__file__).resolve().parents[1] / "fixed-endpoint/trace.py"))
app, lam, pair, star, subst, redex, I, K, omega = (
    base[k] for k in "app lam pair star subst redex I K omega".split())
counts = Counter()


def need(ok, reason):
    if not ok:
        raise AssertionError(reason)


@cache
def successors(t):
    # All possible simultaneous choices including idle.
    if isinstance(t, int):
        return {t}
    if len(t) == 1:
        return {(b,) for b in successors(t[0])}
    out = set(product(successors(t[0]), successors(t[1])))
    if redex(t):
        out.update(subst(b, v) for b in successors(t[0][0]) for v in successors(t[1]))
    return out


def distance(t, goal):
    seen = {t}
    queue = deque([(t, 0)])
    while queue:
        u, k = queue.popleft()
        if u == goal:
            return k
        for v in successors(u) - seen:
            seen.add(v)
            queue.append((v, k+1))
        counts["expanded"] += 1
    raise AssertionError("no path to normal form")


def power(h, t, n):
    for _ in range(n):
        t = app(h, t)
    return t


def serial():
    p = pair(I, I)
    c = lam(2, p)
    h = lam(1, app(0, c))
    need(successors(p) == {p}, "normal target")
    need(distance(app(h, pair(0, 1)), p) == 4, "open law")
    for n in range(9):
        t = power(h, p, n)
        need(distance(t, p) == (1+3*n if n else 0), "serial minimum")
        if n:
            need(star(t) == app(p, *([c]*n)), "first round")
        counts["serial_powers"] += 1
    for n in range(1, 21):
        t = power(h, p, n)
        for j in range(1+3*n):
            need(t != p, "early end")
            t = star(t)
            counts["serial_developments"] += 1
        need(t == p, "late end")


def copies():
    second = lam(2, 0)
    h = lam(1, pair(app(0, K), app(I, app(0, second))))
    for a, b in ((0, 0), (0, 1), (omega, omega), (I, K), (app(omega, 0), lam(1, 1))):
        p = pair(a, b)
        for n in range(8):
            t = power(h, p, n)
            for _ in range(4):
                t = star(t)
            need(t == p, "did not recover the fields in four rounds")
            counts["tuple_powers"] += 1


STDIN = r"""import FrontierResearch.Directed.Budget
open FrontierResearch FrontierResearch.T FrontierResearch.Directed.Budget

theorem idle {B : Type} {u v : T B} (h : Rounds 0 u v) : u = v := by
  cases h
  rfl

theorem together {A B : Type} {m n : T A} {s t : A → T B} {b : Nat}
    (p : Rounds b m n) (q : ∀ i, Rounds b (s i) (t i)) :
    Rounds b (sub s m) (sub t n) := by
  induction p generalizing s with
  | done =>
    have e : s = t := by
      funext i
      exact idle (q i)
    rw [e]
    exact .done
  | @more b x y z h g ih =>
    have a (i : A) : ∃ v, Par (s i) v ∧ Rounds b v (t i) := by
      have k := q i
      cases k with
      | more l r => exact ⟨_,l,r⟩
    let v := fun i => Classical.choose (a i)
    exact .more (Par.subst h (fun i => (Classical.choose_spec (a i)).1))
        (ih (s := v) (fun i => (Classical.choose_spec (a i)).2))

def rows {A B : Type} (G : A → T A) (x : A → T B) : Nat → A → T B
  | 0 => x
  | n+1 => fun i => sub (rows G x n) (G i)

example {A B : Type} {G J : A → T A} {b : Nat}
    (h : ∀ i, Rounds b (G i) (J i)) (x : A → T B) (n : Nat) :
    ∀ i, Rounds b (rows G x n i) (rows J x n i) := by
  induction n with
  | zero => exact fun _ => pad .done (Nat.zero_le _)
  | succ n ih => exact fun i => together (h i) ih

example (f : Nat → Nat) (q C R : Nat) (hq : 2 ≤ q) (hz : f 0 = 0)
    (s : ∀ a b, f (a + b) ≤ f a + f b)
    (d : ∀ a, f (q * a) ≤ f a + C)
    (r : ∀ j, j < q → f j ≤ R) (k n : Nat) (h : n < q ^ k) :
    f n ≤ (C + R) * k := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [this,hz]
  | succ k ih =>
    rw [Nat.pow_succ] at h
    have hp : 0 < q := by omega
    have a := ih (n / q) ((Nat.div_lt_iff_lt_mul hp).mpr h)
    have b := s (q * (n / q)) (n % q)
    rw [Nat.add_comm, Nat.mod_add_div] at b
    rw [Nat.mul_succ]
    have c := r (n % q) (Nat.mod_lt n hp)
    have e := d (n / q)
    omega
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(STDIN)
    elif not sys.argv[1:]:
        serial()
        copies()
        print(json.dumps(counts, sort_keys=True))
    else:
        raise SystemExit("usage: trace.py [--stdin]")
