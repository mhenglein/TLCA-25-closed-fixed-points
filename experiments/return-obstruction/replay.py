"""Finite pure beta controls for the range obstruction. No random choices."""
from itertools import product
from pathlib import Path
import runpy
import sys


core = runpy.run_path(str(Path(__file__).resolve().parents[1] / "fixed-descent" / "control.py"))
app, lam, lift = (core[key] for key in ["app", "lam", "lift"])
steps, named_step = core["steps"], core["named_step"]
total = 0


def step(t, path):
    global total
    after = next(u for pos, u in steps(t) if pos == path)
    assert after == named_step(t, path)
    total += 1
    return after


def reduce_to(t, goal, bound=120):
    # Skip contractions internal to identical subtrees of the written goal.
    for _ in range(bound):
        if t == goal:
            return
        for path, _ in steps(t):
            x, y = t, goal
            for index in path:
                if x == y or not isinstance(y, tuple) or len(x) != len(y):
                    break
                x, y = x[index], y[index]
            if x != y:
                t = step(t, path)
                break
        else:
            break
    assert t == goal, "could not confirm the written target"


def pair(x, y):
    return lam(1, app(0, lift(x, 1), lift(y, 1)))


def probe(index):
    d = lam(2, app(1, 1, 0))
    return app(d, d, lam(index + 1, 0))


def syntax():
    # Each of these inert arguments returns to its initial clean stage.
    u, v, p, q = map(probe, range(4))
    for term in [u, v, p, q]:
        assert [path for path, _ in steps(term)] == [(0,)]
        assert step(step(term, (0,)), ()) == term
    fst, snd = lam(2, 1), lam(2, 0)
    projections = (fst, snd)
    # A wait mark can occupy part of a coordinate filling. After replying
    # with a pair, projection can consume a binder. Treat it as a decoder.
    for i, pr in enumerate(projections):
        for z in (u, v):
            filling = app(z, pr)
            assert step(step(filling, (0, 0)), (0,)) == filling
        for xy in ((p, q), (0, 1), (u, v)):
            reduce_to(app(pair(*xy), pr), xy[i])

    # Each first-site/second-site case has two actual beta readings.
    for i, pr in enumerate(projections):
        x, y = [0, 1], [0, 1]
        x[i] = y[i] = 2
        y[1-i] = 3
        for left, right in product([False, True], repeat=2):
            pin = (p, q)[i]
            def slot(r, s):
                if left and right:
                    return x[i]
                if left:
                    return app(r, pr)
                if right:
                    return app(s, pr)
                return pin
            reduce_to(slot(pair(*x), pair(p, q)), x[i] if left else pin)
            reduce_to(slot(pair(p, q), pair(*y)), y[i] if right else pin)
    # For a double decoding, dropping agreement of the two endpoints fails.
    reduce_to(app(pair(0, 1), fst), 0)
    reduce_to(app(pair(2, 1), fst), 2)
    assert 0 != 2

    # H fixes every abstraction, but its collision with a zero is real.
    h = lam(2, app(1, 0))
    delta = lam(1, app(0, 0))
    omega = app(delta, delta)
    eta = lam(1, app(omega, 0))
    reduce_to(app(h, omega), eta)
    reduce_to(app(h, eta), eta)
    for term in [omega, eta]:
        assert {t for _, t in steps(term)} == {term}
    assert omega != eta
    print(total, "contractions, each checked by named substitution too")


def finite():
    # At each site the two decoders can be different syntactic functions.
    # Check every assignment on the three test vectors satisfying the laws.
    count = 0
    for n in range(1, 5):
        pin = tuple(range(n))
        for i in range(n):
            for a, b in product(product(range(3), repeat=n), repeat=2):
                for left, right in product([False, True], repeat=2):
                    if (left or right) and a[i] != b[i]:
                        continue
                    def entry(u, v):
                        if left and right:
                            return a[i]
                        if left:
                            return u[i]
                        if right:
                            return v[i]
                        return pin[i]
                    assert entry(a, pin) == (a[i] if left else pin[i])
                    assert entry(pin, b) == (b[i] if right else pin[i])
                    count += 1
    print(count, "site checks on tuples up to length four")
    matrices = 0
    for cells in product(range(8), repeat=4):
        if any((x & 1 << i) and (y & 1 << j)
               for m, x in enumerate(cells) for k, y in enumerate(cells) if m != k
               for i in range(3) for j in range(3) if i != j):
            continue
        assert any(all(not (x & ~(1 << c)) for i, x in enumerate(cells) if i != skip)
                   for c in range(3) for skip in range(4))
        matrices += 1
    print(matrices, "admissible success tables for four waits and three anchors")


LEAN = r"""namespace RangeObstruction

variable {A I S : Type}

def readAt (u : Option I) (c : A) (a : I → A) : A :=
  match u with
  | none => c
  | some i => a i

def site (u v : Option I) (c : A) (a : I → A) (k l : A → A) (x y : A) : A :=
  match u, v with
  | none, none => c
  | some _, none => k x
  | none, some _ => l y
  | some i, some _ => a i

theorem two (P : (I → A) → A) (a b p : I → A)
    (pin : ∀ i j, p i = p j → i = j)
    (u v : Option I) (c : A) (k l : A → A)
    (kpin : k (P p) = c) (lpin : l (P p) = c)
    (ku : ∀ x, k (P x) = readAt u c x)
    (lv : ∀ y, l (P y) = readAt v c y)
    (agree : ∀ i, u = some i → a i = b i) :
    site u v c a k l (P a) (P p) = k (P a) ∧
    site u v c a k l (P p) (P b) = l (P b) := by
  cases u with
  | none =>
    cases v with
    | none => exact ⟨(ku a).symm, (lv b).symm⟩
    | some j => exact ⟨lpin.trans (ku a).symm, rfl⟩
  | some i =>
    cases v with
    | none => exact ⟨rfl, kpin.trans (lv b).symm⟩
    | some j =>
      have hij : i = j := pin i j
        (((ku p).symm.trans kpin).trans (lpin.symm.trans (lv p)))
      cases hij
      exact ⟨(ku a).symm, (agree i rfl).trans (lv b).symm⟩

theorem mapEq (f g : S → A) (h : ∀ s, f s = g s) (xs : List S) :
    xs.map f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    change f s :: xs.map f = g s :: xs.map g
    rw [h s, ih]

theorem arms (P : (I → A) → A) (a b p : I → A)
    (pin : ∀ i j, p i = p j → i = j) (xs : List S)
    (u v : S → Option I) (r : S → A) (k l : S → A → A)
    (E : List A → A → A → A)
    (kpin : ∀ s, k s (P p) = r s) (lpin : ∀ s, l s (P p) = r s)
    (ku : ∀ s x, k s (P x) = readAt (u s) (r s) x)
    (lv : ∀ s y, l s (P y) = readAt (v s) (r s) y)
    (agree : ∀ s i, u s = some i → a i = b i)
    (first : E (xs.map (fun s => k s (P a))) (P a) (P p) = P a)
    (second : E (xs.map (fun s => l s (P b))) (P p) (P b) = P b) :
    let M := fun x y => E (xs.map (fun s =>
         site (u s) (v s) (r s) a (k s) (l s) x y)) x y
    M (P a) (P p) = P a ∧ M (P p) (P b) = P b := by
  have h (s : S) := two P a b p pin (u s) (v s) (r s)
    (k s) (l s) (kpin s) (lpin s) (ku s) (lv s) (agree s)
  constructor
  · exact (congrArg (fun z => E z (P a) (P p))
      (mapEq _ _ (fun s => (h s).1) xs)).trans first
  · exact (congrArg (fun z => E z (P p) (P b))
      (mapEq _ _ (fun s => (h s).2) xs)).trans second

#print axioms two
#print axioms mapEq
#print axioms arms

def power (f : A → A) : Nat → A → A
  | 0, x => x
  | n+1, x => f (power f n x)

theorem padding (f q l : A → A) (a p w r : A) (k m : Nat)
    (inj : ∀ x y, f x = f y → x = y)
    (fixed : f a = a) (qa : q (l a) = a)
    (qp : q (l (f p)) = power f k p)
    (hit : q w = power f k r)
    (reply : w = l (f p)) :
    power f m (q (l (f a))) = a ∧ r = p ∧
    power f m (q w) = power f (k+m) r := by
  constructor
  · rw [fixed, qa]
    induction m with
    | zero => rfl
    | succ m ih => exact (congrArg f ih).trans fixed
  constructor
  · have cancel (n : Nat) : power f n r = power f n p → r = p := by
      induction n with
      | zero => exact fun e => e
      | succ n ih => exact fun e => ih (inj _ _ e)
    apply cancel k
    rw [← hit, reply, qp]
  · rw [hit]
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg f ih

#print axioms padding
end RangeObstruction"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN)
    else:
        assert len(sys.argv) == 1
        syntax()
        finite()
