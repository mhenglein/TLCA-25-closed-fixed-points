"""Verify adjacent open reductions using the unthreaded list itself."""
from pathlib import Path
from runpy import run_path
import json
import sys

d = run_path(str(Path(__file__).resolve().parents[1] / "delayed-register/trace.py"))
hist = d["e"]["prev"]
probe = hist["old"]
app, redex, need, walk, I = (probe[k] for k in "app redex need walk I".split())
at, step = hist["at"], hist["step"]
subst = probe["subst"]
field, generator, Z, Q, gate, anchor, controller, index = (
    d[k] for k in "field generator Z Q gate anchor controller index".split()
)


def parallel(t, places):
    places = set(places)
    need(places and all(redex(at(t, p)) for p in places), "initial redexes")
    for p in sorted(places, key=len, reverse=True):
        t = step(t, p)
    return t


def spine(t, p):
    while not redex(at(t, p)):
        p += (0,)
    return p


def initial(t, i):
    # Build i nested front frames without supplying the five other arguments.
    for k in range(i):
        slot = (0,) + ((0,)*10+(1, 0))*k
        t = parallel(t, [slot+(0,)*5])
    for left in range(5, 0, -1):
        places = []
        for k in range(i):
            slot = (0,) + ((0,)*(2*left)+(1, 0))*k
            places.append(slot+(0,)*(left-1))
        if places:
            t = parallel(t, places)
    return t


def trial(i):
    f, g = generator(-1, 3)
    m = controller(f, g, -1, 3)
    p = app(Q, gate(f, g))
    z = app(Z, Z, (field(f, g, 0),), p)
    a = anchor(f, g)
    s = app(a, a, I)

    def call(j):
        return app(m, m, z, index(j))

    x = field(f, g, 0)
    t = initial(x, i)
    site = (0,)
    for _ in range(i):
        x = d["head"](x, site, 6)
        site += (1, 0)
    need(x == t, "sequential check of nested frames")
    child = site+(1, 0)
    grand = child+(1, 0)
    slot = (0, 1, 1)
    # First apply the back at i, then the front in the new child.
    left = d["head"](d["head"](t, site+(1,), 4), child, 6)
    right = d["head"](d["head"](t, site, 6), child+(1,), 4)
    # Decode right slots separately.
    right = d["reach"](right, site+slot+(0,)*3, I)
    right = d["head"](right, site+slot, 4)
    right = d["head"](right, site+slot+(0, 1), 1)
    right = d["head"](right, site+slot+(0, 1, 1), 1)
    right = d["reach"](right, grand+slot, s)
    need(at(right, site+slot) == call(i), "right first slot")
    # On the priced arm normalize just the two leading address occurrences.
    front, back = child+slot, grand+slot
    places = []
    for pos in (front, back):
        arg = pos+(0,)*4
        places.extend(arg+v for v, sub in walk(at(left, arg)) if redex(sub))
    left = parallel(left, places)
    count = (i+5 if i else 0) + 10 + 1
    while at(left, front) != call(i+1):
        if count > 2*i+23:
            raise AssertionError("over budget")
        places = [spine(left, front)]
        if at(left, back) != s:
            places.append(spine(left, back))
        if redex(at(left, front+(0,)*3)):
            # At I M M r t with r = I Z Z F (I Q D), clear the guards together.
            arg = front+(0, 1)
            if at(left, front+(0,)*4) == I and at(left, front+(0, 0, 1)) == m:
                places.extend((spine(left, arg), spine(left, arg+(1,))))
        left = parallel(left, places)
        count += 1
    need(at(left, back) == s, "back too late")
    need(subst(left, call(i)) == subst(right, call(i+1)), "open diamond")
    need(count <= 2*i+23, "round count")
    return count


LEAN = r"""import Std

namespace ProofOrder

-- A common witness for the adjacent calls carries a size n and budget r.
-- i is the lesser of their two indices.
theorem noWitness (C : Nat → Nat → Nat → Prop)
    (p c : Nat) (hc : c ≤ p+1)
    (step : ∀ i n r, C i n r → r+c < (p+1)*(i+1)+p+2 →
      ∃ m, m < n ∧ C (i+1) m (r+c))
    (i n r : Nat) (w : C i n r) (hr : r ≤ (p+1)*(i+1)) : False := by
  induction n using Nat.strongRecOn generalizing i r with
  | ind n ih =>
    obtain ⟨m,sm,q⟩ := step i n r w (by omega)
    apply ih m sm (i+1) (r+c) q
    rw [Nat.mul_add (p+1) (i+1) 1, Nat.mul_one]
    omega

-- Cost of the staggered left preparation at i = j+n-1.
theorem enoughChunks (p j i n : Nat)
    (hi : i+1 = j+n) (hn : (p+1)*j + p+20 ≤ n) :
    i+5 + 10 + 1 + p*(i+2)+5 ≤ (p+2)*n := by
  have e := congrArg (fun x => p*x) hi
  simp only [Nat.mul_add, Nat.mul_one] at e
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul] at *
  omega

-- Doubling the spine size. The budget for moving Y to B[Y] only grows linearly.
theorem room (i n c h : Nat) (bound : h+c ≤ 2^(i+1)) :
    h+(n+1)*c ≤ 2^(i+n+1) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.add_succ i n, Nat.pow_succ, Nat.succ_mul (n+1) c]
    have lo : c ≤ (n+1)*c := by
      rw [Nat.succ_mul]
      omega
    omega

#print axioms noWitness
#print axioms enoughChunks
#print axioms room
end ProofOrder
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        rounds = [trial(i) for i in range(5)]
        print(json.dumps(dict(rounds=rounds, steps=d["totals"]["beta"]), indent=2))
