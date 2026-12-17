"""Finite checks on literal beta terms. The list uses constant stub prints."""
from functools import cache
from itertools import product
import json
from pathlib import Path
from runpy import run_path
import sys

beta = run_path(str(Path(__file__).resolve().parents[1] / "crossing-costs/trace.py"))
var, lam, app, sub, step, at, I, pair, zero = (
    beta[k] for k in "var lam app sub step at I pair zero".split())
a, d, e, f, g, i, p, r, t, w, x, y, z = map(var, "adefgiprtwxyz")


@cache
def parallel(u):
    if u.normal:
        return frozenset([u])
    if u.op == "lam":
        return frozenset(lam(u.x, v) for v in parallel(u.y))
    assert u.op == "app"
    out = {app(a, b) for a in parallel(u.x) for b in parallel(u.y)}
    if u.x.op == "lam":
        out.update(sub(a, u.x.x, b) for a in parallel(u.x.y) for b in parallel(u.y))
    return frozenset(out)


def steps(u, count):
    for _ in range(count):
        u = step(u)
    return u


# A123 with both prints I.
succ = lam("b c", app(var("b"), app(t, var("b"), var("c"))))
fg = app(f, f, g)
gf = app(g, f, g)
front = lam("f g t y z", app(fg, t, app(a, I),
                              app(fg, succ, y, app(gf, succ), z)))
back = lam("f g t", app(fg, succ, app(a, I), app(gf, succ), app(gf, t)))
assert front.normal and back.normal


def layer(u):
    def call(q):
        return app(q, front, back, zero)
    return lam("a", app(call(front), app(a, u), call(back)))


def successor(q):
    return lam("h", app(q, var("h"), I))


def field(q, c, u):
    return layer(pair(q, pair(c, u)))


D = lam("r i p z", field(i, p, app(r, r, successor(i), p, z)))
idx = lam("h", app(var("h"), I))
one = successor(idx)
pos = "dlrrdrdr"  # through a wrapper and two pairs


def R(q, c, u):
    return app(D, D, q, c, u)


def A(c, u):
    return field(idx, c, R(one, c, u))


# The following two paths are fixed once. They do not mention the depth n.
def V(q):
    return lam("i z", field(i, I, app(q, successor(i), z)))


W = lam("i z", R(i, I, z))
O = lam("d w", app(w, idx, app(d, d, V(w))))


def U(q):
    return app(O, O, q)


def unfold(q):
    return steps(q, 4)


def residuals(cap):
    assert not U(W).free
    assert unfold(U(W)) is R(idx, I, U(V(W)))
    v = W
    top = R(idx, I, U(W))
    for n in range(cap+1):
        next_v = at(v, "dd"+pos*n, unfold)
        assert at(V(v), "dd"+pos, lambda q: steps(q, 2)) is next_v
        # Project all n openings over the two uses of w.
        via_left = unfold(U(v))
        via_left = at(via_left, pos*n+"rrdd"+pos, lambda q: steps(q, 2))
        via_right = at(top, pos*n+"rrdd"+pos*n, unfold)
        assert via_left is via_right
        assert beta["get"](via_right, pos*n+"r") is U(next_v)
        assert beta["get"](via_right, pos*n+"l").y is I
        top = at(via_right, pos*n, unfold)
        v = next_v
    return cap+1


# Keep the guard neutral below a binder. Erase only the inserted heads.
def protect(q, guard):
    if q.normal:
        return q
    if q.op == "lam":
        assert q.x not in guard.free
        return lam(q.x, protect(q.y, guard))
    return app(guard, protect(q.x, guard), protect(q.y, guard))


def clean(q, model, count):
    if model.normal:
        return q
    if model.op == "lam":
        assert q.op == "lam" and q.x == model.x
        return lam(q.x, clean(q.y, model.y, count))
    assert q.op == q.x.op == "app"
    f = clean(q.x.y, model.x, count)
    g = clean(q.y, model.y, count)
    # Apply one contraction at every guard in each parallel round.
    op = step(q.x.x) if count > 1 else q.x.x
    if count == 1:
        assert op is I
        return app(f, g)
    return app(op, f, g)


def decode(q, model, n):
    for j in range(n, 0, -1):
        q = clean(q, model, j)
    return q


def probes(cap):
    c = app(I, I)
    code = lam("e", protect(c, e))
    blank = A(app(p, I), x)
    sites = ("dlrrdrdlr", pos+"lr")
    # Decode both copies C I in the literal root without touching X itself.
    assert all(beta["get"](blank, k) is app(p, I) for k in sites)
    tags = [lam("j", app(var("j"), b)) for b in (zero, I)]
    for h, tau in product(range(2, cap+1), tags):
        names = ["u"+str(o) for o in range(h+2)]
        args = [I]*len(names)
        guarded = protect(blank, app(w, lam("k", I)))
        guarded = sub(guarded, "p", app(w, lam("k", I), p))
        half = lam(" ".join(names+["d", "p", "w"]),
                   sub(guarded, "x", app(w, lam("k", I), d, *args, d, p, w)))
        assert half.normal and code.normal and tau.normal
        q = X = app(half, *args, half, code, tau)
        assert not X.free
        for _ in range(h+5):
            assert q.y is tau and parallel(q) == {q, step(q)}
            q = step(q)
        assert q.op == "lam"
        q = decode(q, blank, 3)
        call = pos+"r"
        q = at(q, call+"l"*(len(args)+3), lambda v: steps(v, 3))
        for site in sites:
            q = at(q, site+"l", lambda v: steps(v, 3))
        assert q is A(app(code, I), X)
        for site in sites:
            q = at(q, site, lambda v: decode(step(v), c, 1))
        assert q is A(c, X)
    return 2*(cap-1)


LEAN = r"""import FrontierResearch.Directed.Budget
namespace Level
open FrontierResearch T Directed.Budget

-- From JoinCost/Grid through fill, to avoid building uncached imports.
section
variable {X U V : Closed} {i j : Nat}
theorem column (p : Rounds i X U) (q : Par X V) :
    ∃ T, Rounds i V T ∧ Par U T := by
  induction p generalizing V with
  | done => exact ⟨_,.done,q⟩
  | more a _ ih =>
    obtain ⟨_,w,d⟩ := a.diamond q
    obtain ⟨_,l,r⟩ := ih w
    exact ⟨_,.more d l,r⟩

theorem fill (p : Rounds i X U) (q : Rounds j X V) :
    ∃ T, Rounds i V T ∧ Rounds j U T := by
  induction q generalizing U with
  | done => exact ⟨_,p,.done⟩
  | more a _ ih =>
    obtain ⟨_,w,d⟩ := column p a
    obtain ⟨_,l,r⟩ := ih w
    exact ⟨_,l,.more d r⟩

end

variable {x y z : Closed} {n h d w k : Nat}

def Near (x y : Closed) (n : Nat) :=
  ∃ i j t, Rounds i x t ∧ Rounds j y t ∧ i+j ≤ n

theorem triangle (a : Near x y n) (b : Near y z k) : Near x z (n+k) := by
  obtain ⟨_,_,_,p,q,_⟩ := a
  obtain ⟨_,_,_,u,v,_⟩ := b
  obtain ⟨_,s,t⟩ := fill q u
  exact ⟨_,_,_,Directed.Budget.append p t, Directed.Budget.append v s, by omega⟩

variable {A : Closed → Closed → Closed}

def Words (A : Closed → Closed → Closed) : List Closed → Closed → Closed
  | [], t => t
  | c::l, t => A c (Words A l t)

def Exit (A : Closed → Closed → Closed) (x : Closed) (h d : Nat) :=
  ∀ (c y : Closed) (n : Nat), Near x (A c y) n →
    d+h ≤ n ∨ ∃ k, Near x y k ∧ h+k ≤ n

theorem descend (rule : Exit A x h d)
    (l : List Closed) (a : Near x (Words A l y) n) :
    d+h ≤ n ∨ ∃ k, Near x y k ∧ l.length*h+k ≤ n := by
  induction l generalizing n with
  | nil => exact .inr ⟨_,a,by simp⟩
  | cons c l ih =>
    rcases rule c _ _ a with e | ⟨k,b,g⟩
    · exact .inl e
    rcases ih b with e | ⟨j,r,p⟩
    · exact .inl (by omega)
    refine .inr ⟨_,r,?_⟩
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem mixed (rule : Exit A x h (n+w)) (base : Near x y n)
    (least : ∀ k, Near x y k → n ≤ k) (l : List Closed)
    (loop : Near y (Words A l y) k) :
    min (l.length*h) (w+h) ≤ k := by
  rcases descend rule l (triangle base loop) with q | ⟨j,t,v⟩
  · omega
  have := least j t
  omega

#print axioms mixed
end Level
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        assert __debug__ and not sys.argv[1:]
        print(json.dumps(dict(projections=residuals(16), probes=probes(18)), indent=2))
