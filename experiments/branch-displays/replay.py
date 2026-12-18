"""Finite β controls and a Lean stdin test of the two price recurrences."""
from functools import cache
from itertools import product
import json
from pathlib import Path
from runpy import run_path
import sys

LEAN = r"""import Std
namespace BranchPrices

-- "seen" tracks a single chosen child. A fresh hit consumes h+3 on the left.
variable {T : Type} {edge : T → T → Nat → Nat → Prop}
  {seen : T → Nat → Nat → Nat → Prop} {raw : Nat → Nat → Nat → Nat → Prop}
  {r c a z A B i j : Nat}

inductive Walk (edge : T → T → Nat → Nat → Prop)
    (a z c r i : Nat) (y : T) (p₀ q₀ : Nat) : T → Nat → Nat → Nat → Prop
| init : Walk edge a z c r i y p₀ q₀ y 0 p₀ q₀
| step {u v n P Q p q} : Walk edge a z c r i y p₀ q₀ u n P Q →
    edge u v p q →
    a*(Q+q) + z*(P+p) < a*(i+3) + a*(c*(n+1)) + z*(r*(n+1)) →
    Walk edge a z c r i y p₀ q₀ v (n+1) (P+p) (Q+q)

theorem bound
    (move : ∀ {u v t b d p q}, seen u t b d → edge u v p q →
      c*t ≤ b+q ∧ ∃ e, d+p = e+r ∧
        (seen v (t+1) (b+q) e ∨ ∃ h k, b+q=k+(h+3) ∧ raw h (t+1) k e))
    (least : ∀ {h t k e}, raw h t k e →
      a*(B+i+3) + z*A + a*(c*t) ≤ a*(k+h+3) + z*e)
    {y v : T} {p₀ q₀ n P Q : Nat}
    (start : seen y j (B+c*j+q₀) (A+p₀))
    (path : Walk edge a z c r i y p₀ q₀ v n P Q) :
    c*(n-1) ≤ B+Q ∧ ∃ d, A+P = d+r*n ∧ seen v (j+n) (B+c*j+Q) d := by
  induction path with
  | init => exact ⟨by simp, _, by simp, start⟩
  | @step u v n P Q p q _ ed ok ih =>
    obtain ⟨_,d,hd,hs⟩ := ih
    obtain ⟨hw,e,he,hnext⟩ := move hs ed
    refine ⟨?_, e, ?_, ?_⟩
    · rw [Nat.mul_add] at hw
      simpa using (show c*n ≤ B+(Q+q) by omega)
    · rw [Nat.mul_succ]
      omega
    rcases hnext with hkeep | ⟨h,k,hk,hr⟩
    · simpa only [Nat.add_assoc] using hkeep
    have hq : k+h+3 = B+c*j+(Q+q) := by omega
    have hp : e + r*(n+1) = A+(P+p) := by rw [Nat.mul_succ]; omega
    have hprice := least hr
    rw [hq] at hprice
    have hpaid := congrArg (z * ·) hp
    simp only [Nat.mul_add] at hprice hpaid ok
    omega

#print axioms bound
end BranchPrices
"""

if sys.argv[1:] == ["--stdin"]:
    print(LEAN, end="")
    raise SystemExit

lib = run_path(str(Path(__file__).resolve().parents[1] / "regular-separation/probe.py"))
one, redex, walk, app, I, K, omega = (
    lib[n] for n in ("one", "redex", "walk", "app", "I", "K", "omega"))


# Named templates, compiled to indices for reduction. Integers appear only in
# already closed subterms. one() also checks a fresh-name contraction.
def bind(names, body):
    for name in reversed(names.split()):
        body = (name, body, None)
    return body


def compile_term(u, env=()):
    if isinstance(u, str):
        return env.index(u)
    if isinstance(u, int):
        return u
    if len(u) == 3:
        return (compile_term(u[1], (u[0],)+env),)
    return tuple(compile_term(t, env) for t in u)


def pair(x, y):
    return bind("h", app("h", x, y))


def dup(x):
    return pair(x, x)


def succ(x):
    return bind("l b", app("b", x))


def packet(x):
    return pair(x, I)


def guards(m, r, v):
    # E and D both return packet(t).
    f = bind("f g t y w",
             app("f", "f", "g", "t", app("a", packet("t")),
                 app("f", "f", "g", succ("t"), "y",
                     app("g", "f", "g", succ("t")), "w")))
    g = bind("f g t",
             app("f", "f", "g", succ("t"), app("a", packet("t")),
                 app("g", "f", "g", succ("t")), app("g", "f", "g", "t")))
    l0 = bind("a", app(g, f, g, K))
    tau = bind("p", app("p", I, v))
    supply = [I]*(r-1)
    def phi(t, k):
        e = app(t, K)
        b = app(e, f, f, g, succ(K),
                app("a", app(e, bind("j", packet("j")), K)),
                app(e, g, f, g, succ(K)))
        rest = app(k, "a")
        for _ in range(m):
            rest = app(b, rest)
        return bind("a", rest)
    def call(d, k, t):
        return app(d, *supply, d, k, t)
    new = call("d", phi("t", "k"), "t")
    n = bind("u "*(r-1)+"d k t a",
             app("t", K, f, f, g, K, app("a", dup(new)), app("k", "a")))
    x = call(n, l0, tau)
    x1 = call(n, phi(tau, l0), tau)
    dest = bind("a", app(f, f, g, K, app("a", dup(x1)), app(l0, "a")))
    # Guarded register applied to the local a, read through its first m children.
    tail = bind("a", app(phi(tau, l0), "a"))
    g0 = app(g, f, g, K)
    return tuple(map(compile_term, (n, x, dest, tail, bind("a", g0))))


def at(t, path):
    for i in path:
        t = t[i]
    return t


def headpos(t):
    p = ()
    while isinstance(t, tuple) and len(t) == 2:
        p += (0,)
        t = t[0]
    assert p and isinstance(t, tuple) and len(t) == 1
    return p[:-1], len(p)


def calls():
    paid = heads = tails = count = 0
    for c, r, v in product(range(3), (1, 2, 6), (I, omega)):
        n, x, dest, tail, finish = guards(2*c, r, v)
        assert not any(redex(t) for _, t in walk(n))
        for j in range(r):
            p, _ = headpos(x)
            # No competing work except in the two final operands.
            assert all(path == p or path[:1] == (1,) or path[:2] == (0, 1)
                       for path,t in walk(x) if redex(t))
            x = one(x, p)
            paid += 1
        for _ in range(2):
            x = one(x, headpos(x)[0])
            heads += 1
        for arity in [7, 8, 7, 6]:
            p, k = headpos(x[0])
            assert k == arity
            x = one(x, (0,)+p)
            heads += 1
        assert x == dest
        tail = one(tail, (0,))
        path = (0,)
        for _ in range(2*c):
            child = at(tail, path+(0,))
            assert headpos(child)[1] == 7
            for _ in range(4):
                here = path+(0,)
                tail = one(tail, here+headpos(at(tail, here))[0])
            assert headpos(at(tail, path+(0,)))[1] == 5
            path += (1,)
            tails += 1
        tail = one(tail, path)
        assert at(tail, path) == finish[0]
        count += 1
    return dict(calls=count, paid=paid, supplies_and_guards=heads, prepared_children=tails)

def exits():
    best_cases = exact = varied = 0
    for n, (c0, c1), (e0, e1) in product(range(1, 15),
                                          product(range(2, 6), repeat=2),
                                          product((0, 1, 3), repeat=2)):
        c, C = min(c0,c1), max(c0,c1)
        if (c-1)*n <= 6:
            continue
        R = c*n+max(e0,e1)
        # Build actual lists of integer exponents. Prefix prepending does not
        # use the max formula for an entry or its cost.
        rows = [list(range(R+1))]
        for _ in range(R):
            rows.append([0]+rows[-1])
        def stop(s):
            return 1+max(20+e+rows[min(s,R)][R-e] for e in (e0,e1))
        @cache
        def optimum(s):
            if s >= R:
                return stop(s)
            return min(stop(s), 1+max(optimum(s+c0),optimum(s+c1)))
        price = optimum(0)
        assert price == n+21+max(e0,e1)
        todo = {(0, 0)}
        exits_at = set()
        done = set()
        while todo:
            state = todo.pop()
            if state in done:
                continue
            done.add(state)
            s, k = state
            if k+stop(s) <= price:
                exits_at.add(k)
            # Branches may use any permitted slack, not just local minima.
            if k+1+max(optimum(s+c0),optimum(s+c1)) <= price:
                todo.update([(s+c0,k+1), (s+c1,k+1)])
        assert max(exits_at) == n and min(exits_at)*(C-1) >= (c-1)*n
        if c0 == c1:
            assert exits_at == {n}
            exact += 1
        varied += len(exits_at)>1
        best_cases += 1
    assert varied
    return dict(cases=best_cases, forced_sync=exact, asymmetric_slack=varied)


def prices():
    # Small price rectangles, arbitrary displayed branches.
    total = allowed = competing = 0
    for a, z in [(1,0),(0,1),(1,1),(1,3),(3,2)]:
        for i, j, c, r in product(range(2),range(2),range(3),(1,3)):
            b, d = c*j+1, 4
            minimum = a*(b-c*j+i+3)+z*d
            for p0, q0, p, q, u, v in product(range(4), repeat=6):
                total += 1
                l, t = b+q0, d+p0
                P, Q = p0, q0
                for n,(m,k) in enumerate([(p,q),(u,v)],1):
                    P, Q = P+m, Q+k
                    if a*(Q-c*n)+z*(P-r*n) >= a*(i+3):
                        break
                    l, t = l+k, t+m-r
                    if l < c*(j+n-1) or t < 0:
                        break
                    allowed += 1
                    assert P >= n*r-d and Q >= c*(n-1)-1
                    for h in range(max(0,l-2)):
                        competing += 1
                        new = l-(h+3)
                        assert new>=0 and a*(new-c*(j+n)+h+3)+z*t < minimum
    return dict(paths=total, allowed_prefixes=allowed, cheaper_fresh=competing)


if __name__ == "__main__":
    print(json.dumps(dict(terms=calls(), prices=prices(), exits=exits()), sort_keys=True))
