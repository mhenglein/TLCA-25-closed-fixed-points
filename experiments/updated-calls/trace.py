"""Finite tests for updated calls. Use --stdin to print the Lean checks."""
from collections import Counter
from functools import cache
from itertools import product
import json
from pathlib import Path
import runpy
import sys

root = Path(__file__).resolve().parents[2]
base = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, need, one, redex, I, K, omega, walk = (
    base[n] for n in ("app", "lam", "need", "one", "redex", "I", "K", "omega", "walk"))
stats = Counter()
delta = lam(2, app(0, I, 1, 0))
lead = lam(5, app(4, 4, I, I, I, I))


def copied(s):
    return lam(5, app(4, 4, I, I, app(s, I), I))


def program(u):
    # 8,7,6,5 are e,v,q,r under the five additional binders.
    return lam(4, app(3, lead, copied(app(7, 7, 6, u)), I, I, I, I))


def stage(s):
    return app(lead, copied(s), I, I, I, I)


def call(p, x):
    return app(delta, delta, p, x)


def guarded(x):
    if isinstance(x, int):
        return x
    if len(x) == 1:
        raise ValueError("the general-driver fixture is applicative")
    return app(1, guarded(x[0]), guarded(x[1]))


def run(t, arities):
    for i in arities:
        t = one(t, (0,) * (i - 1))
        stats["head_steps"] += 1
    return t


def assert_normal(t):
    need(not any(redex(s) for _, s in walk(t)), "redex inside a normal half")


def check_exposure():
    for tag in (K, I, omega, app(I, K)):
        for raw in (0, (0, 0), ((0, 0), (0, 0))):
            # Closed F with its own lambda above the applicative body.
            g = lam(1, guarded(raw))
            g = base["old"]["lift"](g, 1)
            v = lam(3, app(1, g, app(2, 2, 1, 0)))
            assert_normal(v)
            x = app(v, v, I, tag)
            body = lambda m: m if isinstance(m, int) else app(I, body(m[0]), body(m[1]))
            need(run(x, (3, 2, 1)) == app(I, lam(1, body(raw)), x), "general driver")
            stats["general_drivers"] += 1
        h = app(7, 7, 6, 5)
        for u, update in (
            (5, lambda p, x: x),
            (I, lambda p, x: I),
            (h, call),
            (app(7, 7, 6, h), lambda p, x: call(p, call(p, x))),
            (app(8, 5, h), lambda p, x: app(I, x, call(p, x))),
            (lam(1, app(0, 6, 8, 7)), lambda p, x: lam(1, app(0, x, delta, p))),
        ):
            p = program(u)
            v = lam(3, app(1, 1, p, app(2, 2, 1, 0)))
            assert_normal(v)
            x = app(v, v, delta, tag)
            need(run(x, (3, 2, 1)) == call(p, x), "fixed driver")
            t = run(call(p, x), (3, 2, 4, 3, 2, 1, 6))
            r = call(p, update(p, x))
            need(t == stage(r), "exposure")
            b = copied(r)
            t = run(t, (5, 4, 3, 2, 1))
            need(t == app(b, b, I, I, I, I), "copy at the first block")
            need(run(t, (5, 4, 3, 2, 1)) == app(b, b, I, I, app(r, I), I), "second copy")
            stats["updated_drivers"] += 1


@cache
def par(t):
    # All subsets of existing redexes. Check every contraction with fresh names.
    if isinstance(t, int):
        return {t}
    out = set(product(*(par(s) for s in t)))
    if redex(t):
        for z in tuple(out):
            out.add(one(z, ()))
            stats["parallel_contractions"] += 1
    return out


@cache
def reach(x, k):
    if k == 0:
        return {x}
    return {b for a in reach(x, k-1) for b in par(a)}


def meets(x, y, k, l):
    return not reach(x, k).isdisjoint(reach(y, l))


def check_joins():
    self_code = program(app(7, 7, 6, 5))
    small = (K, I, app(I, I), app(I, app(I, I)), app(app(I, I), K), omega)
    for x, y, k, l in product(small, small, range(5), range(5)):
        hit = meets(call(self_code, x), call(self_code, y), k, l)
        need(hit == meets(x, y, k, l), "self-update isometry")
        stats["self_hits" if hit else "self_misses"] += 1
    reach.cache_clear()
    par.cache_clear()
    # Changing, nonnormal programs with a copy of the whole program
    # passed through to the next packet. Disagreement on x disappears.
    codes = (I, app(I, I))
    points = [(program(lam(1, app(0, 7, s))), s, x) for s, x in product(codes, (I, K))]
    for (p, b, x), (q, c, y), k, l in product(points, points, range(4), range(4)):
        if not meets(call(p, x), call(q, y), k, l):
            stats["changing_misses"] += 1
            continue
        stats["changing_hits"] += 1
        if x != y:
            stats["changing_unequal_packets"] += 1
        if b != c:
            stats["changing_unequal_programs"] += 1
        need(meets(p, q, k, l), "program")
        # After one update the packet is independent of its predecessor.
        r, s = lam(1, app(0, p, b)), lam(1, app(0, q, c))
        need(meets(r, s, k, l), "all positive depths")
        if not min(k, l):
            need(meets(x, y, k, l), "zero depth")
    need(stats["changing_unequal_programs"], "changed program coverage")
    # Exhibit deeper joins by explicit paths, without enumerating deeper rounds.
    for (p, b, x), (q, c, y) in product(points, points):
        if x == y:
            continue
        targets = []
        for a, s, w in ((p, b, x), (q, c, y)):
            raw = call(a, w)
            if s != I:
                pos, = [i for i, node in walk(raw) if node == app(I, I)]
                raw = one(raw, pos)
                stats["program_steps"] += 1
            t = run(raw, (3, 2, 4, 3, 2, 1, 6))
            expected = lam(1, app(0, points[0][0], I))
            need(t == stage(call(points[0][0], expected)), "packet with copied code")
            targets.append(t)
        need(targets[0] == targets[1], "joint exposure")
        stats["explicit_packet_erasures"] += 1


def checks():
    check_exposure()
    check_joins()
    print(json.dumps(stats, sort_keys=True))


STDIN = r"""import FrontierResearch.Directed.Budget
import FrontierResearch.HiddenDemand.Slot
namespace FrontierResearch.Updated
open T WeakHead Directed.Budget
set_option autoImplicit false

variable {A : Type} {m n p x y : T A} {i j : Nat}

theorem acrossOne (h : Head m n) (a : Par m p) :
    ∃ w, Path p w ∧ Par n w := by
  induction h generalizing p with
  | root =>
    cases a with
    | root l r => exact ⟨_,.refl, l.contract r⟩
    | app l r =>
      cases l with
      | lam b => exact ⟨_,.step .root .refl, b.contract r⟩
  | left h ih =>
    cases a with
    | root => cases h
    | @app _ _ _ _ q l r =>
      obtain ⟨w,run,c⟩ := ih l
      have k : ∀ {b d : T A}, Path b d → Path (app b q) (app d q) := by
        intro b d s
        induction s with
        | refl => exact .refl
        | step j _ g => exact .step (.left j) g
      exact ⟨_,k run,.app c r⟩

theorem across (h : Path m n) (a : Par m p) :
    ∃ w, Path p w ∧ Par n w := by
  induction h generalizing p with
  | refl => exact ⟨_,.refl,a⟩
  | step h _ ih =>
    obtain ⟨_,l,r⟩ := acrossOne h a
    obtain ⟨_,b,c⟩ := ih r
    exact ⟨_,l.trans b,c⟩

def reaches (D : T A → T A → Prop) (m x : T A) :=
  ∃ u, Path m u ∧ D u x

variable {D : T A → T A → Prop}
def moves (D : T A → T A → Prop) :=
  ∀ {u v a}, D u a → Par u v → ∃ b, reaches D v b ∧ Par a b

theorem track (h : moves D) (u : reaches D m x) (a : Rounds i m p) :
    ∃ w, reaches D p w ∧ Rounds i x w := by
  induction a generalizing x with
  | done => exact ⟨_,u,.done⟩
  | more k _ ih =>
    obtain ⟨_,j,r⟩ := u
    obtain ⟨_,l,s⟩ := across j k
    obtain ⟨_,⟨_,b,c⟩,d⟩ := h r s
    obtain ⟨_,f,g⟩ := ih ⟨_,l.trans b,c⟩
    exact ⟨_,f,.more d g⟩

def Joint (i j : Nat) (m n : T A) :=
  ∃ t, Rounds i m t ∧ Rounds j n t

theorem projectBoth (h : moves D)
    (e : ∀ {a b c d}, D a b → Path a c → D c d → b = d)
    (u : reaches D m x) (v : reaches D n y) {s t : T A}
    (a : Rounds i m s) (b : Rounds j n t) (c : Path s t ∨ Path t s) :
    Joint i j x y := by
  obtain ⟨j₁,⟨_,g,p⟩,r⟩ := track h u a
  obtain ⟨j₂,⟨_,f,q⟩,w⟩ := track h v b
  have eq : j₁ = j₂ := by
    have aux : ∀ {d a b : T A}, Path d a → Path d b → D a j₁ → D b j₂ → j₁ = j₂ := by
      intro d a b l r aa bb
      rcases HiddenDemand.Slot.compare l r with k | k
      · exact e aa k bb
      · exact (e bb k aa).symm
    rcases c with l | l
    · exact aux g (l.trans f) p q
    · exact aux (l.trans g) f p q
  subst j₂
  exact ⟨_,r,w⟩

variable {P Q : T A} {valid : T A → Prop} {U C : T A → T A → T A}

def run (U : T A → T A → T A) (P : T A) : Nat → T A → T A
  | 0,x => x
  | n+1,x => run U P n (U P x)

def Stable (valid : T A → Prop) (U : T A → T A → T A) :=
  ∀ {P Q x y}, valid P → Par P Q → Par x y → valid Q ∧ Par (U P x) (U Q y)

theorem eachLayer (h : Stable valid U) (v : valid P)
    (a : Rounds i P Q) (b : Rounds i x y) (r : Nat) :
    Rounds i (run U P r x) (run U Q r y) := by
  induction r generalizing x y with
  | zero => exact b
  | succ r ih =>
    apply ih
    clear ih
    induction a generalizing x with
    | done => cases b; exact .done
    | more l _ ind =>
      cases b with
      | more s t =>
        obtain ⟨k,w⟩ := h v l s
        exact .more w (ind k t)

def Exposure (valid : T A → Prop) (C U : T A → T A → T A) :=
  ∀ {P Q x y i j}, valid P → valid Q → Joint i j (C P x) (C Q y) →
    (Joint i j P Q ∧ Joint i j x y) ∨
    ∃ a b k l P' Q' x' y', 0 < a ∧ 0 < b ∧ i = a+k ∧ j = b+l ∧
      valid P' ∧ valid Q' ∧ Rounds a P P' ∧ Rounds b Q Q' ∧
      Rounds a x x' ∧ Rounds b y y' ∧
      Joint k l (C P' (U P' x')) (C Q' (U Q' y'))

theorem late (h : Stable valid U) (step : Exposure valid C U)
    (p : valid P) (q : valid Q) (e : Joint i j (C P x) (C Q y))
    (n : Nat) (s : min i j ≤ n) :
    Joint i j P Q ∧ Joint i j (run U P n x) (run U Q n y) := by
  induction n generalizing i j P Q x y <;>
    rcases step p q e with ⟨⟨_,a,b⟩,⟨_,c,d⟩⟩ | ⟨a,b,k,l,P',Q',x',y',ha,hb,ei,ej,p',q',u,v,w,t,f⟩
  · exact ⟨⟨_,a,b⟩,⟨_,c,d⟩⟩
  · omega
  · exact ⟨⟨_,a,b⟩,⟨_,eachLayer h p a c _,eachLayer h q b d _⟩⟩
  · rename_i r ih
    obtain ⟨⟨_,g,m⟩,⟨_,o,z⟩⟩ := ih p' q' f (by omega)
    subst i j
    exact ⟨⟨_,append u g,append v m⟩,
      ⟨_,append (eachLayer h p u w (r+1)) o,append (eachLayer h q v t (r+1)) z⟩⟩

#print axioms projectBoth
#print axioms late
end FrontierResearch.Updated"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(STDIN)
    elif not sys.argv[1:]:
        checks()
    else:
        raise SystemExit("usage: trace.py [--stdin]")
