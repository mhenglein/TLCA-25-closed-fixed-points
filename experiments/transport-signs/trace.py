"""Local traces, control masks, finite permutations and the Lean stdin check."""
from collections import Counter
from itertools import combinations, product
from math import gcd, prod
from pathlib import Path
from runpy import run_path
import json
import sys

LEAN = r'''import FrontierResearch.WeakHead
namespace FrontierResearch.TransportSigns
open T WeakHead
set_option autoImplicit false
variable {A B : Type} {u v : T A}

def iden : T A := lam (var none)
def push (x : T A) : Nat → T A
  | 0 => x
  | k+1 => app (push x k) iden

theorem more (x : T A) (a b : Nat) :
    push (push x a) b = push x (a+b) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [push, ih, Nat.add_succ, push]

theorem substPush (x : T A) (s : A → T B) (m : Nat) :
    sub s (push x m) = push (sub s x) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [push, sub, ih, push]; rfl

def half (m : Nat) : T A :=
  lam (lam (app (app (var (some none)) (var (some none)))
    (push (var none) m)))

def engine (m : Nat) : T A := app (half m) (half m)
def mid (m : Nat) : T A := lam (app (ren some (engine m)) (push (var none) m))

theorem advance (m : Nat) : Head (engine m : T A) (mid m) := by
  unfold engine half mid
  refine Eq.mp (congrArg (Head (app _ _)) ?_) Head.root
  simp only [sub, substPush, up, plug]
  rfl

theorem supply (m : Nat) (x : T A) : Head (app (mid m) x) (app (engine m) (push x m)) := by
  unfold mid
  refine Eq.mp (congrArg (Head (app _ _)) ?_) Head.root
  rw [sub, cancel, substPush, sub, plug]

def Reading (m j : Nat) (x : A) (t : T A) :=
  ∃ i, i % m = j % m ∧
    (t = app (engine m) (push (var x) i) ∨ t = app (mid m) (push (var x) i))

theorem path (m j : Nat) (x : A) (p : Path u v) (a : Reading m j x u) :
    Reading m j x v := by
  induction p with
  | refl => exact a
  | step b _ ih =>
    apply ih
    obtain ⟨i, hi, rfl | rfl⟩ := a
    · exact ⟨i,hi,Or.inr (b.det (.left (advance m)))⟩
    · have e := b.det (supply m _)
      rw [more] at e
      exact ⟨i+m, (Nat.add_mod_right i m).trans hi, Or.inl e⟩

theorem notLam (x : A) (i : Nat) (q : T (Option A)) :
    push (var x) i ≠ lam q := by cases i <;> simp [push]

theorem frozen (x : A) (i : Nat) (h : Par (push (var x) i) v) :
    v = push (var x) i := by
  induction i generalizing v with
  | zero => cases h; rfl
  | succ i ih =>
    rw [push] at *
    generalize e : push (var x) i = p at h
    cases h with
    | app a b =>
      subst p
      cases b with | lam c => cases c; rw [ih a]; rfl
    | root => exact (notLam _ _ _ e).elim

theorem locked (x : A) (i : Nat) (h : Red (push (var x) i) v) :
    v = push (var x) i := by
  generalize e : push (var x) i = a at h
  induction h with
  | refl => rfl
  | step k _ ih => subst e; exact (ih (frozen _ _ k).symm).trans (frozen _ _ k)

theorem distinct (x : A) (i j : Nat) (e : push (var x) i = push (var x) j) :
    i = j := by
  induction i generalizing j with
  | zero => cases j <;> simp_all [push]
  | succ i ih =>
    cases j with
    | zero => contradiction
    | succ j => exact congrArg Nat.succ (ih _ (T.app.inj e).1)

def slot (m j : Nat) (x : A) := app (engine m) (push (var x) j)

theorem tail (m j : Nat) (x : A) (r : Red (slot m j x) v) :
    ∃ i p, i % m = j % m ∧ v = app p (push (var x) i) := by
  obtain ⟨_,a,b⟩ := factor r
  obtain ⟨i,c,rfl | rfl⟩ := path m j x a ⟨_,rfl,Or.inl rfl⟩
  all_goals
    cases b with | app _ h =>
      rw [locked _ _ h]
      exact ⟨i,_,c,rfl⟩

theorem read (m i j : Nat) (x : A) (h : Beta (slot m i x) (slot m j x)) :
    i % m = j % m := by
  obtain ⟨_,a,b⟩ := churchRosser.mp h
  obtain ⟨k,p,c,rfl⟩ := tail _ _ _ a
  obtain ⟨l,q,d,e⟩ := tail _ _ _ b
  cases distinct x k l (T.app.inj e).2
  exact c.symm.trans d

theorem wrap (m i : Nat) (x : A) : Beta (slot m i x) (slot m (i+m) x) := by
  have h := supply m (push (var x) i)
  rw [more] at h
  exact churchRosser.mpr ⟨_,.step (Par.app (advance m).par (Par.refl _)) (.step h.par .refl),.refl⟩

def Silent (l : T A) := ∀ q, ¬Red l (lam q)

theorem last {l : T A} (a : Silent l) (e : Red (app l u) v) :
    ∃ b p, v = app b p ∧ Red u p := by
  generalize eq : app l u = t at e
  induction e generalizing l u with
  | refl => exact ⟨_,_,eq.symm,.refl⟩
  | step d _ ih =>
    subst eq
    cases d with
    | root => exact (a _ .refl).elim
    | app w z =>
      obtain ⟨b,p,h,r⟩ := ih (fun _ y => a _ (.step w y)) rfl
      exact ⟨_,_,h,.step z r⟩

def state (m i : Nat) (l : T (Option A)) : T A :=
  lam (app l (slot m i none))

theorem inner {a : T (Option A)} (h : Red (lam a) v) :
    ∃ w, v = lam w ∧ Red a w := by
  generalize eq : lam a = t at h
  induction h generalizing a with
  | refl => exact ⟨_,eq.symm,.refl⟩
  | step k _ ih =>
    subst eq
    cases k with | lam b =>
      obtain ⟨_,e,r⟩ := ih rfl
      exact ⟨_,e,.step b r⟩

theorem residues {l : T (Option A)} {m i j : Nat} (s : Silent l)
    (c : Beta (state m i l) (state m j l)) : i % m = j % m := by
  obtain ⟨_,a,b⟩ := churchRosser.mp c
  obtain ⟨_,rfl,r⟩ := inner a
  obtain ⟨_,e,k⟩ := inner b
  cases T.lam.inj e
  obtain ⟨_,_,rfl,y⟩ := last s r
  obtain ⟨_,_,f,z⟩ := last s k
  cases (T.app.inj f).2
  exact read _ _ _ _ (churchRosser.mpr ⟨_,y,z⟩)

theorem period (m j : Nat) (l : T (Option A)) :
    Beta (state m j l) (state m (j+m) l) := .lam (.app .refl (wrap _ _ _))


def rot (x : T A) : T A :=
  lam (app (ren some x) (app (var none) iden))

theorem renamePush (x : T A) (m : Nat) (j : A → B) :
    ren j (push x m) = push (ren j x) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [push,ren,ih,push]; rfl

theorem rotates (m i : Nat) (l : T A) :
    Beta (rot (state m i (ren some l))) (state m (i+1) (ren some l)) := by
  unfold rot state slot
  simp only [ren, renamePush, Option.map_none]
  apply Beta.lam
  refine Eq.mp (congrArg (Beta (app _ _)) ?_) Beta.root
  have ra : ∀ x : T A, ren (Option.map some) (ren some x) = ren some (ren some x) := by
    intro x; rw [renRen,renRen]; rfl
  have rb : ren (Option.map some) (engine m : T (Option A)) = ren some (engine m) := by
    simp only [engine, half, ren, renamePush, Option.map_none, Option.map_some]
  rw [sub, sub, substPush, sub, plug, ra, rb, cancel, cancel]
  change app _ (app _ (push (push (var none) 1) i)) = _
  rw [more (var (none : Option A)) 1 i, Nat.add_comm 1]

#print axioms rotates

#print axioms residues
#print axioms period
end FrontierResearch.TransportSigns'''

root = Path(__file__).resolve().parents[2]
lib = run_path(str(root / "experiments/printed-answers/trace.py"))
app, bind, encode, one, need, walk, redex, lam, I, K, om = (
    lib[k] for k in ("app", "bind", "encode", "one", "need", "walk",
                     "redex", "lam", "I", "K", "omega"))
count = Counter()


def fire(t, p):
    count["contractions checked twice"] += 1
    return one(t, p)


def wh(t, n, allow_stuck=False):
    for _ in range(n):
        q, p = t, ()
        while isinstance(q, tuple) and len(q) == 2 and not redex(q):
            q, p = q[0], p + (0,)
        if not redex(q) and allow_stuck:
            return None
        t = fire(t, p)
    return t


def spine(x, j):
    return app(x, *([I] * j))


def pair(u, v):
    return bind(("s",), app("s", u, v))


def states():
    # Put a free j in place of the list program. No assumption that
    # equality with a listed value normalizes its contents.
    rot = bind(("z",), app("u", app("z", I)))
    b = bind(("u", "d", "s"), app("s", app("j", pair("u", "d")),
                                  app("d", rot, "d")))
    for m in range(2, 13):
        delta = bind(("d", "v"), app("d", "d", spine("v", m)))
        for i in range(m):
            call = app(delta, delta, spine("z", i))
            more = app(delta, delta, spine("z", i+m))
            # A divergent waiting head is represented here by Ω.
            r = bind(("z",), app(om, call))
            sr = bind(("z",), app(r, app("z", I)))
            nxt = bind(("z",), app(om, app(delta, delta, spine("z", i+1))))
            need(wh(encode(call, ("z",)), 2) == encode(more, ("z",)), "residue")
            need(fire(encode(sr), (0,)) == encode(nxt), "rotation")
            def enc(t):
                return encode(t, ("j",))
            y = app(b, r, b)
            out = pair(app("j", pair(r, b)), app(b, sr, b))
            need(wh(enc(y), 2) == enc(out), "ready pair")
            count["rotation and display cases"] += 1
        for v in (I, K, lam(2, 0)):
            l = lam(1, v)
            x = encode(bind(("z",), app(l, app(delta, delta, "z"))))
            need(fire(x, (0,)) == (v,), "constant result")
            count["discarded residue cases"] += 1


def replace(t, p, q):
    if not p:
        return q
    h = p[0]
    return t[:h] + (replace(t[h], p[1:], q),) + t[h+1:]


def masks():
    # A single old node, raw E(t)=L(t)=t I, before index normalization.
    st = bind(("h",), app("t", "h", I))
    box = app("a", app("t", I))
    nt = app("g", "f", "g", st)
    advance = app("f", "f", "g", st)
    go = app("f", "f", "g", "t", box, app(advance, "y", nt, "v"))
    end = app(advance, box, nt, app("g", "f", "g", "t"))
    f = encode(bind(("f", "g", "t", "y", "v"), go), ("a",))
    g = encode(bind(("f", "g", "t"), end), ("a",))
    for gen, idx, steps, extra in ((f, 2, 5, (app(0, K), 2)), (g, 0, 3, ())):
        paths = [p for p, x in walk(gen) if x == app(idx, I)]
        need(len(paths) == 1, "raw slot")
        raw, = paths
        for height in (1, 3):
            num = lam(1, spine(0, height))

            def run(first):
                return wh(app(first, f, g, num, *extra), steps, True)

            expected = run(gen)
            slots = [p+(1,) for p, x in walk(expected) if x == app(0, app(num, I))]
            need(len(slots) == 1, "new slot")
            pos, = slots
            for path, _ in walk(gen):
                depth, u = 0, gen
                for n in path:
                    depth += int(len(u) == 1)
                    u = u[n]
                for mask in (1+depth, app(1+depth, 0)):
                    test = run(replace(gen, path, mask))
                    ok = test is not None and any(
                        loc == pos and replace(test, loc, 42) == replace(expected, pos, 42)
                        for loc, _ in walk(test))
                    need(ok == (path[:len(raw)] == raw), f"mask {steps} {path}")
                    count["print masks" if ok else "blocked or damaged controls"] += 1


def shifts():
    # Exercise the exact self-reference in the failure of an unrestricted
    # prefix estimate. Both paths are checked, including under binders.
    p, q, r = [lam(3, i) for i in (2, 1, 0)]
    for h in range(1, 9):
        ds = tuple(f"k{i}" for i in range(1, h))
        d = bind((*ds, "r", "q"), app("q", I, app(spine("r", h-1), "r", "q")))

        def code(t):
            return bind(("j", "x", "b"), app(
                "b", app("j", app("j", t, I), t), app("x", p),
                app("j", app("x", q), app("x", r))))

        body = d
        for arg in [I]*(h-1)+[d, code("t"), q]:
            body = app("i", body, arg)
        a = encode(bind(("i", "t"), body))
        Q = encode(code(a))
        need(not any(redex(w) for _, w in walk(Q)), "normal program")
        z = app(a, I, a)
        x = app(spine(encode(d), h-1), encode(d), Q)
        # 2 setup steps, h+2 guards, two calls with h preliminary
        # steps, q and j, x and b, 3 selector binders, 2 final guards.
        n = 2+h+2
        need(wh(z, n) == app(x, q), "literal start")
        need(wh(app(x, q), h+7) == app(x, p), "penultimate layer")
        need(wh(app(x, p), h+9) == z, "zero cycle")
        proj = encode(bind(("x",), app(app("x", p), app(app("x", q), app("x", r)))))
        need(wh(app(proj, x), 1) == app(app(x, p), app(app(x, q), app(x, r))),
             "two layers")
        count["prefix controls"] += 1


def lengths(p):
    seen = set()
    ans = []
    for x in range(len(p)):
        if x in seen:
            continue
        i, y = 0, x
        while y not in seen:
            seen.add(y)
            i, y = i+1, p[y]
        need(y == x, "not a permutation")
        ans.append(i)
    return sorted(ans)


def finite_groups():
    for size in range(1, 5):
        for primes in combinations([2, 3, 5, 7], size):
            pos, neg = [], []
            grid = list(product(*(range(p) for p in primes)))
            idx = {x: i for i, x in enumerate(grid)}
            for bits in product((0, 1), repeat=size):
                side = (pos, neg)[sum(bits) % 2]
                offset = len(side)
                for x in grid:
                    y = tuple((i+b) % p for i, b, p in zip(x, bits, primes))
                    side.append(offset + idx[y])
            need(len(pos) == len(neg), "degree")
            need(lengths(pos).count(1) == prod(primes), "fixed points")
            need(lengths(neg).count(1) == 0, "extra fixed point")
            a, b = list(range(len(pos))), list(range(len(neg)))
            for m in range(1, 46):
                a = [pos[x] for x in a]
                b = [neg[x] for x in b]
                need((lengths(a) == lengths(b)) == (gcd(m, prod(primes)) > 1),
                     "power conjugacy")
                count["cycle-type comparisons"] += 1


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN)
    else:
        need(len(sys.argv) == 1, "usage: trace.py [--stdin]")
        states()
        masks()
        shifts()
        finite_groups()
        print(json.dumps(count, indent=2, sort_keys=True))
