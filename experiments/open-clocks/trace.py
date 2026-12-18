"""Issue 150. Literal stream and delay checks, with a Lean stdin replay."""
from collections import Counter
import json
from pathlib import Path
from runpy import run_path
import sys

LEAN = r'''import FrontierResearch.Directed.Budget

namespace FrontierResearch.OpenClocks
open T WeakHead Directed.Budget
set_option autoImplicit false
variable {A : Type} {t m n u p : T A} {i : Nat}

inductive Waiting (t : T A) : T A → Prop where
  | finish {b : T (Option A)} : Waiting t (lam b)
  | step {x y : T A} : Head (app x t) y → Waiting t y → Waiting t (app x t)

inductive Passes (t : T A) : T A → T A → Prop where
  | done {p : T A} : Passes t p p
  | step {x y z p : T A} : Head (app x z) y → (¬ Beta t z) →
      Passes t y p → Passes t (app x z) p

theorem Waiting.path (h : Waiting t m) (k : Path m n) : Waiting t n := by
  induction k with
  | refl => exact h
  | step a _ ih =>
    cases h with
    | finish => cases a
    | step e b =>
      have eq := a.det e
      subst eq
      exact ih b

theorem Waiting.last (h : Waiting t m) (k : Red m (app n u)) : Red t u := by
  obtain ⟨_,a,b⟩ := WeakHead.factor k
  cases h.path a with
  | finish => cases b
  | step =>
    cases b with | app _ c => exact c

theorem Passes.exact (h : Passes t n p) (l : Waiting t m)
    (a : Red m u) (b : Red n u) : Red p u := by
  induction h with
  | done => exact b
  | step e f _ ih =>
    obtain ⟨_,path,below⟩ := WeakHead.factor b
    cases path with
    | refl =>
      cases below with
      | app _ r => exact False.elim (f ((l.last a).sound.trans r.sound.symm))
    | step j r =>
      have eq := j.det e
      subst eq
      exact ih (r.red.trans below.red)

theorem freeRight (l : Waiting t m) (h : Passes t n p)
    (c : Compare i m n) : Compare i m p := by
  obtain ⟨u,a,b⟩ := c
  exact ⟨u,a,h.exact l (erase a) b⟩

def fst3 : T A := lam (lam (lam (var (some (some none)))))
def snd3 : T A := lam (lam (lam (var (some none))))
def pack (x y z : T A) := lam (app (app (app (var none)
    (ren some x)) (ren some y)) (ren some z))

theorem packStep (x y z k : T A) :
    Head (app (pack x y z) k) (app (app (app k x) y) z) := by
  unfold pack
  refine Eq.mp (congrArg (Head (app _ _)) ?_) Head.root
  simp only [sub,plug,cancel]

theorem front (x y z : T A) (f : ¬ Beta t fst3) (e : ¬ Beta t z) :
    Passes t (app (pack x y z) fst3) x := by
  refine .step (packStep _ _ _ _) f ?_
  refine .step (.left (.left .root)) e ?_
  refine .step (.left .root) e ?_
  refine .step .root e ?_
  simp only [sub,up,plug,subRen,subSub,ren,subId]
  exact .done

theorem back (x y z : T A) (f : ¬ Beta t snd3) (e : ¬ Beta t z) :
    Passes t (app (pack x y z) snd3) y := by
  refine .step (packStep _ _ _ _) f ?_
  refine .step (.left (.left .root)) e ?_
  refine .step (.left .root) e ?_
  refine .step .root e ?_
  simp only [sub,up,ren,plug,cancel]
  exact .done

def third : T A := lam (lam (lam (var none)))
def rpt : T A :=
  lam (lam (lam (app (app (app (var none) (var (some none))) (var (some none)))
    (app (app (var (some (some none))) (var (some (some none)))) (var (some none))))))
def stream (x : T A) := app (app rpt rpt) x

theorem unfoldStream (x : T A) : Path (stream x) (pack x x (stream x)) := by
  unfold stream rpt
  refine .step (.left .root) (.step .root ?_)
  simp only [pack,sub,up,ren,plug]
  exact .refl

theorem dropCell (x y z : T A) : Path (app (pack x y z) third) z := by
  refine .step (packStep _ _ _ _) (.step (.left (.left .root))
    (.step (.left .root) (.step .root ?_)))
  exact .refl

theorem extend (h : Path m n) (x : T A) : Path (app m x) (app n x) := by
  induction h with
  | refl => exact .refl
  | step e _ ih => exact .step (.left e) ih

theorem before (h : Path m n) (k : ¬ Beta t u)
    (r : Passes t (app n u) p) : Passes t (app m u) p := by
  induction h with
  | refl => exact r
  | step e _ ih => exact .step (.left e) k (ih r)

def tails (s : T A) : Nat → T A
  | 0 => s
  | j+1 => app (tails s j) third

variable {s x y : Nat → T A}

def Presents (s x y : Nat → T A) :=
  ∀ j, Path (s j) (pack (x j) (y j) (s (j+1)))

theorem expose (h : Presents s x y) (j : Nat) :
    Path (tails (s 0) j) (pack (x j) (y j) (s (j+1))) := by
  induction j with
  | zero => exact h 0
  | succ j ih => exact (extend ih third).trans ((dropCell _ _ _).trans (h _))

theorem recover (h : Presents s x y) (j : Nat) (l : Waiting t m)
    (e : ¬ Beta t (s (j+1))) (f : ¬ Beta t fst3) (g : ¬ Beta t snd3) :
    (Compare i m (app (tails (s 0) j) fst3) → Compare i m (x j)) ∧
    (Compare i m (app (tails (s 0) j) snd3) → Compare i m (y j)) :=
  ⟨freeRight l (before (expose h j) f (front _ _ _ f e)),
   freeRight l (before (expose h j) g (back _ _ _ g e))⟩

theorem repeats (x : T A) :
    Presents (fun _ => stream x) (fun _ => x) (fun _ => x) := fun _ => unfoldStream x

def tick (q : T A) := lam (lam (app (var none) (ren some (ren some q))))

theorem peel {a : T (Option A)} (h : Red (lam a) m) :
    ∃ q, m = lam q ∧ Red a q := by
  obtain ⟨_,h,r⟩ := WeakHead.factor h
  cases h with
  | step e => cases e
  | refl => cases r with | lam e => exact ⟨_,rfl,e⟩

theorem notSelector (q : T A) (a : T (Option (Option (Option A)))) :
    ¬ Beta (tick q) (lam (lam (lam a))) := by
  intro e
  obtain ⟨_,r,s⟩ := churchRosser.mp e
  obtain ⟨_,rfl,r1⟩ := peel r
  obtain ⟨_,e1,s1⟩ := peel s
  cases e1
  obtain ⟨_,rfl,r2⟩ := peel r1
  obtain ⟨_,e2,s2⟩ := peel s1
  cases e2
  obtain ⟨_,rfl,_⟩ := peel s2
  obtain ⟨_,a,b⟩ := WeakHead.factor r2
  cases a with
  | refl => cases b
  | step e => cases e with | left e => cases e

theorem notPack (q v w z : T A) : ¬ Beta (tick q) (pack v w z) := by
  intro e
  obtain ⟨_,r,s⟩ := churchRosser.mp e
  obtain ⟨_,rfl,r1⟩ := peel r
  obtain ⟨_,eq,s1⟩ := peel s
  cases eq
  obtain ⟨_,rfl,_⟩ := peel r1
  obtain ⟨_,a,b⟩ := WeakHead.factor s1
  cases a with
  | refl => cases b
  | step e =>
    cases e with | left e =>
      cases e with | left e =>
        cases e with | left e => cases e

theorem clock (h : Presents s x y) (j : Nat) (l : Waiting t m)
    (k : Beta t (tick u)) :
    (Compare i m (app (tails (s 0) j) fst3) → Compare i m (x j)) ∧
    (Compare i m (app (tails (s 0) j) snd3) → Compare i m (y j)) :=
  recover h j l (fun v => notPack u _ _ _
    ((k.symm.trans v).trans (h (j+1)).red.sound))
    (fun v => notSelector u _ (k.symm.trans v))
    (fun v => notSelector u _ (k.symm.trans v))

#print axioms clock
#print axioms recover
#print axioms repeats
#print axioms freeRight
#print axioms front
#print axioms back
end FrontierResearch.OpenClocks
'''

root = Path(__file__).resolve().parents[2]
lib = run_path(str(root / "experiments/printed-answers/trace.py"))
app, lam, encode, bind, need, one, redex, walk, I, K, om = (
    lib[k] for k in ("app", "lam", "encode", "bind", "need", "one", "redex",
                     "walk", "I", "K", "omega"))
counts = Counter()
k0, k1, k2 = [lam(3, i) for i in (2, 1, 0)]


def head(t, at=()):
    # one() checks the same individual redex with named and index substitution.
    r = t
    for i in at:
        r = r[i]
    while not redex(r):
        need(isinstance(r, tuple) and len(r) == 2, "missing head")
        r, at = r[0], at + (0,)
    counts["contractions"] += 1
    return one(t, at)


def steps(t, n, at=()):
    for _ in range(n):
        t = head(t, at)
    return t


def pack(x, y, tail):
    return bind("k", app("k", x, y, tail))


a = encode(bind("dx", pack("x", "x", app("d", "d", "x"))))


def repeat(x):
    return app(a, a, x)


def tick(z):
    return bind("bc", app("c", z))


def label(r, x):
    nxt = app("r", k2)
    front = app("p", "p", "q")
    tail = app("q", "p", "q")
    f = bind("pqryu", app(front, "r", app("a", app("r", k0)),
             app(front, nxt, "y", app(tail, nxt), "u")))
    g = bind("pqr", app(front, nxt, app("a", app("r", k1)),
             app(tail, nxt), app(tail, "r")))
    return bind("a", app(f, f, g, r, app("a", x), app(g, f, g, r)))


def test_addresses():
    for x in (I, K, om):
        stream = repeat(x)
        data = [(x, x)] * 4
        suffixes = {stream}
        for pair in ((K, I), (I, om), (om, K)):
            stream = encode(pack(*pair, stream))
            data.insert(0, pair)
            suffixes.add(stream)
        for j, pair in enumerate(data):
            r = app(stream, *(k2,)*j)
            l, u = [app(r, k) for k in (k0, k1)]
            left = steps(encode(label(r, u)), 5, (0,))
            right = steps(encode(label(r, l)), 3, (0, 1))
            need(left == right, "front/back join")
            counts["literal stream joins"] += 1
            for t, value in zip((l, u), pair):
                for _ in range(64):
                    if t == value:
                        break
                    need(t[1] in suffixes | {k0, k1, k2}, "wrong pending argument")
                    t = head(t)
                need(t == value, "wrong print")
                counts["prints"] += 1


def delay(h):
    xs = (I,)*h
    args = tuple(f"s{i}" for i in range(h))
    n = encode(bind((*args, "d", "b"), app("b", app("d", *xs, "d", "b"))))
    need(all(not redex(u) for _, u in walk(n)), "half not normal")
    return app(n, *xs, n)


def test_delays():
    for v in (I, om):
        for h in range(9):
            b = encode(bind("Xz", label(repeat(app(v, tick("z"))),
                                        app("X", tick("z")))))
            y = app(delay(h), b)
            t = K
            for j in range(4):
                p = app(y, t)
                for _ in range(h+4):
                    need(p[1] == t, "early loss")
                    p = head(p)
                t = encode(tick(t))
                need(p == encode(label(repeat(app(v, t)), app(y, t))), "old input")
                counts["delayed unfoldings"] += 1


def plain_generators():
    front = app("p", "p", "q", "a", "u", "v")
    tail = app("q", "p", "q", "a", "u", "v")
    f = encode(bind("pqauvys", app(front, app("a", "u"),
                                    app(front, "y", tail, "s"))))
    g = encode(bind("pqauv", app(front, app("a", "v"), tail, tail)))
    return f, g


f, g = plain_generators()


def plain(u, v, x):
    return encode(bind("a", app(f, f, g, "a", u, v, app("a", x),
                                app(g, f, g, "a", u, v))))


def probe(h, u, v):
    args = tuple(f"s{i}" for i in range(h))
    xs = (I,)*h
    call = app("d", *xs, "p", "q", "u", "v", "d")
    body = app("p", "p", "q", "a", "u", "v", app("a", call),
               app("q", "p", "q", "a", "u", "v"))
    m = encode(bind((*args, *"pquvda"), body))
    for t in (f, g, m):
        need(all(not redex(w) for _, w in walk(t)), "not normal")
    return app(m, *xs, f, g, u, v, m)


def test_plain():
    for u, v in ((K, I), (I, om), (om, K), (om, om)):
        need(steps(plain(u, v, v), 7, (0,)) == steps(plain(u, v, u), 5, (0, 1)),
             "plain link")
        counts["plain joins"] += 1
        for h in range(12):
            w = probe(h, u, v)
            t = w
            for _ in range(h+5):
                need(len(t) == 2 and t[1] == w[1], "lost last half")
                t = head(t)
            need(t == plain(u, v, w), "plain old input")
            counts["plain unfoldings"] += 1


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        need(len(sys.argv) == 1, "usage: trace.py [--stdin]")
        test_addresses()
        test_delays()
        test_plain()
        print(json.dumps(counts, sort_keys=True, indent=2))
