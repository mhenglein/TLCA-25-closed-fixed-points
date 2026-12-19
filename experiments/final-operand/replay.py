"""Demand, exceptional sites and sharpness for the final operand, on a small field.

No list, printer or priority rule is simulated. --stdin emits a generic
Lean check of persistence under simultaneous crossings and restorations.
"""
from collections import Counter
from pathlib import Path
from runpy import run_path
import json
import sys

base = Path(__file__).resolve().parents[1]
old = run_path(str(base / "meeting-prefix/trace.py"))
app, lam, tree, encode, walk, one, redex, get, need, I, J, C, K, backward = (
    old[k] for k in "app lam tree encode walk one redex get need I J C K backward".split())
code = lam(2, app(0, 1, app(0, app(1, 1))))
Q = lam(4, encode(app("s", "i", "i", "i", app("k", "i", "i"), tree(code))))
H = lam(4, app(0, J, I, I, I, app(0, J, C, K, I)))
D = lam(1, app(0, H, Q, 0))
P = app(D, D)
payload = (0, 1, 1)
tag = (0, 0, 1)
body = (0, 0)
last = (0, 1)
qside = (0, 0, 1)
hside = (0, 0, 0, 1)


def box(t, pos, depth=0):
    # The free variable 0 is the barrier.
    if not pos:
        return app(depth, t)
    j = pos[0]
    return t[:j] + (box(t[j], pos[1:], depth + (len(t) == 1)),) + t[j+1:]


def erase(t, d=0):
    if isinstance(t, int):
        need(t < d, "unapplied barrier")
        return t
    if len(t) == 2 and t[0] == d:
        return erase(t[1], d)
    return tuple(erase(x, d + (len(t) == 1)) for x in t)


def head_time(t):
    # Environments close all bound variables. A free variable blocks.
    stack, env = [], ()
    for i in range(5000):
        if isinstance(t, int):
            if t == len(env):
                return None
            t, env = env[t]
        elif len(t) == 2:
            stack.append((t[1], env))
            t = t[0]
        elif stack:
            env = (stack.pop(),) + env
            t = t[0]
        else:
            return i
    raise AssertionError("head step limit")


def demand():
    # Full census of single barriers on P, accounting for root escape.
    counts = Counter()
    for p, _ in walk(P):
        if p in ((), body):
            counts["outer"] += 1
            continue
        t = box(P, p)
        if head_time(t) is None:
            counts["before first"] += 1
            need(p[0] == 0 and p[1:] != last or p == (1,) or
                 p in ((1, 0), (1, 0, 0), (1, 0, 0, 0), (1, 0, 0, 0, 0)),
                 f"unexpected first stop {p}")
            continue
        if p == (0,) + last:
            counts["last left"] += 1
            continue
        need(p[0] == 1, f"missed left demand {p}")
        nxt = app(t[1], t[1])
        if head_time(nxt) is None:
            counts["second"] += 1
            need(p[1:1+len(qside)] == qside or p[1:1+len(hside)] == hside,
                 f"unexpected second stop {p}")
        else:
            need(p == (1,) + last, f"missed right demand {p}")
            counts["last right"] += 1
    return counts


def field(d, x):
    # d,x are at the same depth and may mention the free barrier.
    lift = old["lib"]["old"]["lift"]
    return lam(1, app(0, lift(d, 1), app(0, lift(x, 1))))


def open_call(t, prefix=()):
    steps = []

    def fire(p):
        nonlocal t
        steps.append((t, prefix+p))
        t = one(t, prefix+p)  # also checked by fresh-name substitution

    fire(())
    # Normalize just the operator before firing at the final argument.
    for _ in range(2000):
        op = get(t, prefix + (0,))
        site = next((p for p, u in walk(op) if redex(u)), None)
        if site is None:
            break
        fire((0,) + site)
    need(get(t, prefix+(0,)) == code, "open code before supplying d")
    fire(())
    return t, steps


def check():
    need([p for p, u in walk(P) if redex(u)] == [()], "multiple redexes")
    r = one(P, ())
    need([p for p, u in walk(r) if redex(u)] == [(0, 0)], "early work")
    need(one(r, (0, 0)) == app(H, H, Q, H, Q, D), "two binders")
    u, st = open_call(P)
    need(u == field(D, P), "first call")
    v, st2 = open_call(u, payload)
    need(v == field(D, u), "second call")
    pos, widths = payload + tag, (0, 0, 1, 0, 0, 0)
    for term, site in reversed(st + st2):
        pos, widths = backward(term, site, pos, widths)
        need(get(term, pos) == D, "wrong tag")
    need((pos, widths) == ((1,), (1,)), "wrong operand origin")
    for p in ((), body):
        need(one(box(P, p), (1,) if p == () else ()) == box(r, ()), "escape")
    sharp = box(P, (1,) + last)
    a, _ = open_call(sharp)
    b, _ = open_call(a, payload)
    f, w = sharp[1], box(sharp[1], ())
    need(b == field(f, field(w, app(w, w))), "two protected calls")
    need(erase(b) == v and not any(redex(x) for _, x in walk(b)), "last barrier")
    stopped = one(box(P, (0, 0, 0, 0, 0)), ())
    need(erase(stopped) == r and not any(redex(x) for _, x in walk(stopped)),
         "normalizing control")
    return dict(sites=demand(), code_nodes=len(list(walk(Q))),
                steps=[len(st), len(st2)], late_stop=2, early_stop=1)


LEAN = r"""
namespace NormalInputs
open FrontierResearch T
variable {A B : Type} {k z : A} {m n : T A}

-- Every free z is applied. At the root, the flag records an external operand.
def Supplied {A : Type} (z : A) (b : Bool) : T A → Prop
  | var x => x = z → b = true
  | app u v => Supplied z true u ∧ Supplied z false v
  | lam u => Supplied (some z) false u

theorem liftS {z : A} {w : B} (g : A → B) (h : ∀ x, g x = w → x = z)
    {b : Bool} (e : Supplied z b m) : Supplied w b (ren g m) := by
  induction m generalizing B b with
  | var x => intro t; exact e (h x t)
  | app _ _ i j => exact ⟨i _ h e.1, j _ h e.2⟩
  | lam _ i =>
    apply i (Option.map g) _ e
    intro x hx
    cases x with
    | none => contradiction
    | some y => exact congrArg some (h y (Option.some.inj hx))

theorem useS {z : A} {w : B} (g : A → T B)
    (h : ∀ x b, (x = z → b = true) → Supplied w b (g x))
    {b : Bool} (e : Supplied z b m) : Supplied w b (sub g m) := by
  induction m generalizing B b with
  | var x => exact h x b e
  | app _ _ i j => exact ⟨i _ h e.1, j _ h e.2⟩
  | lam _ i =>
    apply i (up g) _ e
    intro x c hx
    cases x with
    | none => exact fun h => by contradiction
    | some y =>
      apply liftS some (fun _ h => Option.some.inj h)
      exact h y c (fun t => hx (congrArg some t))

theorem underWall {i : Nat} {b : Bool} (e : Supplied z b (wall k (i+1) m)) :
    Supplied z false m := by
  induction i generalizing b with
  | zero => exact e.2
  | succ i ih => exact ih e.2

theorem Cross.keep (h : Cross k m n) {b : Bool} (e : Supplied z b m) :
    Supplied z b n := by
  induction h generalizing b with
  | var => exact e
  | app _ _ i j => exact ⟨i e.1, j e.2⟩
  | lam _ i => exact i e
  | fire d _ _ i j =>
    refine ⟨fun _ => rfl, ?_⟩
    have g := underWall (i:=d) e.1
    have f := i (z:=some z) (b:=false) g
    apply useS _ _ f
    intro x c hx
    cases x with
    | none => exact ⟨fun _ => rfl, j e.2⟩
    | some y => exact fun t => hx (congrArg some t)


variable {r s t : T A}
inductive Restore : {A : Type} → A → T A → T A → T A → Prop where
  | put {A : Type} (z : A) (r : T A) : Restore z r (var z) r
  | var {A : Type} {z : A} {r : T A} (x : A) : Restore z r (var x) (var x)
  | app {A : Type} {z : A} {r a b c d : T A} :
    Restore z r a c → Restore z r b d → Restore z r (app a b) (app c d)
  | lam {A : Type} {z : A} {r : T A} {u v : T (Option A)} :
    Restore (some z) (ren some r) u v → Restore z r (lam u) (lam v)

theorem Restore.rename (h : Restore z r m n) (f : A → B) :
    Restore (f z) (ren f r) (ren f m) (ren f n) := by
  induction h generalizing B with
  | var => exact .var _
  | put => exact .put _ _
  | app _ _ i j => exact .app (i f) (j f)
  | lam _ i =>
    apply Restore.lam
    specialize i (Option.map f)
    rw [renRen] at i
    rw [renRen]
    exact i

theorem Restore.subBoth (h : Restore z r m n) {f g : A → T B} {w : B}
    (e : f z = T.var w) (a : ∀ x, Restore w (sub g r) (f x) (g x)) :
    Restore w (sub g r) (sub f m) (sub g n) := by
  induction h generalizing B with
  | var x => exact a x
  | put => simp only [sub,e]; exact .put _ _
  | app _ _ i j => exact .app (i e a) (j e a)
  | @lam A z r _ _ _ i =>
    apply Restore.lam
    have j : up f (some z) = T.var (some w) := by rw [up,e,ren]
    have eq : sub (up g) (ren some r) = ren some (sub g r) := by
      rw [subRen, renSub]; rfl
    rw [←eq]
    apply i j
    intro x
    rw [eq]
    cases x with
    | none => exact .var _
    | some y => exact (a y).rename some

theorem Restore.insert {u v : T (Option A)}
    (h : Restore (some z) (ren some r) u v) (e : Restore z r m n) :
    Restore z r (sub (plug m) u) (sub (plug n) v) := by
  have a : ∀ x, Restore z (sub (plug n) (ren some r)) (plug m x) (plug n x) := by
    rw [cancel]; intro x
    cases x with
    | none => exact e
    | some => exact .var _
  simpa only [cancel] using h.subBoth (f:=plug m) (g:=plug n) (w:=z) rfl a

theorem Restore.slide (h : Restore z r m n) (e : Par m t) :
    ∃ u, Par n u ∧ Restore z r t u := by
  induction h with
  | put => cases e; exact ⟨_,.refl _,.put _ _⟩
  | var => cases e; exact ⟨_,.var _,.var _⟩
  | lam _ i =>
    cases e with
    | lam f =>
      obtain ⟨_,a,b⟩ := i f
      exact ⟨_,.lam a,.lam b⟩
  | app l _ i j =>
    cases e with
    | app a b =>
      obtain ⟨_,c,d⟩ := i a
      obtain ⟨_,f,g⟩ := j b
      exact ⟨_,.app c f,.app d g⟩
    | root a b =>
      obtain ⟨_,c,d⟩ := i (.lam a)
      obtain ⟨_,f,g⟩ := j b
      cases l
      cases d with
      | lam d =>
        cases c with
        | lam c => exact ⟨_,.root c f,d.insert g⟩

theorem Restore.keep (h : Restore z r m n) (e : Supplied z false r)
    {b : Bool} (a : Supplied z b m) : Supplied z b n := by
  induction h generalizing b with
  | var => exact a
  | put =>
    cases b with
    | false => exact e
    | true =>
      rename_i z r
      cases r with
      | var => exact fun _ => rfl
      | lam => exact e
      | app => exact e
  | app _ _ i j => exact ⟨i e a.1, j e a.2⟩
  | lam _ i => exact i (liftS some (fun _ g => Option.some.inj g) e) a

inductive Follow (z k : A) (r : T A) : T A → T A → Prop where
  | refl {x} : Follow z k r x x
  | step {x y v} : Follow z k r x y → Cross k y v → Follow z k r x v
  | put {x y v} : Follow z k r x y → Restore z r y v → Follow z k r x v

theorem Follow.keep (h : Follow z k r m n) (e : Supplied z false r)
    (a : Supplied z false m) : Supplied z false n := by
  induction h with
  | refl => exact a
  | step _ f i => exact f.keep i
  | put _ f i => exact f.keep e i

theorem Follow.slide (h : Follow z k r m n) (e : Par m t) :
    ∃ u, Par n u ∧ Follow z k r t u := by
  induction h with
  | refl => exact ⟨_,e,.refl⟩
  | step _ f i =>
    obtain ⟨_,a,b⟩ := i
    obtain ⟨_,c,d⟩ := f.slide a
    exact ⟨_,c,.step b d⟩
  | put _ f i =>
    obtain ⟨_,a,b⟩ := i
    obtain ⟨_,c,d⟩ := f.slide a
    exact ⟨_,c,.put b d⟩

theorem Follow.persistent (h : Follow z k r m n) (e : Supplied z false r)
    (v : ∀ w, Red n w → ¬ Supplied z false w) :
    ∀ w, Red m w → ¬ Supplied z false w := by
  intro u a
  induction a generalizing n with
  | refl => exact fun t => v _ .refl (h.keep e t)
  | step b _ i =>
    obtain ⟨_,c,d⟩ := h.slide b
    exact i d (fun w f => v w (.step c f))

#print axioms Restore.slide
#print axioms Follow.persistent
end NormalInputs
"""

if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(run_path(str(base / "normal-inputs/trace.py"))["LEAN"])
        print(LEAN)
    else:
        print(json.dumps(check(), sort_keys=True))
