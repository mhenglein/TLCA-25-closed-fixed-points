"""Finite controls and Lean stdin for notes/delayed-observations.md."""
from collections import Counter
from itertools import product
import json
from pathlib import Path
import runpy
import sys

if __name__ == "__main__" and sys.argv[1:] == ["--stdin"]:
    print("""import FrontierResearch
namespace FrontierResearch.HistoryCheck
open T

abbrev Pos := Nat × Int
def move (v : Pos) (d : Int) : Pos := (v.1, v.2 + d)
def plugC (C : T Unit) (x : Closed) : Closed := sub (fun _ => x) C

structure Input where
  name : Pos → Closed
  eqv : Pos → Pos → Prop
  obs : Closed → Nat → Pos → Prop
  equiv : Equivalence eqv
  shift : ∀ v w t, eqv v w → eqv (move v t) (move w t)
  base : ∀ v, obs (name v) 0 v
  time : ∀ v d w, obs (name v) d w → move w (-(d : Int)) = v
  conv : ∀ {t u d w}, Beta t u → obs t d w → obs u d w
  follow : ∀ (C : T Unit) (v u : Pos) (d : Nat) (w : Pos),
    obs (plugC C (name v)) d w → ∃ g : Nat,
      obs (plugC C (name u)) (d+g) (move w g) ∨
      ∃ h s : Nat, d+g = h+1+s ∧
        obs (name (move v 1)) s (move w g) ∧
        obs (plugC C (name u)) (h+1) (move u 1)

variable (p : Input)

inductive Chain : Closed → Closed → Prop where
  | beta {x y : Closed} : Beta x y → Chain x y
  | useEq {v w : Pos} (C : T Unit) :
      p.eqv v w → Chain (plugC C (p.name v)) (plugC C (p.name w))
  | trans {x y z : Closed} : Chain x y → Chain y z → Chain x z

def Has (x : Closed) (r : Pos) :=
  ∃ d w, p.obs x d w ∧ p.eqv (move w (-(d : Int))) r

theorem keep {x y : Closed} {r : Pos} (h : Chain p x y) :
    Has p x r → Has p y r := by
  induction h with
  | beta h =>
    rintro ⟨d,w,a,b⟩
    exact ⟨d,w,p.conv h a,b⟩
  | @useEq v u C e =>
    rintro ⟨d,w,a,b⟩
    obtain ⟨g,keep | cut⟩ := p.follow C v u d w a
    · refine ⟨d+g,_,keep,?_⟩
      have ew : move (move w g) (-((d+g : Nat) : Int)) = move w (-(d : Int)) := by
        apply Prod.ext
        · rfl
        · simp only [move]
          omega
      rw [ew]
      exact b
    · obtain ⟨h,s,sp,left,right⟩ := cut
      have a' := p.time _ _ _ left
      have ev : move w (-(d : Int)) = move v (-(h : Int)) := by
        apply Prod.ext
        · have z := congrArg Prod.fst a'
          exact z
        · have t := congrArg Prod.snd a'
          simp only [move] at t ⊢
          omega
      have eu : move (move u 1) (-((h+1 : Nat) : Int)) = move u (-(h : Int)) := by
        apply Prod.ext
        · rfl
        · simp only [move]
          omega
      refine ⟨h+1,_,right,?_⟩
      rw [eu]
      rw [ev] at b
      exact p.equiv.trans (p.shift _ _ _ (p.equiv.symm e)) b
  | trans _ _ ih jh => exact fun x => jh (ih x)

theorem exactOnNames (v w : Pos) :
    Chain p (p.name v) (p.name w) ↔ p.eqv v w := by
  constructor
  · intro h
    have r : Has p (p.name v) v := by
      refine ⟨0,v,p.base v,?_⟩
      rw [p.time _ _ _ (p.base v)]
      exact p.equiv.refl v
    obtain ⟨d,t,a,b⟩ := keep p h r
    rw [p.time _ _ _ a] at b
    exact p.equiv.symm b
  · intro h
    exact Chain.useEq (var ()) h

#print axioms exactOnNames
end FrontierResearch.HistoryCheck""")
    raise SystemExit

root = Path(__file__).resolve().parents[2]
lib = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, code, one, walk, redex, need, restore = (
    lib[k] for k in ("app", "lam", "code", "one", "walk", "redex", "need", "restore"))
I, J, K, omega = (lib[k] for k in ("I", "J", "K", "omega"))
lift = lib["old"]["lift"]
counts = Counter()


def pair(x, y):
    return (app(0, lift(x, 1), lift(y, 1)),)


def num(n):
    body = 0
    for _ in range(n):
        body = app(1, body)
    return lam(2, body)


def step(t, path=()):
    counts["beta"] += 1
    return one(t, path)


def head(t, prefix=()):
    q = t
    for j in prefix:
        q = q[j]
    while not redex(q):
        need(isinstance(q, tuple) and len(q) == 2, "missing head step")
        q = q[0]
        prefix += (0,)
    return step(t, prefix)


def unfold(i, k, hit):
    """Literal driver with a supplied Boolean and the computed projection branch."""
    a = lam(4, app(2, J, 3, 2, 1, 0))
    b = K if hit else lam(2, 0)
    # On i, form q_i by adding i rightmost unused binders under the first.
    # The body at x is i (lambda u v.u) x.
    answer = (app(2, K, 0),)
    succ = lam(3, app(1, app(2, 1, 0)))
    recur = app(3, 3, 2, 1, app(succ, 0))
    layer = pair(app(I, recur), app(omega, recur))
    target = lam(4, app(app(I, b), answer, layer))
    c = code(target)

    def term(j):
        return app(a, a, c, num(i), num(j))

    t = term(k)
    need([p for p, x in walk(t) if redex(x)] == [(0, 0, 0)], "extra old redex")
    for _ in range(4):
        t = head(t)
    p = (0, 0, 0, 0)
    t = step(t, p)
    for path in restore(t[0][0][0][0], target):
        t = step(t, p + path)
    for _ in range(7):
        t = head(t)
    if hit:
        for _ in range(3*i+2):
            paths = [p for p, x in walk(t) if redex(x)]
            if not paths:
                break
            t = step(t, paths[0])
        need(t == lam(i+1, i), "wrong cutoff")
        counts["hit"] += 1
    else:
        for p in [(0, 0, 1, 1, 1), (0, 1, 1, 1)]:
            t = step(t, p)
            t = head(t, p + (0, 0, 1))
            t = head(t, p + (0, 0, 1))
        need(t == pair(app(I, term(k+1)), app(omega, term(k+1))),
             "did not restore both calls literally")
        counts["miss"] += 1

def tables(n):
    rows = list(range(1 << n))
    top = len(rows)-1
    # Exhaust partial tables by literal subset operations, including constant P.
    models = [dict.fromkeys(rows, 1)]
    for mask in rows:
        table = {}
        for row in rows:
            m = (mask & row).bit_count()
            if m <= 1:
                table[row] = m
        models.append(table)
    good = full = 0
    for out in product([-1, 0, 1], repeat=len(rows)):
        hits = [r for r in rows if out[r] == 1]
        realizable = any(all(out[r] < 0 or table.get(r) == out[r] for r in rows)
                         for table in models)
        # Independently choose one path for each hit. A path must force P
        # wherever its input is P. Two different paths must not collide.
        zeroes = [r for r in rows if out[r] == 0]
        eligible = [v for v in (1 << j for j in range(n))
                    if not any(v & r for r in zeroes)]
        possible = not zeroes  # constant P
        if not possible:
            choices = [[v for v in eligible if v & r] for r in hits]
            for witness in product(*choices):
                if all(len({v for v in witness if v & r}) <= 1 for r in hits):
                    possible = True
                    break
        need(possible == realizable, "incompatible choice test")
        if possible:
            good += 1
            if -1 not in out:
                full += 1
    need(full == n+2, "extra total table")
    if n >= 2:
        need(not any(all(table.get(r) == int(r != 0) for r in rows)
                     for table in models), "OR")
    return {"arity": n, "tested": 3**(top+1), "permitted": good, "total": full}


if __name__ == "__main__":
    for i, k, hit in product(range(3), range(4), range(2)):
        unfold(i, k, hit)
    print(json.dumps({"tables": [tables(n) for n in range(4)], "trace": counts},
                     indent=2, sort_keys=True))
