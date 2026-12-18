"""Moving stop. Small closed β paths, schedule controls and Lean via --stdin."""
from itertools import product
import json
from pathlib import Path
from runpy import run_path
import sys

LEAN = r"""import FrontierResearch
namespace FrontierResearch.ScheduledProbe
open T
abbrev Allow := Closed → Closed → Prop
variable {A B : Type} {a b c : T A} {u : Allow}

def Good (u : Allow) (l r : T A) : Prop :=
  ∀ (s : A → Closed) (v w : Closed), Beta (sub s l) v → Beta (sub s r) w → u v w

theorem Good.renamed (h : Good u a b) (r : A → B) :
    Good u (ren r a) (ren r b) := by
  intro s v w l k
  rw [subRen] at l k
  exact h _ _ _ l k

theorem Good.inst (h : Good u a b) (r : A → T B) :
    Good u (sub r a) (sub r b) := by
  intro s v w l k
  rw [subSub] at l k
  exact h _ _ _ l k

theorem Good.later {p q : T A} (h : Good u a b) (x : Par a p) (y : Par b q) :
    Good u p q := by
  intro s v w l k
  have xl : Par (sub s a) (sub s p) := x.subst (fun _ => .refl _)
  have yr : Par (sub s b) (sub s q) := y.subst (fun _ => .refl _)
  exact h s v w (xl.sound.trans l) (yr.sound.trans k)

inductive Tick (u : Allow) : {A : Type} → T A → T A → Prop where
  | var {A : Type} (x : A) : Tick u (var x) (var x)
  | app {A : Type} {m n p q : T A} : Tick u m p → Tick u n q → Tick u (app m n) (app p q)
  | lam {A : Type} {m n : T (Option A)} : Tick u m n → Tick u (lam m) (lam n)
  | root {A : Type} {m p : T (Option A)} {n q : T A} :
      Good u (lam m) n → Tick u m p → Tick u n q →
      Tick u (app (lam m) n) (sub (plug q) p)

theorem Tick.raw (h : Tick u a b) : Par a b := by
  induction h with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ l => exact .lam l
  | root _ _ _ l r => exact .root l r

theorem Tick.rename (h : Tick u a b) (r : A → B) : Tick u (ren r a) (ren r b) := by
  induction h generalizing B with
  | var => exact .var _
  | app _ _ l t => exact .app (l _) (t _)
  | lam _ l => exact .lam (l _)
  | root k _ _ l t =>
    rw [contractRen]
    exact .root (k.renamed r) (l _) (t _)

theorem upTick {s t : A → T B} (h : ∀ x, Tick u (s x) (t x)) :
    ∀ x, Tick u (up s x) (up t x)
  | none => .var _
  | some x => (h x).rename some

theorem Tick.subst (h : Tick u a b) {s t : A → T B} (hs : ∀ x, Tick u (s x) (t x)) :
    Tick u (sub s a) (sub t b) := by
  induction h generalizing B with
  | var => exact hs _
  | app _ _ l r => exact .app (l hs) (r hs)
  | lam _ l => exact .lam (l (upTick hs))
  | root k _ _ l r =>
    rw [contractSub]
    exact .root (k.inst s) (l (upTick hs)) (r hs)

theorem Tick.contract {p q : T (Option A)} (h : Tick u p q) (k : Tick u a b) :
    Tick u (sub (plug a) p) (sub (plug b) q) := by
  apply h.subst
  intro x
  cases x with
  | none => exact k
  | some => exact .var _

theorem project (h : Tick u a b) (k : Par a c) : ∃ n, Tick u c n ∧ Par b n := by
  induction h with
  | var => cases k; exact ⟨_, .var _, .var _⟩
  | lam _ ih =>
    cases k with
    | lam d =>
      obtain ⟨_, l, r⟩ := ih d
      exact ⟨_, .lam l, .lam r⟩
  | app hl _ il ir =>
    cases k with
    | app x y =>
      obtain ⟨_, p, q⟩ := il x
      obtain ⟨_, v, w⟩ := ir y
      exact ⟨_, .app p v, .app q w⟩
    | root x y =>
      cases hl
      obtain ⟨_, p, q⟩ := il (.lam x)
      obtain ⟨_, v, w⟩ := ir y
      cases p with
      | lam d =>
        cases q with
        | lam e => exact ⟨_, d.contract v, .root e w⟩
  | root g _ _ il ir =>
    cases k with
    | app x y =>
      cases x with
      | lam l =>
        obtain ⟨_, p, q⟩ := il l
        obtain ⟨_, v, w⟩ := ir y
        exact ⟨_, .root (g.later (.lam l) y) p v, q.contract w⟩
    | root x y =>
      obtain ⟨_, p, q⟩ := il x
      obtain ⟨_, v, w⟩ := ir y
      exact ⟨_, p.contract v, q.contract w⟩

theorem strip (h : Red a c) (k : Tick u a b) : ∃ n, Tick u c n ∧ Red b n := by
  induction h generalizing b with
  | refl => exact ⟨_, k, .refl⟩
  | step x _ ih =>
    obtain ⟨_, p, q⟩ := project k x
    obtain ⟨_, v, w⟩ := ih p
    exact ⟨_, v, .step q w⟩

inductive Run : List Allow → T A → T A → Prop where
  | nil {x : T A} : Run [] x x
  | cons {x y z : T A} {u : Allow} {s : List Allow} :
      Tick u x y → Run s y z → Run (u :: s) x z

theorem rectangle {s : List Allow} (h : Run s a b) (k : Red a c) :
    ∃ z, Run s c z ∧ Red b z := by
  induction h generalizing c with
  | nil => exact ⟨_, .nil, k⟩
  | cons x _ ih =>
    obtain ⟨_,v,w⟩ := strip k x
    obtain ⟨_,i,j⟩ := ih w
    exact ⟨_,.cons v i,j⟩
#print axioms rectangle
end FrontierResearch.ScheduledProbe
"""


base = Path(__file__).resolve().parents[1]
lib = run_path(str(base / "regular-separation/probe.py"))
app, lam, I, one, redex, walk, need = (
    lib[k] for k in "app lam I one redex walk need".split())
D = lam(1, app(0, 0))
omega = app(D, D)
zero = lam(2, 0)


def numerator(i):
    m = 0
    for _ in range(i):
        m = app(1, m)
    return lam(2, m)


def projection(arity, slot):
    return lam(arity, arity-1-slot)


def gen():
    # In f the names p q a t y v have indices 5 4 3 2 1 0.
    def succ(i):
        return lam(2, app(1, app(i+2, 1, 0)))
    upper = succ(2)
    child = app(5, 5, 4, 3, upper, 1, app(4, 5, 4, 3, upper))
    f = lam(6, app(5, 5, 4, 3, 2, app(3, I), app(child, 0)))
    # In g they are p q a t. Both prints are I.
    upper = succ(0)
    g = lam(4, app(3, 3, 2, 1, upper, app(1, I),
                   app(2, 3, 2, 1, upper), app(2, 3, 2, 1, 0)))
    return f, g


F, G = gen()


def field(f, g, a, x):
    return app(f, f, g, a, zero, app(a, x), app(g, f, g, a, zero))


def literal(x):
    return lam(1, field(F, G, 0, x))


def normal(t):
    return all(not redex(q) for _, q in walk(t))


def step(t):
    q = t
    while not redex(q):
        need(isinstance(q, tuple) and len(q) == 2, "no head redex")
        q = q[0]
    # The independent named checker works on the redex itself, with its
    # surrounding indices free. The remaining spine operands are unchanged.
    return app(one(q, ()), *slots(t)[2:])


def force(t, n):
    for _ in range(n):
        t = step(t)
    return t


def pack(*v):
    return lam(1, app(0, *v))


def slots(t):
    a = []
    while isinstance(t, tuple) and len(t) == 2:
        a.append(t[1])
        t = t[0]
    return [t, *reversed(a)]


def plain():
    # In the body of V, s is 1 and a is 0.
    p, q, v = (app(1, projection(4, j)) for j in range(3))
    half = lam(2, field(p, q, 0, app(v, 1)))
    need(normal(half) and normal(F) and normal(G), "unexpected internal redex")
    hits = set()
    for n in range(5):
        tag = app(omega, numerator(n))
        bundle = pack(F, G, half, tag)
        w = app(bundle, projection(4, 2), bundle)
        r = w
        for _ in range(5):
            need(r[1] == bundle, "pending last argument")
            r = step(r)
        need(r == app(half, bundle), "hit missing")
        hits.add(r)
        layer = slots(step(r)[0])
        check_selectors(layer, w, 4)
    need(len(hits) == 5, "tag collision in pending syntax")
    return len(hits)


def check_selectors(stage, x, arity):
    # Only complete the six auxiliary tuple projections in the first field.
    tail = slots(stage[-1])
    for row, literal_ops in ((stage, [F, F, G]), (tail, [G, F, G])):
        row[:2] = [app(*row[:2])]  # Restore the first getter from the flat spine.
        for i, op in enumerate(literal_ops):
            val = force(row[i], arity+1)
            need(val == op, "wrong getter")
            row[i] = val
    stage[-1] = app(*tail)
    need((app(*stage),) == literal(x), "not the exact next phase")


def run_cycle(period, blocks):
    # A block is the flat list [A, B, *Z]. Reduce in the open body with
    # a left free. Each large closed projection is decoded independently.
    entries = [term for block in blocks for term in block]
    arity = period+len(entries)+3
    copies = arity+3

    def get(r, i):
        return app(r, projection(arity, i))

    def phase(i, outer):
        r = outer+1 if isinstance(outer, int) else outer
        getters = [get(r, 2+period+j) for j in range(len(entries))]
        packet = lam(1, app(0, projection(period, i),
                            r+1 if isinstance(r, int) else r))
        return lam(1, app(*(getters*copies), get(r, 2+i), 0, r, packet))

    cores = [lam(3, field(get(1, 0), get(1, 1), 2,
                          phase((i+1) % period, 1))) for i in range(period)]
    need(all(map(normal, cores)), "non-normal half")
    bundle = pack(F, G, *cores, *entries, omega)
    stack = [get(bundle, 2+period+j) for j in range(len(entries))]
    need([force(x, arity+1) for x in stack] == entries, "wrong closed pair")
    seen = []
    for i in range(period):
        call = phase(i, bundle)[0]
        spine = slots(call)
        spine[:2] = [app(*spine[:2])]  # First getter on the operator spine.
        need(spine[:-4] == stack*copies, "not left-associated")
        seen.append(spine[-1])
        # Choose the same decoding in each of the disjoint projected entries.
        values = entries*copies
        paid = 0
        for _ in range(copies):
            need(values[:len(entries)] == entries, "stack not available")
            for block in blocks:
                need(values[:len(block)] == block, "wrong next letter")
                # The first contraction consumes the indicated B edge.
                need(redex(app(block[0], block[1])), "missing supply")
                val = step(app(*block))
                paid += 1
                steps = 0
                while val != I:
                    need(steps < 40, "fixture did not return I")
                    val = step(val)
                    steps += 1
                del values[:len(block)]
                if values:
                    need(step(app(val, values[0])) == values[0], "no reset")
        need(paid == len(blocks)*copies and not values, "missing interval")
        # The final I consumes the driver projection before the packet.
        need(step(app(I, spine[-4])) == spine[-4], "missing driver")
        driver = force(spine[-4], arity+1)
        need(driver == cores[i], "wrong selected phase")
        body = force(app(driver, *spine[-3:]), 2)
        need(body[1] == seen[-1], "packet did not survive")
        check_selectors(slots(step(body)), phase((i+1) % period, bundle), arity)
    need(len(set(seen)) == period, "phase collision")
    return dict(period=period, word_length=len(blocks), arity=arity,
                right_rounds=arity+1, readings=copies, supplies=paid)


def cut_counterexample():
    # P contracts the inner I x, Q the outer I I. An insertion exposes
    # a closed I I to P and leaves no residual for Q.
    start = app(lam(1, app(I, 0)), I)
    ii = app(I, I)
    need(one(start, (0, 0)) == ii and one(start, ()) == ii, "bad peak")
    need(one(ii, ()) == I and normal(I), "unexpected endpoint")
    return [1, 1, 1]


def read(seq, d):
    # All prefixes of the repeated test word readable on this schedule.
    lengths = {0}
    for mask in seq:
        lengths |= {i+1 for i in lengths if mask & (1 << (i % d))}
    return max(lengths)//d


def schedules():
    count, losses = 0, 0
    for d, n in [(1, 8), (2, 6), (3, 4)]:
        for seq in product(range(2**d), repeat=n):
            p = read(seq, d)
            for j in range(n+1):
                a = read(seq[:j], d)
                b = read(seq[j:], d)
                need(a+b <= p <= a+b+1, "concatenation cost")
                count += 1
                losses += p > a+b and b == 0
    need(bool(losses), "no cut tested across a word")
    return dict(cuts=count, avoiding_suffix_extra=losses)


def main():
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
        return
    need(not sys.argv[1:], "usage: trace.py [--stdin]")
    # These include a divergence both ignored and repeated under a neutral.
    first = [D, I]
    second = [lam(2, 0), omega]
    third = [lam(2, app(0, 1, 1)), app(omega, D), lam(2, I)]
    cycles = [run_cycle(1, [first]), run_cycle(2, [second, first]),
              run_cycle(3, [third])]
    print(json.dumps(dict(plain_hits=plain(), cycles=cycles, schedules=schedules(),
                          peak=cut_counterexample()), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
