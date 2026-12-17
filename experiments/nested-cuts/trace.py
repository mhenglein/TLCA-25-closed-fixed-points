"""Finite controls for the shared data reader, barriers and depth test."""
from collections import Counter
from itertools import product, combinations
from pathlib import Path
from runpy import run_path
import json
import sys

env = run_path(str(Path(__file__).resolve().parents[1] / "return-components/trace.py"))
(var, lam, app, at, sub, step, get, normal, paths, q, d, J, S, K, I, z,
 code, count, layers) = (
    env[k] for k in ("var lam app at sub step get normal paths q d J S K I z "
                     "code count layers").split()
)


def half(block_left=False, block_right=False, guard=False):
    left = app(z, d) if block_left else d
    right = app(z, d) if block_right else d
    h = app(z, q) if guard else q
    return lam("d q", app(h, J, I, I, I, app(h, J, S, K, I, app(left, right, q))))


def masks(m):
    u = half()
    p = app(u, u, code(m))
    first = step(p)
    assert first.x.op == "lam" and not first.x.normal
    assert step(first).y.y is p
    old = var("rec")
    assert normal(at(step(first), "rr", lambda _: old)) is layers(m, old)
    # Pre-open the next self-application before supplying the data.
    early = at(first, "ldrrl", step)
    assert step(early) is at(step(first), "rrl", step)
    delay = {}
    for pos in paths(p):
        damaged = at(p, pos, lambda _: z)
        n = count(damaged, 3*m+1)
        assert n in range(0, 3*m+1, m)
        delay[pos] = n
    pair_count = 0
    for a, b in combinations(delay, 2):
        if b.startswith(a) or a.startswith(b):
            continue
        damaged = at(at(p, a, lambda _: z), b, lambda _: z)
        assert count(damaged, 3*m+1) == min(delay[a], delay[b])
        pair_count += 1
    return dict(first_block=sorted(Counter(delay.values()).items()),
                disjoint_pairs=pair_count)


def clean(x):
    if x.op == "lam":
        return lam(x.x, clean(x.y))
    if x.op != "app":
        return x
    if x.x is z:
        return clean(x.y)
    return app(clean(x.x), clean(x.y))


def barriers():
    histogram = Counter()
    for a, b, c, e in product([False, True], repeat=4):
        l = half(a, b, True)
        r = half(c, e, True)
        t = app(l, r, code(1))
        n = 0
        for _ in range(10):
            pos = next((p for p in paths(t) if get(t, p).op == "app"
                        and get(t, p).x.op == "lam"), None)
            if pos is None:
                break
            n += (get(t, pos).x.x == 'd')
            t = at(t, pos, step)
        if t.normal:
            assert n <= 3
            histogram[str(n)] += 1
            if n == 3:
                assert not (a or b or c) and e
                # Decode around the final self-application with its head held.
                p = app(half(), half(), code(1))
                source = clean(t)
                v = var("self")
                whole = app(half(), half())
                hit = [path for path in paths(source) if get(source, path) is whole]
                assert len(hit) == 1
                answer = normal(at(source, hit[0], lambda _: v))
                assert answer is layers(n, app(v, code(1)))
                assert sub(answer, v.x, whole) is layers(n, p)
        else:
            assert n == 5 and not (a or b or c or e)
            histogram["still_open_after_5"] += 1
    return histogram


def thresholds():
    # Independent arithmetic model with adversarial omissions above
    # the completeness bound. 1000 is outside the tested window.
    pad = [10, 11, 12]
    checks = 0
    for depths in product([0, 1, 3, 8, 15, 30, 1000], repeat=3):
        least = min(n+h for n, h in zip(pad, depths))
        for rho in range(least+5, least+11):
            for m in range(51):
                flags = [(False, True) if h <= m-n and h+3 >= rho else (h <= m-n,)
                         for n, h in zip(pad, depths)]
                for found in product(*flags):
                    assert any(found) == (least <= m)
                    checks += 1
    return checks


LEAN = r"""import FrontierResearch.Generator
namespace ReturnChecks
open FrontierResearch T Factor Generator
local infixl:70 " ·ₗ " => T.app
variable {A B : Type}

def tested (p : Program) : Program :=
  .node (.node (.node (.node (.node .s .i) .i) .i) (.node (.node .k .i) .i)) p

theorem allI (p : Program) : Red (fold J I I I p : Closed) I := by
  induction p with
  | leaf x => nomatch x
  | s | k | i => exact .refl
  | node l r ih jh =>
    apply Red.trans (Red.app (Red.app .refl ih) jh)
    exact .trans (.app fire .refl) (.trans fire fire)

theorem test (p : Program) : Red (dataTerm p ·ₗ J ·ₗ I ·ₗ I ·ₗ I : Closed) I := by
  apply Red.trans (Red.app (Red.app (Red.app fire .refl) .refl) .refl)
  simp only [sub, subFold, up, plug]
  apply Red.trans (Red.app (Red.app fire .refl) .refl)
  simp only [sub, subFold, up]
  apply Red.trans (Red.app fire .refl)
  simp only [sub, subFold, up]
  apply Red.trans fire
  rw [subFold]
  exact allI p

theorem forceSKI : Red (S ·ₗ I ·ₗ I ·ₗ I ·ₗ (K ·ₗ I ·ₗ I) : Closed) I := by
  have k : Red (K ·ₗ I ·ₗ I : Closed) I := .trans (.app fire .refl) fire
  have s : Red (S ·ₗ I ·ₗ I ·ₗ I : Closed) I := by
    apply Red.trans (Red.app (Red.app fire .refl) .refl)
    apply Red.trans (Red.app fire .refl)
    apply Red.trans fire
    exact .trans (.app fire fire) fire
  exact .trans (.app s k) fire

def half : T A :=
  let d : T (Option (Option A)) := var (some none)
  let q : T (Option (Option A)) := var none
  lam (lam (q ·ₗ J ·ₗ I ·ₗ I ·ₗ I ·ₗ
    (q ·ₗ J ·ₗ S ·ₗ K ·ₗ I ·ₗ (d ·ₗ d ·ₗ q))))

def seed (F : Closed) : Closed :=
  half ·ₗ half ·ₗ dataTerm (tested (compile F))

theorem forward (F : Closed) : Red (seed F) (F ·ₗ seed F) := by
  let p := tested (compile F)
  let q : Closed := dataTerm p
  have de : Red (q ·ₗ J ·ₗ S ·ₗ K ·ₗ I) F :=
    .trans (decodeRed p) (.trans (.app forceSKI (compileRed F)) fire)
  unfold seed
  apply Red.trans (Red.app fire .refl)
  simp only [sub, plug, up]
  apply Red.trans fire
  simp only [sub, plug, cancel]
  exact .trans (.app (test p) (.app de .refl)) fire

def protect {A B : Type} (r : A → B) (k : B) : T A → T B
  | var x => var (r x)
  | app p q => var k ·ₗ protect r k p ·ₗ protect r k q
  | lam m => lam (protect (Option.map r) (some k) m)

theorem unpack (m : T A) (r : A → B) (k : B) (s : B → T A)
    (v : ∀ x, s (r x) = var x) (h : s k = I) :
    Par (sub s (protect r k m)) m := by
  induction m generalizing B with
  | var x => rw [protect, sub, v]; exact .var _
  | app p q l e =>
    simp only [protect,sub,h]
    exact .app (.root (.refl _) (l r k s v h)) (e r k s v h)
  | lam m ih =>
    rw [protect,sub]
    apply Par.lam (ih (Option.map r) (some k) (up s) _ _)
    · intro x
      cases x with
      | none => rfl
      | some x => simp only [Option.map, up, v, ren]
    · rw [up, h]; rfl

def ready (m : T A) : T A := lam (protect some none m)

def plain : {A : Type} → T A → Prop
  | _, var _ => True
  | _, lam b => plain b
  | _, app (lam _) _ => False
  | _, app p q => plain p ∧ plain q

theorem guarded (m : T A) (r : A → B) (k : B) : plain (protect r k m) := by
  induction m generalizing B with
  | var => trivial
  | app _ _ l e => exact ⟨⟨True.intro,l r k⟩,e r k⟩
  | lam _ ih => exact ih _ _

theorem readyNormal (m : T A) : plain (ready m) := guarded m some none

theorem release (m : T A) : ∃ u, Par (ready m ·ₗ I) u ∧ Par u m := by
  exact ⟨_,.root (.refl _) (.refl _),unpack m some none (plug I) (fun _ => rfl) rfl⟩

#print axioms forward
#print axioms readyNormal
#print axioms release
end ReturnChecks
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        assert __debug__ and not sys.argv[1:]
        print(json.dumps(dict(masks={str(m): masks(m) for m in (1, 2)},
                              barriers=barriers(), arithmetic=thresholds()), indent=2))
