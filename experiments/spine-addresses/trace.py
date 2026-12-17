"""Delete a different subset of barriers in two copies of the same argument."""
from pathlib import Path
from runpy import run_path
import json
import sys

base = run_path(str(Path(__file__).resolve().parents[1] / "normal-inputs/trace.py"))
(app, I, Q, zero, succ, lam, normal, generator, gate, field, need, slot,
 walk, redex, step, clear) = (
    base[key] for key in ("app I Q zero succ lam normal generator gate field "
                          "need slot walk redex step clear").split()
)


def normalize(t):
    for i in range(40):
        addr = next((q for q, w in walk(t) if redex(w)), None)
        if addr is None:
            need(normal((t,)), "one open name")
            return t, i
        t = step(t, addr)
    raise AssertionError("control did not stop")


def deletes(before, after, depth=0):
    # z is the sole fresh name. Check actual inclusion of decorations.
    if before == after:
        return 0
    if isinstance(before, int):
        return None
    if len(before) == 2 and before[0] == depth:
        n = deletes(before[1], after, depth)
        if n is not None:
            return n+1
    if isinstance(after, int) or len(before) != len(after):
        return None
    n = 0
    for x, y in zip(before, after):
        m = deletes(x, y, depth+(len(before) == 1))
        if m is None:
            return None
        n += m
    return n


def run():
    f, g = generator(-1, 5, False)
    t = succ(zero)

    def body(q):
        return lam(3, app(2, app(3, f), f, g, 0, t, app(0, app(2, q, 1)),
                          app(2, app(3, g), f, g, 0, t)))

    def layer(x):
        return (app(1, f, f, g, 0, t, app(0, base["e"]["lift"](x, 1)),
                    app(1, g, f, g, 0, t)),)

    right = body(lam(1, app(0, I, app(4, 0))))
    left = body(Q)
    d = gate(f, g)
    start = app(Q, right)
    need(clear(start) == app(Q, d), "actual start")
    first, cost1 = normalize(start)
    blocked = app(0, right)
    need(first == layer(layer(app(blocked, I, app(0, blocked)))), "first stop")
    cut = layer(layer(app(left, I, right)))
    n = deletes(first, cut)
    need(n == 4, "only four box deletions")
    need(clear(cut) == clear(first), "erasure unchanged")
    target, cost2 = normalize(cut)
    expected = app(d, I, d)
    for _ in range(5):
        expected = field(f, g, expected)
    need(clear(target) == expected, "five layers with a pending gate")
    return dict(first=cost1, deleted=n, second=cost2, layers=5,
                contractions=base["e"]["counts"]["beta"])


LEAN = base["LEAN"].split("#print axioms")[0] + r"""inductive Thin : {A : Type} → A → T A → T A → Prop where
  | var {A : Type} {k : A} (x : A) : Thin k (var x) (var x)
  | app {A : Type} {k : A} {a b c d : T A} :
    Thin k a c → Thin k b d → Thin k (app a b) (app c d)
  | lam {A : Type} {k : A} {u v : T (Option A)} :
    Thin (some k) u v → Thin k (lam u) (lam v)
  | drop {A : Type} {k : A} {u v : T A} : Thin k u v → Thin k u (T.app (T.var k) v)

theorem Thin.rename (h : Thin k m n) (r : A → B) :
    Thin (r k) (ren r m) (ren r n) := by
  induction h generalizing B with
  | var => exact .var _
  | app _ _ a b => exact .app (a r) (b r)
  | lam _ a => exact .lam (a (Option.map r))
  | drop _ a => exact .drop (a r)

theorem Thin.useSub (h : Thin k m n) {r s : A → T B} {l : B}
    (f : r k = T.var l) (g : s k = T.var l) (a : ∀ x, Thin l (r x) (s x)) :
    Thin l (sub r m) (sub s n) := by
  have lifts {X Y : Type} {k : X} {l : Y} {t : X → T Y}
      (e : t k = T.var l) : up t (some k) = T.var (some l) := by rw [up,e,ren]
  have both {X Y : Type} {l : Y} {s t : X → T Y} (a : ∀ x, Thin l (s x) (t x)) :
      ∀ x, Thin (some l) (up s x) (up t x) := by
    intro x
    cases x with
    | none => exact .var _
    | some x => exact (a x).rename some
  induction h generalizing B with
  | var x => exact a x
  | app _ _ u v => exact .app (u f g a) (v f g a)
  | lam _ u => exact .lam (u (lifts f) (lifts g) (both a))
  | drop _ u => rw [sub,sub,g]; exact .drop (u f g a)

theorem Thin.insert {u v : T (Option A)} (h : Thin (some k) u v)
    (a : Thin k m n) : Thin k (sub (plug m) u) (sub (plug n) v) := by
  apply h.useSub (r := plug m) (s := plug n) (l := k) rfl rfl
  intro x
  cases x with
  | none => exact a
  | some => exact .var _

theorem Thin.expose {u : T (Option A)} (i : Nat) (h : Thin k m (wall k i (T.lam u))) :
    ∃ j v, m = wall k j (T.lam v) ∧ Thin (some k) v u := by
  induction i generalizing m with
  | zero =>
    rw [wall] at h
    cases h with
    | lam e => exact ⟨0,_,rfl,e⟩
  | succ i ih =>
    rw [wall] at h
    cases h with
    | drop a => exact ih a
    | app a b =>
      cases a
      obtain ⟨j,v,rfl,p⟩ := ih b
      exact ⟨j+1,v,rfl,p⟩

theorem Cross.id (t : T A) : Cross k t t := by
  induction t with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ b => exact .lam b

theorem Trace.chain (a : Trace k m n) (b : Trace k n p) : Trace k m p := by
  induction b with
  | refl => exact a
  | inside _ e ih => exact .inside ih e
  | over _ e ih => exact .over ih e

theorem Trace.weaken (a : Trace k m n) (p : T A) :
    Trace k (app p m) (app p n) := by
  induction a with
  | refl => exact .refl
  | inside _ e ih => exact .inside ih (.app (.refl _) e)
  | over _ e ih => exact .over ih (.app (.id _) e)

theorem Trace.left (a : Trace k m n) (p : T A) :
    Trace k (app m p) (app n p) := by
  induction a with
  | refl => exact .refl
  | inside _ e ih => exact .inside ih (.app e (.refl _))
  | over _ e ih => exact .over ih (.app e (.id _))

theorem Trace.close {u v : T (Option A)} (a : Trace (some k) u v) :
    Trace k (lam u) (lam v) := by
  generalize eq : some k = l at a
  induction a with
  | refl => exact .refl
  | inside _ e ih => exact .inside ih (.lam e)
  | over _ e ih => cases eq; exact .over ih (.lam e)

theorem Trace.wallLift (a : Trace k m n) (j : Nat) :
    Trace k (wall k j m) (wall k j n) := by
  induction j with
  | zero => exact a
  | succ _ ih => exact ih.weaken _

theorem simulate (a : Cross k m n) (e : Thin k p m) :
    ∃ q, Trace k p q ∧ Thin k q n := by
  induction a with
  | var => cases e; exact ⟨_,.refl,.var _⟩
  | lam _ ih =>
    cases e with
    | lam e =>
      obtain ⟨_,t,f⟩ := ih e
      exact ⟨_,t.close,.lam f⟩
  | app a _ ih jh =>
    cases e with
    | app l r =>
      obtain ⟨_,t,f⟩ := ih l
      obtain ⟨_,u,g⟩ := jh r
      exact ⟨_,(t.left _).chain (u.weaken _),.app f g⟩
    | drop b =>
      cases a
      obtain ⟨_,u,g⟩ := jh b
      exact ⟨_,u,.drop g⟩
  | @fire A k u v b d i _ _ ih jh =>
    cases e with
    | app l r =>
      obtain ⟨j,v',rfl,x⟩ := Thin.expose (i+1) l
      obtain ⟨_,t,f⟩ := ih x
      obtain ⟨_,a,g⟩ := jh r
      have s := ((t.close.wallLift j).left _).chain (a.weaken _)
      cases j with
      | zero =>
        exact ⟨_,.inside s (.root (.refl _) (.refl _)),.drop (f.insert (.drop g))⟩
      | succ j =>
        exact ⟨_,.over s (.fire j (.id _) (.id _)),.app (.var _) (f.insert (.app (.var _) g))⟩

#print axioms simulate
end NormalInputs
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        print(json.dumps(run(), indent=2))
