"""Controls for the binder representation, pending tags and the two zero tests."""
from itertools import product
from pathlib import Path
import json
import runpy
import sys


def controls():
    root = Path(__file__).resolve().parents[2]
    a = runpy.run_path(str(root / "experiments/fixed-portfolios/trace.py"))
    app, lam, lift, head, need, f, g, k, I, K, omega = (
        a[j] for j in "app lam lift head need f g index I K omega".split())

    def pair(x, y):
        return lam(1, app(0, lift(x, 1), lift(y, 1)))

    def tag(p, q):
        return pair(pair(p, q), K)

    def install(u):
        return lam(1, app(f, k, app(0, lift(u, 1)), app(g, k)))

    w = lam(3, app(2, 2, install(tag(1, 0))))

    def wrap(p):
        return app(w, w, p)

    def binder(p):
        return lam(1, wrap(install(tag(lift(p, 1), 0))))

    def open_once(t):
        first = head(t)
        need(first[1] == t[1], "pending operand")
        return head(first)

    # Last operand of a pending seed may literally equal a d label.
    d = install(pair(I, I))
    z = install(tag(d, app(1, 1, app(I, 0))))
    r = lam(2, binder(z))
    for t in (0, d, I, omega):
        need(open_once(wrap(t)) == binder(t), "T unfolding")
        need(open_once(app(r, r, t)) ==
             binder(install(tag(d, app(r, r, app(I, t))))), "seed unfolding")
        for q in (0, I, omega):
            need(head(app(binder(t), q)) == wrap(install(tag(t, q))), "action")

    # Locate x under the literal C at the old slot, checking both expansions.
    def occurrences(t, depth=0, path=()):
        if isinstance(t, int):
            if t >= depth:
                need(t == depth, "unexpected free variable")
                yield path, depth
            return
        for j, u in enumerate(t):
            yield from occurrences(u, depth + (len(t) == 1), path + (j,))

    def inspect(t):
        ((path, depth),) = tuple(occurrences(t))
        # From the root of C: outer lambda, its operator, inner pair,
        # inner lambda, second operand.
        need(path[-5:] == (0, 0, 1, 0, 1), "position of x")
        q = t
        for j in path[:-5]:
            q = q[j]
        need(q == tag(omega, depth - 2), "first entry")
        return path

    initial = install(tag(omega, 0))
    arms = []
    for count, path in ((8, (0,)), (6, (0, 1))):
        t = initial
        for _ in range(count):
            inspect(t)
            t = head(t, path)
        arms.append(inspect(t))
    need(arms[0] != arms[1], "unchanged address on both histories")

    # Z expands to ZZ, so the all-U test alone identifies every word.
    v = lam(1, app(0, 0, app(0, 0)))
    zero = app(v, v)
    need(head(zero) == app(zero, zero), "self-absorbing zero")

    def read(t, change):
        if isinstance(t, int):
            return app(zero, I) if t == change else zero
        x, y = (read(u, change) for u in t)
        return zero if x == y == zero else app(x, y)

    levels = [[], list(range(3))]
    for n in range(2, 6):
        levels.append([(p, q) for i in range(1, n)
                       for p in levels[i] for q in levels[n-i]])
    trees = sum(levels, [])
    need({read(t, None) for t in trees} == {zero}, "uniform test")
    need(len({tuple(read(t, j) for j in range(3)) for t in trees}) ==
         len(trees), "single changes")

    # Prefix-free comparison off D. Include the commuting negative controls.
    words = ["".join(w) for n in range(1, 7) for w in product("FG", repeat=n)]
    distinct = 0
    for x, y in product(words, repeat=2):
        if x + y == y + x:
            continue
        distinct += 1
        for i, j in product(range(1, 4), repeat=2):
            left, right = x * i, y * j
            need(left + right != right + left, "commuting powers")
    return {"heads": a["stats"]["contractions"], "paths": arms, "trees": len(trees),
            "word_pairs": len(words)**2, "noncommuting": distinct}


LEAN = r"""import FrontierResearch.Probes
open FrontierResearch
open T Factor BohmView Bohm BohmSeed Probes Injective
namespace Transfer
variable {A : Type}
local infixl:70 " ·ₗ " => T.app
def high (f b : A) (m : T A) : Prop := ∃ k, Red m (it (var f) k (var b))

theorem mark {f b : A} (ne : f ≠ b) {m : T (Option A)} {k : Nat}
    (h : sub (plug (var b)) m = it (var f) k (var b)) :
    (∀ u : T A, sub (plug u) m = it (var f) k (var b)) ∨
    m = it (var (some f)) k (var none) := by
  induction k generalizing m with
  | zero =>
    cases m with
    | app => contradiction
    | lam => contradiction
    | var a =>
      cases a with
      | none => exact Or.inr rfl
      | some a =>
        have e : a = b := T.var.inj h
        subst a
        exact Or.inl (fun _ => rfl)
  | succ k ih =>
    cases m with
    | lam => contradiction
    | var a => cases a <;> contradiction
    | app l r =>
      have ⟨sl,sr⟩ := T.app.inj h
      have el : l = var (some f) := by
        cases l with
        | lam => contradiction
        | app => contradiction
        | var a =>
          cases a with
          | none => exact False.elim (ne (T.var.inj sl).symm)
          | some a => rw [T.var.inj sl]
      rw [el]
      rcases ih sr with t|t
      · left
        intro u
        rw [it,sub,t u]
        rfl
      · rw [t]
        exact .inr rfl

theorem fork {f b : A} (ne : f ≠ b) (m : T (Option A))
    (h : high f b (sub (plug (var b)) m)) :
    (∀ u : T A, high f b (sub (plug u) m)) ∨
    ∀ Z : Closed, Beta (sub (fun i => i.elim Z (fun _ => ident)) m) Z := by
  obtain ⟨k,h⟩ := h
  have plain : inert (plug (var b)) := by
    intro x
    cases x <;> exact .inl ⟨_,rfl⟩
  obtain ⟨n,s,t⟩ := Probes.pullRed plain h
  rcases mark ne t with d|d
  · left
    intro u
    exact ⟨k,by rw [← d u]; exact subRed _ s⟩
  right
  subst n
  intro Z
  apply Beta.trans (subRed _ s).sound
  rw [itSub]
  change Beta (it ident k Z) Z
  clear h s t
  induction k with
  | zero => exact .refl
  | succ k ih => exact (identFixed _).trans ih

abbrev Expr (A : Type) := T (A ⊕ Bool)
def app2 (d : Expr A) (l r : T A) := sub (Sum.elim var (fill l r)) d
def probe (d : Expr A) (i : Bool) (W : T A) : T (Option A) :=
  sub (Sum.elim (fun a => var (some a))
    (fun j => if j = i then var none else ren some W)) d
def erase (d : Expr A) : T Bool :=
  sub (Sum.elim (fun _ => closedIn ident) var) d
def forget (W : T A) : Closed := sub (fun _ => ident) W

theorem atProbe (d : Expr A) (W u : T A) (i : Bool) :
    sub (plug u) (probe d i W) =
      (if i then app2 d W u else app2 d u W) := by
  unfold probe app2
  rw [subSub]
  cases i <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
    refine congrArg (fun t => sub t d) (funext ?_) <;>
    intro x <;> cases x with
    | inl => rfl
    | inr j => cases j <;> first | rfl | exact cancel _ _

theorem atErase (d : Expr A) (W : T A) (Z : Closed) (i : Bool) :
    sub (fun a => a.elim Z (fun _ => ident)) (probe d i W) =
      sub (if i then fill (forget W) Z else fill Z (forget W)) (erase d) := by
  unfold probe erase
  rw [subSub,subSub]
  refine congrArg (fun t => sub t d) (funext ?_)
  intro x
  cases x with
  | inl a => simp [Sum.elim,sub,closedSub,closedSelf]
  | inr j =>
    cases i <;> cases j <;> first
      | rfl
      | exact subRen W some (fun a => a.elim Z (fun _ => ident))

theorem two {f b : A} (ne : f ≠ b) (d : Expr A) (U V : T A)
    (l : high f b (app2 d (var b) V)) (r : high f b (app2 d U (var b))) :
    (∀ u : T A, high f b (app2 d u V)) ∨ (∀ u : T A, high f b (app2 d U u)) := by
  have h := fork ne (probe d false V)
  have k := fork ne (probe d true U)
  simp only [atProbe,atErase,Bool.false_eq_true,if_false,if_true] at h k
  rcases h l with a | a
  · exact .inl a
  rcases k r with c | c
  · exact .inr c
  exact False.elim (noClosedAxes (erase d) (forget U) (forget V) a c)

def translates (f b : A) (p : Closed → Prop) (r : Closed → T A) : Prop :=
  ∀ v : T Bool, ∃ d : Expr A, ∀ X Y : Closed,
    p (sub (fill X Y) v) ↔ high f b (app2 d (r X) (r Y))

theorem dichotomy {f b : A} (ne : f ≠ b) {p : Closed → Prop} {r : Closed → T A}
    (stable : ∀ {u v}, Beta u v → (p u ↔ p v))
    (tr : translates f b p r) {F : Closed}
    (visits : ∀ k, ∃ N, k ≤ N ∧ ∃ X, r X = var b ∧ p (it F (N+1) X)) :
    Infinite F ∨ ∃ m, ∀ n, m ≤ n → ∀ Y, p (it F n Y) := by
  by_cases h : ∀ i j, Beta (sol F i) (sol F j) → i = j
  · exact .inl ⟨sol F,solFixed F,h⟩
  right
  obtain ⟨i,h⟩ := Classical.not_forall.mp h
  obtain ⟨j,h⟩ := Classical.not_forall.mp h
  obtain ⟨e,ne'⟩ := Classical.not_imp.mp h
  obtain ⟨k,g⟩ := axes e ne'
  obtain ⟨N,le,X,rx,hit⟩ := visits k
  obtain ⟨v,s⟩ := g N le
  obtain ⟨d,a⟩ := tr v
  have l := (a X _).mp ((stable (s X).1).mpr hit)
  have t := (a _ X).mp ((stable (s X).2).mpr hit)
  rw [rx] at l t
  have all : ∀ Y, p (it F (N+1) Y) := by
    intro Y
    rcases two ne d _ _ l t with z|z
    · exact (stable (s Y).1).mp ((a Y _).mpr (z _))
    · exact (stable (s Y).2).mp ((a _ Y).mpr (z _))
  refine ⟨N+1,?_⟩
  intro n hn Y
  have q := all (it F (n-(N+1)) Y)
  rw [← itAdd,Nat.sub_add_cancel hn] at q
  exact q

theorem periodic {f b : A} (ne : f ≠ b) {p : Closed → Prop} {r : Closed → T A}
    (stable : ∀ {u v}, Beta u v → (p u ↔ p v))
    (tr : translates f b p r) {F X : Closed}
    (per : Periodic F X) (rx : r X = var b) (hit : p X) :
    Infinite F ∨ ∃ m, ∀ n, m ≤ n → ∀ Y, p (it F n Y) := by
  obtain ⟨a,h⟩ := per
  have many (k : Nat) : Beta (it F (k*(a+1)) X) X := by
    induction k with
    | zero => rw [Nat.zero_mul]; exact .refl
    | succ k ih =>
      rw [Nat.succ_mul,itAdd]
      exact (itCongr .refl _ ih).trans h
  apply dichotomy ne stable tr
  intro k
  have q := many (k+1)
  rw [Nat.succ_mul, ← Nat.add_assoc] at q
  exact ⟨k*(a+1)+a,Nat.le_trans (Nat.le_mul_of_pos_right k (Nat.succ_pos a))
    (Nat.le_add_right _ _),X,rx,(stable q).mpr hit⟩

#print axioms Transfer.periodic
end Transfer
"""

if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN)
    elif len(sys.argv) == 1:
        print(json.dumps(controls(), sort_keys=True))
    else:
        raise SystemExit("use no arguments or --stdin")
