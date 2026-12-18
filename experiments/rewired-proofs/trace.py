"""Arity displays, syntax controls and the Lean stdin replay for issue 149."""
from collections import Counter
from itertools import product
import json
from pathlib import Path
from runpy import run_path
import sys

LEAN = r'''import FrontierResearch.WeakHead

namespace FrontierResearch.RewiredProofs
open T WeakHead
set_option autoImplicit false
variable {A B : Type} {m n p : T A}

def dbl : T A := lam (app (var none) (var none))
def om : T A := app dbl dbl
def raw (u : T (Option A)) :=
  app om (app (app (var none) u) (var none))
def gate (x : T A) := lam (raw (ren some x))
def bank (g : T A) := lam (gate (app (ren some g) (var none)))
def code (g x : T A) := app (app (bank g) x) (bank g)

theorem subGate (x : T A) (s : A → T B) : sub s (gate x) = gate (sub s x) := by
  simp only [gate, raw, om, dbl, sub, up, subRen, renSub]

theorem start (g x : T A) : Head (code g x) (app (gate (app g x)) (bank g)) := by
  unfold code bank
  apply Head.left
  refine Eq.mp (congrArg (Head (app _ _)) ?_) Head.root
  rw [subGate,sub,sub,plug,cancel]

theorem ready (g x : T A) :
    Head (app (gate x) (bank g)) (app om (code g x)) := by
  unfold gate
  refine Eq.mp (congrArg (Head (app _ _)) ?_) Head.root
  simp only [raw,om,dbl,sub,up,plug,cancel]
  rfl

theorem omStep (h : Par om m) : m = om := by
  cases h with
  | app a b =>
    cases a with | lam a =>
     cases b with | lam b =>
      cases a with | app a c =>
       cases b with | app b d => cases a; cases c; cases b; cases d; rfl
  | root a b =>
    cases a with | app a c =>
     cases b with | lam b =>
      cases b with | app b d => cases a; cases c; cases b; cases d; rfl

theorem omRed (h : Red om m) : m = om := by
  generalize eq : (om : T A) = a at h
  induction h with
  | refl => rfl
  | step k _ ih => subst eq; exact (ih (omStep k).symm).trans (omStep k)

theorem rawStep {u v : T (Option A)} (h : Par (raw u) v) :
    ∃ w, v = raw w ∧ Par u w := by
  cases h with | app a b =>
   have e := omStep a
   cases e
   cases b with | app b c =>
    cases b with | app b d => cases b; cases c; exact ⟨_,rfl,d⟩

theorem rawRed {u v : T (Option A)} (h : Red (raw u) v) :
    ∃ w, v = raw w ∧ Red u w := by
  generalize eq : raw u = a at h
  induction h generalizing u with
  | refl => exact ⟨_,eq.symm,.refl⟩
  | step k _ ih =>
    subst eq
    obtain ⟨w,rfl,b⟩ := rawStep k
    obtain ⟨y,e,r⟩ := ih rfl
    exact ⟨y,e,.step b r⟩

theorem lamRed {u : T (Option A)} (h : Red (lam u) m) :
    ∃ w, m = lam w ∧ Red u w := by
  generalize eq : lam u = a at h
  induction h generalizing u with
  | refl => exact ⟨_,eq.symm,.refl⟩
  | step k _ ih =>
    subst eq
    cases k with | lam b =>
     obtain ⟨y,e,r⟩ := ih rfl
     exact ⟨y,e,.step b r⟩

def stops (g x t : T A) := t = code g x ∨
    t = app (gate (app g x)) (bank g) ∨ t = app om (code g (app g x))

theorem three (g x : T A) (r : Path m n) (a : stops g x m) : stops g x n := by
  induction r with
  | refl => exact a
  | step k _ ih =>
    apply ih
    rcases a with rfl | rfl | rfl
    · exact Or.inr (Or.inl (k.det (start g x)))
    · exact Or.inr (Or.inr (k.det (ready g _)))
    · have z : Head (om : T A) om := Head.root
      exact Or.inr (Or.inr (k.det (.left z)))

inductive EndAt (g x : T A) : T A → Prop where
  | initial {u : T (Option (Option A))} {v w : T A} :
      Red x v → EndAt g x (app (app (lam (lam u)) v) w)
  | pending {u : T (Option A)} {v : T A} :
      Red (ren some (app g x)) u → EndAt g x (app (lam (raw u)) v)
  | later {w : T A} : Red (code g (app g x)) w → EndAt g x (app om w)

theorem read {g x : T A} (r : Red (code g x) m) : EndAt g x m := by
  obtain ⟨u,b,h⟩ := factor r
  rcases three g x b (Or.inl rfl) with rfl | rfl | rfl
  · cases h with | app a _ =>
     cases a with | app a v =>
      cases a with | lam a =>
       obtain ⟨_,rfl,_⟩ := lamRed a
       exact .initial v
  · cases h with | app a _ =>
     cases a with | lam a =>
      obtain ⟨_,rfl,k⟩ := rawRed a
      exact .pending k
  · cases h with | app a b =>
     have e := omRed a.red
     cases e
     exact .later b

def iter (g x : T A) : Nat → T A
  | 0 => x
  | i+1 => iter g (app g x) i

theorem drop (x : T A) {u v : T (Option A)} (h : Red u v) :
    Red (sub (plug x) u) (sub (plug x) v) :=
  h.map (f := sub (plug x)) (fun k => k.subst (fun _ => .refl _))

theorem sameTime {g x y : T A} (a : Red (code g x) m) (b : Red (code g y) m) :
    ∃ i, Beta (iter g x i) (iter g y i) := by
  induction m with
  | var => cases read a
  | lam => cases read a
  | app l r _ ih =>
    cases read a with
    | initial p =>
      cases read b with
      | initial q => exact ⟨0,p.sound.trans q.sound.symm⟩
    | pending p =>
      cases read b with
      | pending q =>
        have p' := drop x p
        have q' := drop x q
        rw [cancel] at p' q'
        exact ⟨1,p'.sound.trans q'.sound.symm⟩
    | later p =>
      cases read b with
      | later q =>
        obtain ⟨i,h⟩ := ih p q
        exact ⟨i+1,h⟩

theorem unfoldCode (g x : T A) : Beta (code g x) (app om (code g (app g x))) :=
  (start g x).par.sound.trans (ready g _).par.sound

theorem kernel (g x y : T A) :
    Beta (code g x) (code g y) ↔ ∃ i, Beta (iter g x i) (iter g y i) := by
  constructor
  · intro h
    obtain ⟨_,a,b⟩ := churchRosser.mp h
    exact sameTime a b
  · rintro ⟨i,h⟩
    induction i generalizing x y with
    | zero => exact .app (.app .refl h) .refl
    | succ i ih =>
      exact (unfoldCode g x).trans
        ((Beta.app .refl (ih _ _ h)).trans (unfoldCode g y).symm)

theorem omTail (h : Red (app om m) n) :
    ∃ w, n = app om w ∧ Red m w := by
  generalize eq : app om m = t at h
  induction h generalizing m with
  | refl => exact ⟨_,eq.symm,.refl⟩
  | step k _ ih =>
    subst eq
    cases k with | app a b =>
     have e := omStep a
     cases e
     obtain ⟨w,s,r⟩ := ih rfl
     exact ⟨w,s,.step b r⟩

theorem omCancel (h : Beta (app om m) (app om n)) : Beta m n := by
  obtain ⟨_,a,b⟩ := churchRosser.mp h
  obtain ⟨_,rfl,c⟩ := omTail a
  obtain ⟨_,e,d⟩ := omTail b
  cases e
  exact c.sound.trans d.sound.symm

theorem after (g x : T A) (i : Nat) :
    iter g (app g x) i = app g (iter g x i) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => exact ih (app g x)

theorem settled (g x : T A) :
    Beta (app om (code g x)) (code g x) ↔
      ∃ i, Beta (app g (iter g x i)) (iter g x i) := by
  constructor
  · intro h
    have a := omCancel ((unfoldCode g x).symm.trans h.symm)
    obtain ⟨i,k⟩ := (kernel _ _ _).mp a
    rw [after] at k
    exact ⟨i,k⟩
  · rintro ⟨i,k⟩
    rw [← after] at k
    have a := (kernel _ _ _).mpr ⟨i,k⟩
    exact ((unfoldCode g x).trans (.app .refl a)).symm

#print axioms kernel
#print axioms settled
end FrontierResearch.RewiredProofs

namespace FrontierResearch.Scheduled
set_option autoImplicit false
variable {P X : Type} (g : X → X) (b : P → X)
def atTime (z : P) : Nat → X
  | 0 => b z
  | i+1 => g (atTime z i)

structure Model (p : X → P) (S : P → Nat → Prop) : Prop where
  first : ∀ z, p (b z) = z
  fresh : ∀ z x, b z ≠ g x
  constant : ∀ z i, S z i → ∀ j, p (atTime g b z j) = z
  link : ∀ z i, S z i → g (atTime g b z i) = g (atTime g b z (i+1))
  project : ∀ s t, g s = g t → p s = p t
  touch : ∀ s t, g s = g t → s = t ∨
    ∃ i j, S (p s) i ∧ i ≤ j ∧ s = atTime g b (p s) j

variable {g b} {p : X → P} {S : P → Nat → Prop}

theorem inBasin (h : Model g b p S) (z w : P) (a : ∃ k, S w k) (i j : Nat)
    (e : atTime g b z i = atTime g b w j) : z = w := by
  obtain ⟨k,a⟩ := a
  induction i generalizing j with
  | zero =>
    have v := congrArg p e
    rw [atTime,h.first,h.constant w k a] at v
    exact v
  | succ i ih =>
    cases j with
    | zero => exact (h.fresh w _ e.symm).elim
    | succ j =>
      rw [atTime,atTime] at e
      rcases h.touch _ _ e with u | ⟨k',l,a',_,eq⟩
      · exact ih j u
      have t := h.project _ _ e
      rw [h.constant w k a] at t
      rw [t] at eq
      exact ih l eq

theorem meeting (h : Model g b p S) (z w : P) (i j : Nat)
    (e : atTime g b z i = atTime g b w j) : z = w ∧ (i = j ∨ ∃ k, S z k) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero =>
      have v := congrArg p e
      rw [atTime,atTime,h.first,h.first] at v
      exact ⟨v,.inl rfl⟩
    | succ j => exact (h.fresh z _ e).elim
  | succ i ih =>
    cases j with
    | zero => exact (h.fresh w _ e.symm).elim
    | succ j =>
      rw [atTime,atTime] at e
      rcases h.touch _ _ e with u | ⟨k',l,a',_,eq⟩
      · obtain ⟨rfl,v⟩ := ih j u
        exact ⟨rfl,v.imp (congrArg Nat.succ) id⟩
      have r := inBasin h _ _ ⟨k',a'⟩ _ _ eq
      have t := inBasin h w _ ⟨k',a'⟩ (j+1) (l+1) (e.symm.trans (congrArg g eq))
      exact ⟨r.trans t.symm,.inr ⟨k',r.symm ▸ a'⟩⟩

theorem stable {z : P} (n : Nat)
    (e : atTime g b z n = atTime g b z (n+1))
    {m : Nat} (k : n ≤ m) : atTime g b z n = atTime g b z m := by
  induction k with
  | refl => rfl
  | step _ ih => exact e.trans (congrArg g ih)

theorem deadline (h : Model g b p S) (z : P) (n : Nat) :
    atTime g b z n = atTime g b z (n+1) ↔ ∃ i, S z i ∧ i < n := by
  constructor
  · induction n with
    | zero => intro e; exact (h.fresh z _ e).elim
    | succ n ih =>
      intro e
      rcases h.touch _ _ e with u | ⟨i,j,a,d,eq⟩
      · obtain ⟨i,a,v⟩ := ih u
        exact ⟨i,a,Nat.lt_succ_of_lt v⟩
      have r := inBasin h _ _ ⟨i,a⟩ _ _ eq
      rw [← r] at a eq
      by_cases v : i < n+1
      · exact ⟨i,a,v⟩
      have l : n+1 ≤ j := Nat.le_trans (Nat.le_of_not_lt v) d
      obtain ⟨k,c,w⟩ := ih (eq.trans (stable _ e l).symm)
      exact ⟨k,c,Nat.lt_succ_of_lt w⟩
  · rintro ⟨i,a,u⟩
    have e : atTime g b z (i+1) = atTime g b z (i+2) := h.link z i a
    exact (stable _ e u).symm.trans (stable _ e (Nat.le_succ_of_le u))

#print axioms meeting
#print axioms deadline
end FrontierResearch.Scheduled
'''

root = Path(__file__).resolve().parents[2]
lib = run_path(str(root / "experiments/printed-answers/trace.py"))
app, lam, one, need, redex, walk, I, K, omega, encode, bind = (
    lib[k] for k in
    ("app", "lam", "one", "need", "redex", "walk", "I", "K", "omega", "encode", "bind"))
counts = Counter()


def fire(t, pos=()):
    counts["contractions checked both ways"] += 1
    return one(t, pos)


def spine(t):
    stack = []
    while isinstance(t, tuple) and len(t) == 2:
        stack.append(t[1])
        t = t[0]
    return t, tuple(reversed(stack))


def mask(t, depth=0):
    # Two replacements at each chosen node. Under a binder the second
    # example also passes the innermost bound name to the fresh head.
    yield depth
    yield app(depth + 1, 0, I)
    if isinstance(t, int):
        yield t
    else:
        k = depth + (len(t) == 1)
        yield from product(*(mask(u, k) for u in t))


def holes():
    for t in mask(omega):
        if t == omega:
            need(fire(t) == t, "intact Omega")
            continue
        for _ in range(8):
            h, args = spine(t)
            if isinstance(h, int):
                counts["damaged Omega free heads"] += 1
                break
            need(args, "binder after masking")
            t = fire(t, (0,) * (len(args) - 1))
        else:
            raise AssertionError("no free head")


def update(xs, d, style):
    if style == 0:
        return (I,) * len(xs)
    if style == 1:
        return xs[1:] + xs[:1]
    if style == 2:
        return tuple(app(x, d) for x in xs)
    return tuple(bind(("r",), app(d, "r", x)) for x in xs)


def half(names, entries):
    return encode(bind((*names, "d"), app(omega, app("d", *entries, "d"))))


def supplies(k):
    names = tuple(f"t{i}" for i in range(k))
    labels = (I, K, omega)
    for style in range(4):
        b = half(names, update(names, "d", style))
        for xs in product(labels, repeat=k):
            t = app(b, *xs, b)
            for i in range(k + 1):
                h, args = spine(t)
                need(len(args) == k+1-i and args[-1] == b, "lost last operand")
                for _ in args:
                    need(isinstance(h, tuple) and len(h) == 1, "missing binder")
                    h = h[0]
                need(h[0] == omega, "wrong residual body")
                need(redex(t) == (i == k), "early ready")
                if i == k:
                    need(t[0] == half((), update(xs, "d", style)), "actual left binder")
                t = fire(t, (0,) * (k-i))
                counts[f"arity {k} supplies and openings"] += 1
            ys = tuple(encode(y) for y in update(xs, b, style))
            need(t == app(omega, app(b, *ys, b)), "wrong next state")


def head(t, pos=()):
    h, args = spine(t)
    need(not isinstance(h, int) and args, "no weak head step")
    return fire(t, pos+(0,)*(len(args)-1))


def literal():
    # Weak head reduction can keep returning to the damaged spelling.
    d = encode(bind(("x",), app("x", app(I, "x"))))
    t = app(d, d)
    need(fire(fire(t, (0, 0, 1)), (1, 0, 1)) == omega, "internal join")
    for _ in range(81):
        need(t != omega, "unexpected literal stop")
        t = head(t)
        counts["prefix steps without literal Omega"] += 1
    p = encode(bind(("d", "t"), app(omega, app("d", "d", "t"))))
    for label in (I, K, omega):
        u = app(p, p, app(omega, label))
        need(head(head(u)) == app(omega, u), "outside control")
        counts["outside unfoldings"] += 1


def timing():
    # Actual state delays by a shift register, then one code using a
    # unary update on the Church tuple. No implementation of A149 needed.
    for n in range(1, 8):
        names = tuple(f"u{i}" for i in range(n))

        def pair(xs):
            return bind(("s",), app("s", *xs))

        g = encode(bind(("t",), app("t", bind(names, pair((*names[1:], I))))))
        b = half(("t",), (app(g, "t"),))
        xs = (omega,) * n
        value = encode(pair(xs))
        for j in range(n+1):
            t = app(b, value, b)
            t = head(head(t))
            need(t == app(omega, app(b, app(g, value), b)), "unary code")
            u = app(g, value)
            for _ in range(n+2):
                u = head(u)
            xs = (*xs[1:], I)
            need(u == encode(pair(xs)), "bad register")
            need((value == u) == (j == n), "timing control")
            counts["register states"] += 1
            value = u


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        need(len(sys.argv) == 1, "usage: trace.py [--stdin]")
        holes()
        literal()
        timing()
        for k in range(6):
            supplies(k)
        print(json.dumps(counts, sort_keys=True, indent=2))
