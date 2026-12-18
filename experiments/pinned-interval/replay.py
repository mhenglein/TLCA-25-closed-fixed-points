"""Small controls for notes/pinned-interval.md. Use --stdin for the mask question."""
from itertools import count, combinations_with_replacement
from pathlib import Path
import runpy
import sys

if __name__ == "__main__" and sys.argv[1:] == ["--stdin"]:
    print("""import FrontierResearch.Directed.Budget
open FrontierResearch
namespace PinnedInterval
set_option autoImplicit false
-- Wild means that a mark covers this entire subterm.
inductive S : Type → Type 1 where
 | wild {A : Type} : S A
 | var {A : Type} : A → S A
 | app {A : Type} : S A → S A → S A
 | lam {A : Type} : S (Option A) → S A

variable {A B : Type}

def rename {A B : Type} (f : A → B) : S A → S B
 | .wild => .wild
 | .var i => .var (f i)
 | .app u v => .app (rename f u) (rename f v)
 | .lam u => .lam (rename (Option.map f) u)

def next (f : A → S B) : Option A → S (Option B)
 | none => .var none
 | some i => rename some (f i)

def subst {A B : Type} (f : A → S B) : S A → S B
 | .wild => .wild
 | .var i => f i
 | .app u v => .app (subst f u) (subst f v)
 | .lam u => .lam (subst (next f) u)

inductive Agrees : {A : Type} → S A → T A → Prop where
 | wild {A : Type} (t : T A) : Agrees .wild t
 | var {A : Type} (i : A) : Agrees (.var i) (.var i)
 | app {A : Type} {p q : S A} {t u : T A} :
     Agrees p t → Agrees q u → Agrees (.app p q) (.app t u)
 | lam {A : Type} {p : S (Option A)} {t : T (Option A)} :
     Agrees p t → Agrees (.lam p) (.lam t)

theorem transport {s : S A} {m : T A} (h : Agrees s m) (f : A → B) :
    Agrees (rename f s) (ren f m) := by
  induction h generalizing B with
  | wild => exact .wild _
  | var => exact .var _
  | app _ _ l r => exact .app (l f) (r f)
  | lam _ k => exact .lam (k _)

theorem substitution {p : S A} {m : T A} (h : Agrees p m)
    {f : A → S B} {g : A → T B} (r : ∀ i, Agrees (f i) (g i)) :
    Agrees (subst f p) (sub g m) := by
  induction h generalizing B with
  | wild => exact .wild _
  | var i => exact r i
  | app _ _ l k => exact .app (l r) (k r)
  | lam _ k =>
    apply Agrees.lam
    apply k
    rintro (_ | i)
    · exact .var _
    · exact transport (r i) some

def hide (b : Bool) (s : S A) := if b then S.wild else s

def put (q : S A) : Option A → S A
 | none => q
 | some i => .var i

theorem replay (a b : Bool) (p : S (Option A)) (q : S A) (t : T A)
    (h : Agrees (hide a (.app (hide b (.lam p)) q)) t) :
    ∃ u, Par t u ∧ Agrees (hide (a || b) (subst (put (hide b q)) p)) u := by
  cases a
  · cases b
    · change Agrees (.app (.lam p) q) t at h
      cases h with
      | app l r =>
        cases l with
        | lam k =>
          refine ⟨_, .root (.refl _) (.refl _), ?_⟩
          apply substitution k
          rintro (_ | i)
          · exact r
          · exact .var _
    · exact ⟨_, .refl _, .wild _⟩
  · exact ⟨_, .refl _, .wild _⟩

inductive Change : {A : Type} → S A → S A → Prop where
 | wild {A : Type} : Change (A := A) .wild .wild
 | left {A : Type} {p q r : S A} : Change p q → Change (.app p r) (.app q r)
 | right {A : Type} {p q r : S A} : Change p q → Change (.app r p) (.app r q)
 | under {A : Type} {p q : S (Option A)} : Change p q → Change (.lam p) (.lam q)
 | root {A : Type} (a b : Bool) (p : S (Option A)) (q : S A) :
     Change (hide a (.app (hide b (.lam p)) q))
       (hide (a || b) (subst (put (hide b q)) p))

theorem simulate {p q : S A} (r : Change p q) {t : T A} (h : Agrees p t) :
    ∃ u, Par t u ∧ Agrees q u := by
  induction r with
  | wild => exact ⟨_, .refl _, h⟩
  | root a b p q => exact replay a b p q _ h
  | left _ ih =>
    cases h with
    | app l k =>
      obtain ⟨u,e,m⟩ := ih l
      exact ⟨_, .app e (.refl _), .app m k⟩
  | right _ ih =>
    cases h with
    | app l k =>
      obtain ⟨u,e,m⟩ := ih k
      exact ⟨_, .app (.refl _) e, .app l m⟩
  | under _ ih =>
    cases h with
    | lam l =>
      obtain ⟨u,e,m⟩ := ih l
      exact ⟨_, .lam e, .lam m⟩

#print axioms replay
#print axioms simulate
open FrontierResearch.Directed.Budget

-- Distinct tag classes correspond to the two sets L and R of allowed
-- triples. A new triple need not repeat the original individual spellings.
theorem noCollision {A : Type} (L R : T A → Prop) (F C : T A → T A)
    {h b k : Nat} (large : b+k < h)
    (stripDelay : ∀ i p q, L p → R q → Compare i p q →
      ∃ j u v, j+h ≤ i+b ∧ L u ∧ R v ∧ Compare j (F u) (F v))
    (charge : ∀ j u v, Compare j (F u) (F v) → Compare (j+k) (C u) (C v))
    (expose : ∀ j u v, L u → R v → Compare j (C u) (C v) → Compare j u v)
    {p q : T A} (l : L p) (r : R q) : ¬Beta p q := by
  intro e
  obtain ⟨i,w⟩ := compareIff.mp e
  clear e
  induction i using Nat.strongRecOn generalizing p q with
  | ind i ih =>
    obtain ⟨j,u,v,d,x,y,z⟩ := stripDelay i p q l r w
    exact ih (j+k) (by omega) x y (expose _ u v x y (charge _ u v z))

#print axioms noCollision
end PinnedInterval""")
    raise SystemExit

base = Path(__file__).resolve().parents[1]
gate = runpy.run_path(str(base / "pin-interpolation/replay.py"))
app, lam, need, I, O, num, bind, db, headpath, one, walk, redex, normal = (
    gate[k] for k in ("app", "lam", "require", "I", "O", "num", "bind",
                      "compile_term", "headpath", "one", "walk", "redex", "normal"))
mask = runpy.run_path(str(base / "masked-returns/trace.py"))
terms, label, positions, plain, depth, step = (
    mask[k] for k in ("terms", "label", "positions", "plain", "depth", "step"))


def masks():
    # All terms of sizes 1..7 with one possible free variable, each redex,
    # every pair of original positions (even nested and equal positions).
    # Use the older history words and take OR of each source's presence.
    def replace(t, chosen, p=(), d=0):
        if p in chosen:
            return d + chosen.index(p) + 1
        if isinstance(t, int):
            return t
        return tuple(replace(a, chosen, p+(i,), d+(len(t) == 1)) for i, a in enumerate(t))

    def agree(u, v, bits):
        if depth(u[0]).keys() & bits:
            return True
        w = u[1]
        if isinstance(w, int):
            return w == v
        return (isinstance(v, tuple) and len(v) == len(w)
                and all(agree(a, b, bits) for a, b in zip(w, v, strict=True)))

    sources = trials = blocked = 0
    for n in range(1, 8):
        for t in terms(n, 1):
            sources += 1
            w = label(t, count())
            idx = {p: s[0][0] for p, s in positions(w)}
            for p, node in walk(t):
                if not redex(node):
                    continue
                u = step(w, p)
                for q, r in combinations_with_replacement(idx, 2):
                    choice = (q, r)
                    v = replace(t, choice)
                    if any(p[:len(a)] == a or a == p+(0,) for a in choice):
                        blocked += 1
                    else:
                        v = one(v, p)
                    need(agree(u, v, {idx[q], idx[r]}))
                    trials += 1
    print("terms, simulations, blocked", sources, trials, blocked)


def rigid():
    code, half = gate["env"]["code"], gate["env"]["half"]
    q = code(O)
    pin = app(O, O)
    seen = set()
    for i in range(4):
        p = half(q, num(i))
        need(normal(p))
        r = app(p, p)
        t = r
        for n in range(5):
            need(t not in seen)
            seen.add(t)
            need(all(u != pin for _, u in walk(t)))
            # Open the literal last pair, reaching Ω R with both
            # abstraction guards inside the decoder removed.
            path = (1,) * n
            y = r
            for _ in range(8):
                s = headpath(y)
                y = one(y, s)
                t = one(t, path+s)
            need(y == app(q, I, r))
            for s in ((0,), (0, 0), (0, 1)):
                y = one(y, s)
                t = one(t, path+s)
            need(y == app(O, r))
    print("rigid spellings without pin", len(seen))


# Check the five-state supplies before substituting the ten normal generators
# into their recursive positions. These names are local under ten binders.
ds = tuple(s+str(i) for i in range(5) for s in "fg")
ctors = ("tagC", "tagB", "tagE", "tagL")
delta = (app(0, 0),)


def tag(n, *data):
    return bind(ctors, app(ctors[n], *data))


def G(i, k, j):
    return app(ds[2*i+1], *ds, j, "a", k)


def H(i, k, j, x, t):
    return app(ds[2*i], *ds, j, "a", k, x, t)


def J(j, x):
    return bind("a", H(0, num(0), j, app("a", x), G(0, num(0), j)))


def state(j, i):
    return J(j, tag(0, num(i)))


def half(j, guarded=True):
    w = app(j, delta, delta) if guarded else O
    return bind("uh", app(w, J(j, tag(3, "u", "h")), app("h", "u", "h")))


def row(i, k, j):
    b = half(j)

    def X(n):
        return app(j, b, state(j, n), b)

    p = X(2)
    wildcard = app(k, I, I, delta, delta)
    return (tag(1, X(0), p, wildcard), tag(1, X(1), wildcard, p),
            tag(1, wildcard, p, p), tag(2, num(1), p), tag(3, state(j, 2), b))[i], (
            tag(0, num((2, 2, 2, 1, 0)[i])))


def supplies():
    d = (0,) * (len(ds) + 1)
    succ = bind("uv", app("u", app("k", "u", "v")))
    for i in range(5):
        a, b = row(i, "k", "j")
        nxt = (i+1) % 5

        def child(y):
            return H(nxt, succ, "j", y, G(nxt, succ, "j"))

        f = H(i, "k", "j", app("a", a), app(child("y"), "w"))
        g = app(child(app("a", b)), G(i, "k", "j"))
        f = db(bind(ds+tuple("jakyw"), f))
        g = db(bind(ds+tuple("jak"), g))
        need(normal(f) and normal(g))
        k = num(i)
        a, b = row(i, k, I)
        l = app(f, *ds, I, "a", k, app("a", b), G(i, k, I))
        r = H(i, k, I, app("a", a), app(g, *ds, I, "a", k))
        l, r = (db(bind(ds+("a",), t)) for t in (l, r))
        for _ in range(15):
            l = one(l, d+headpath(at(l, d)))
        for _ in range(13):
            r = one(r, d+(1,)+headpath(at(r, d+(1,))))
        need(l == r)
    print("normal generators, joins with formal parameters", len(ds), 5)


def at(t, p):
    for i in p:
        t = t[i]
    return t


def ready():
    # Raw list under formal generators. Verify the precise open slot before
    # and after the state supply. Do not assume λh.Ω J(L(r,A)) (h r h).
    a = half(I, False)
    r = state(I, 2)
    p = (0,) * len(ds)

    def close(t):
        return db(bind(ds, t))

    u = close(app(a, r, a))
    x = bind("h", app(O, J(I, tag(3, r, "h")), app("h", r, "h")))
    v = one(u, p+(0,))
    need(v == close(app(x, a)))
    wrong = bind("h", app(O, J(I, tag(3, r, a)), app("h", r, "h")))
    need(v != close(app(wrong, a)))
    w = one(v, p)
    need(w == close(app(O, J(I, tag(3, r, a)), app(a, r, a))))
    w = one(w, p+(1, 0))
    need(at(w, p+(1,)) == at(v, p))
    print("ready cycle, rejected premature last half", 1, 1)


def delay():
    # F' = λz.Ω z. Q shields the abstractions inside the application.
    q = (app(0, (app(app(1, delta), app(1, delta), 0),)),)
    need(normal(q))
    total = 0
    for h in (1, 2, 5, 16, 31):
        stack = (I,)*(h-1)

        def short(x):
            return lam(2, app(0, I, app(1, *stack, x, 1, 0)))

        def N(x):
            return lam(h, short(x))

        def seed(a, b, c):
            return app(N(a), *stack, b, N(c))

        for x in (I, O, app(O, O), gate["env"]["call"](q, O)):
            a, b, c = x, app(I, x), app(I, app(I, x))
            t = app(seed(a, b, c), q)
            for j in range(h):
                need(t[1] == q and t[0][1] == N(c))
                t = one(t, headpath(t))
            need(t == app(short(a), N(c), q))
            t = one(t, headpath(t))
            need(t == app((app(0, I, app(seed(c, a, c), 0)),), q))
            t = one(t, ())
            u = app(seed(c, a, c), q)
            need(t == app(q, I, u))
            for _ in range(3):
                need(t[1] == u)
                t = one(t, headpath(t))
            for p in ((0, 0), (0, 1)):
                t = one(t, p)
            need(t == app(O, u))
            total += 1
    print("independent tag triples through restart", total)


def ordering():
    # Use flat preorder only in the test, never in the expansion code.
    start = (0, ((1, ((2, ()),)), (3, ())))

    def extend(tree):
        word, kids = tree
        yield (None, ((word, ()),)+kids)
        yield (word, kids+((None, ()),))
        for i, child in enumerate(kids):
            for new in extend(child):
                yield (word, kids[:i]+(new,)+kids[i+1:])

    def flatten(tree):
        yield tree[0]
        for k in tree[1]:
            yield from flatten(k)

    states = {start}
    cases = 0
    for _ in range(5):
        for tree in states:
            for bits in range(16):
                expected = [j for j in range(4) if bits >> j & 1]
                actual = [j for j in flatten(tree) if j is not None and bits >> j & 1]
                need(actual == expected)
                cases += 1
        states = {u for t in states for u in extend(t)}
    print("finite preorder and print filters", cases)


if __name__ == "__main__":
    masks()
    rigid()
    supplies()
    ready()
    delay()
    ordering()
