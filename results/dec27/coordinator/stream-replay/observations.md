# Recorded observations

Historical outputs for coordinator/stream-replay. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## StreamRead.log

````text
'PaidMarker.Clock.rate' depends on axioms: [propext, Quot.sound]
'PaidMarker.Clock.shifted' depends on axioms: [propext, Quot.sound]
'PaidMarker.Clock.lower' depends on axioms: [propext, Quot.sound]
'PaidMarker.Clock.upper' depends on axioms: [propext, Quot.sound]
'PaidMarker.Embed.need' depends on axioms: [propext, Quot.sound]
'PaidMarker.Row.Real.first' depends on axioms: [propext, Quot.sound]
'PaidMarker.Row.avoid' depends on axioms: [propext, Quot.sound]
'PaidMarker.Row.floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidMarker.Row.reach' depends on axioms: [propext, Quot.sound]
'PaidMarker.Row.count' depends on axioms: [propext, Classical.choice, Quot.sound]
"4.33.1"
def PaidMarker.Safe : {A : Type} → Mark → T A → T A → Prop :=
fun {A} k m n => ∀ (s : A → Closed), Beta (sub s m) k.op → Beta (sub s n) k.arg → False
inductive PaidMarker.Path : {A : Type} → Mark → Nat → T A → T A → Prop
number of parameters: 2
constructors:
PaidMarker.Path.done : ∀ {A : Type} {k : Mark} {m : T A}, Path k 0 m m
PaidMarker.Path.zero : ∀ {A : Type} {k : Mark} {i : Nat} {m n p : T A}, Free k m n → Path k i n p → Path k i m p
PaidMarker.Path.pay : ∀ {A : Type} {k : Mark} {i : Nat} {m n p : T A}, Par m n → Path k i n p → Path k (i + 1) m p
def PaidMarker.Meet : {A : Type} → Mark → Nat → T A → T A → Prop :=
fun {A} k i m n => ∃ q, Path k i m q ∧ Red n q
structure PaidMarker.Clock : Type 1
number of parameters: 0
fields:
  PaidMarker.Clock.body : O
  PaidMarker.Clock.head : Closed
  PaidMarker.Clock.rigid : Rigid self.body
  PaidMarker.Clock.unroll : sub (plug (lam self.body)) self.body = app self.head ((lam self.body).app (lam self.body))
  PaidMarker.Clock.zero : ∀ (b : T (Option Empty)), ¬Red self.head b.lam
constructor:
  PaidMarker.Clock.mk (body : O) (head : Closed) (rigid : Rigid body)
    (unroll : sub (plug (lam body)) body = app head ((lam body).app (lam body)))
    (zero : ∀ (b : T (Option Empty)), ¬Red head b.lam) : Clock
def PaidMarker.Clock.Short : Clock → Prop :=
fun s => ∀ (w : T (Option (Option Empty))), s.body ≠ w.lam
structure PaidMarker.Embed (s : Clock) : Type 1
number of parameters: 1
fields:
  PaidMarker.Embed.omega : Closed
  PaidMarker.Embed.quiet : Zero self.omega
  PaidMarker.Embed.wrap : Closed → Closed
  PaidMarker.Embed.k0 : Closed
  PaidMarker.Embed.K : Closed
  PaidMarker.Embed.short : s.Short
  PaidMarker.Embed.Q : Closed
  PaidMarker.Embed.deliver : Path s.bill 0 self.K (self.wrap (pk (s.S 0) self.k0))
  PaidMarker.Embed.openH : Path s.bill 0 (app s.head s.P) (((app self.omega self.K).app self.Q).app s.P)
  PaidMarker.Embed.project : ∀ {i : Nat} {a b : Closed},
      Meet s.bill i (self.wrap a) (self.wrap b) → Meet s.bill i a b ∨ Beta a ident
constructor:
  PaidMarker.Embed.mk {s : Clock} (omega : Closed) (quiet : Zero omega) (wrap : Closed → Closed) (k0 K : Closed)
    (short : s.Short) (Q : Closed) (deliver : Path s.bill 0 K (wrap (pk (s.S 0) k0)))
    (openH : Path s.bill 0 (app s.head s.P) (((app omega K).app Q).app s.P))
    (project : ∀ {i : Nat} {a b : Closed}, Meet s.bill i (wrap a) (wrap b) → Meet s.bill i a b ∨ Beta a ident) : Embed s
structure PaidMarker.Row (s : Clock) : Type 1
number of parameters: 1
fields:
  PaidMarker.Row.w : Embed s
  PaidMarker.Row.c : Closed
  PaidMarker.Row.list : Closed → Closed
  PaidMarker.Row.stock : Closed → Prop
  PaidMarker.Row.bound : Nat
  PaidMarker.Row.raw : Closed → Prop
  PaidMarker.Row.read : ∀ {i : Nat} {a b : Closed},
      Meet s.bill i (self.list a) (self.list b) → Meet s.bill i a b ∨ ∃ e, self.raw e ∧ Meet s.bill i a e
  PaidMarker.Row.give : ∀ {e : Closed},
      self.raw e → Path s.bill 0 e ident ∨ ∃ d y, Path s.bill 0 e (pk d y) ∧ (Beta self.c d → self.stock y)
  PaidMarker.Row.driver : Nat → O
  PaidMarker.Row.f : Closed
constructor:
  PaidMarker.Row.mk {s : Clock} (w : Embed s) (c : Closed) (list : Closed → Closed) (stock : Closed → Prop)
    (bound : Nat) (raw : Closed → Prop)
    (read :
      ∀ {i : Nat} {a b : Closed}, Meet s.bill i (list a) (list b) → Meet s.bill i a b ∨ ∃ e, raw e ∧ Meet s.bill i a e)
    (give : ∀ {e : Closed}, raw e → Path s.bill 0 e ident ∨ ∃ d y, Path s.bill 0 e (pk d y) ∧ (Beta c d → stock y))
    (driver : Nat → O) (f : Closed) : Row s
structure PaidMarker.Row.Real {s : Clock} (r : Row s) : Prop
number of parameters: 2
fields:
  PaidMarker.Row.Real.step : ∀ {x : Closed}, r.stock x → ∃ d y i, r.stock y ∧ i ≤ r.bound ∧ Meet s.bill i x (r.F d y)
  PaidMarker.Row.Real.unfold : ∀ (e j : Nat), Path s.bill 0 (r.z e j) (r.field r.c (r.z e (j + e)) (r.w.Tm j))
  PaidMarker.Row.Real.lift : ∀ {i : Nat} {d : Closed} {x y : T Empty},
      Meet s.bill i x y → Meet s.bill i (r.F d x) (r.F d y)
  PaidMarker.Row.Real.literal : ∀ (x : T Empty), Beta (app r.f x) (r.F r.c x)
constructor:
  PaidMarker.Row.Real.mk {s : Clock} {r : Row s}
    (step : ∀ {x : Closed}, r.stock x → ∃ d y i, r.stock y ∧ i ≤ r.bound ∧ Meet s.bill i x (r.F d y))
    (unfold : ∀ (e j : Nat), Path s.bill 0 (r.z e j) (r.field r.c (r.z e (j + e)) (r.w.Tm j)))
    (lift : ∀ {i : Nat} {d : Closed} {x y : T Empty}, Meet s.bill i x y → Meet s.bill i (r.F d x) (r.F d y))
    (literal : ∀ (x : T Empty), Beta (app r.f x) (r.F r.c x)) : r.Real
def FrontierResearch.Infinite : Closed → Prop :=
fun F => ∃ u, (∀ (i : Nat), Fixed F (u i)) ∧ ∀ (i j : Nat), Beta (u i) (u j) → i = j
@Clock.openW : ∀ {s : Clock}, s.Short → ∀ (x : Closed), Path s.bill 0 (s.W x) (pk x (s.W (app s.head x)))
@Clock.lower : ∀ {i j : Nat} {s : Clock}, s.Short → Meet s.bill i (s.S j) (s.S 0) → j ≤ i
@Clock.upper : ∀ {s : Clock}, s.Short → ∀ (n : Nat), Meet s.bill n (s.S n) (s.S 0)
@Clock.openRight : ∀ {i : Nat} {x y : Closed} {s : Clock},
  Zero x → Meet s.bill i (app x y) s.P → Meet s.bill i (app x y) (app s.head s.P)
@Embed.need : ∀ {i j : Nat} {s : Clock} {w : Embed s}, Meet s.bill i (w.Tm j) s.P → j ≤ i
@Row.Real.first : ∀ {s : Clock} {r : Row s}, r.Real → ∀ (e : Nat), Meet s.bill e (r.z e 0) (r.F r.c (r.z e 0))
@Row.expose : ∀ {i j : Nat} {d x : Closed} {s : Clock} {r : Row s} {e : Nat},
  r.Real →
    Meet s.bill i (r.z e j) (r.F d x) →
      j ≤ i ∧ (Meet s.bill i (r.z e (j + e)) x ∨ ∃ t, r.stock t ∧ Meet s.bill i (r.z e (j + e)) t)
@Row.readN : ∀ {i j : Nat} {d x : Closed} {s : Clock} {r : Row s} {e l : Nat},
  r.Real → r.bound < e → Meet s.bill i (r.z e j) (r.iter d l x) → (l = 0 ∨ j ≤ i) ∧ Meet s.bill i (r.z e (j + l * e)) x
@Row.avoid : ∀ {j : Nat} {x : Closed} {s : Clock} {r : Row s} {e : Nat},
  r.Real → r.bound < e → Beta (r.z e j) x → r.stock x → False
@Row.floor : ∀ {i j : Nat} {d x : Closed} {s : Clock} {r : Row s} {e l : Nat},
  r.Real → r.bound < e → Beta (r.z e j) x → Meet s.bill i x (r.iter d l x) → l * e ≤ i
@Row.reach : ∀ {s : Clock} {r : Row s}, r.Real → ∀ (e l : Nat), Meet s.bill (l * e) (r.z e 0) (r.iter r.c l (r.z e 0))
@Row.reflect : ∀ {s : Clock} {r : Row s} {e l : Nat},
  r.Real → r.bound < e → r.bound < l → Beta (r.z e 0) (r.z l 0) → e = l
@Row.count : ∀ {s : Clock} {r : Row s}, r.Real → Infinite r.f
'PaidMarker.Row.expose' depends on axioms: [propext, Quot.sound]
'PaidMarker.Row.reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
@shiftedControl : ∀ {s : Clock} {r : Row s},
  r.Real →
    ∀ (e : Nat),
      Beta (r.z e (e + 1)) (r.z e 0) ∧ ∀ (i : Nat), Meet s.bill i (r.z e (e + 1)) (r.F r.c (r.z e (e + 1))) → e < i
'PaidMarker.shiftedControl' depends on axioms: [propext, Quot.sound]
````

<a id="out-2"></a>
## direct.log

````text
18 coordinate checks and direct joins, shifts 0..17
88 two-supply driver checks, each also with a simultaneous marker opening
32832 extremal lengths tested for e > M
````
