# Recorded observations

Historical outputs for coordinator/target-replay. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## CutRead.log

````text
'PaidMarker.Last.forbid' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidMarker.Last.finish' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidMarker.Last.varEnd' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidMarker.Last.lambdaEnd' depends on axioms: [propext, Quot.sound]
'PaidMarker.Last.replay' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidMarker.Last.computed' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidMarker.Last.stored' depends on axioms: [propext, Classical.choice, Quot.sound]
"4.33.1"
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
def PaidMarker.Safe : {A : Type} → Mark → T A → T A → Prop :=
fun {A} k m n => ∀ (s : A → Closed), Beta (sub s m) k.op → Beta (sub s n) k.arg → False
inductive PaidMarker.Path : {A : Type} → Mark → Nat → T A → T A → Prop
number of parameters: 2
constructors:
PaidMarker.Path.done : ∀ {A : Type} {k : Mark} {m : T A}, Path k 0 m m
PaidMarker.Path.zero : ∀ {A : Type} {k : Mark} {i : Nat} {m n p : T A}, Free k m n → Path k i n p → Path k i m p
PaidMarker.Path.pay : ∀ {A : Type} {k : Mark} {i : Nat} {m n p : T A}, Par m n → Path k i n p → Path k (i + 1) m p
inductive PaidMarker.Last.Clip : {A : Type} → Nat → T A → T A → Prop
number of parameters: 1
constructors:
PaidMarker.Last.Clip.endAt : ∀ {A : Type} {a : T (Option A)} {x : T A}, Clip 1 (a.lam.app x) (sub (plug x) a)
PaidMarker.Last.Clip.before : ∀ {A : Type} {i : Nat} {m n p : T A}, WeakHead.Head m n → Clip i n p → Clip (i + 1) m p
def PaidMarker.Last.Finish : {A : Type} → Mark → T A → T A → Prop :=
fun {A} k m n => ∃ x, Path k 0 m x ∧ Par x n
def PaidMarker.Last.Far : {A : Type} → Clock → T A → Prop :=
fun {A} s m => ∀ (σ : A → Closed), ¬Beta (sub σ m) s.P
def PaidMarker.Last.cap : Clock → {A : Type} → T A → Nat :=
fun s {A} x => T.brecOn x (@cap._f s)
inductive PaidMarker.Last.Route : Clock → {A C : Type} → (A → C) → T A → T C → Nat → Prop
number of parameters: 1
constructors:
PaidMarker.Last.Route.here : ∀ {s : Clock} {A C : Type} (ρ : A → C) (t : T A) (w : T C), Route s ρ t w (cap s t)
PaidMarker.Last.Route.left : ∀ {s : Clock} {A C : Type} {ρ : A → C} {x y : T A} {w : T C} {i : Nat},
  Route s ρ x w i → Route s ρ (x.app y) (w.app (ren ρ y)) (fee s (x.app y) + i)
PaidMarker.Last.Route.right : ∀ {s : Clock} {A C : Type} {ρ : A → C} {x y : T A} {w : T C} {i : Nat},
  Route s ρ y w i → Route s ρ (x.app y) ((ren ρ x).app w) (fee s (x.app y) + i)
PaidMarker.Last.Route.lam : ∀ {s : Clock} {A C : Type} {ρ : A → C} {b : T (Option A)} {w : T (Option C)} {i : Nat},
  Route s (Option.map ρ) b w i → Route s ρ b.lam w.lam i
@WeakHead.factor : ∀ {A : Type} {m n : T A}, Red m n → ∃ t, WeakHead.Path m t ∧ WeakHead.Below t n
@UniformViews.Expose.pull : ∀ {A B : Type} {m : T A} {s : A → T B} {u : T B},
  WeakHead.Head (sub s m) u → (∃ x k, UniformViews.Spine.Stack (var x) k m) ∨ ∃ p, WeakHead.Head m p ∧ sub s p = u
@forbid : ∀ {A : Type} {v : T A} {a : T (Option A)} {s : Clock} {j : Nat} {σ : A → Closed} {w : T (Option A)},
  Beta (sub σ a.lam) s.Bc →
    Beta (sub σ v) s.Bc →
      Red a w → ∀ {l : Option A}, UniformViews.Spine.Stack (var l) j w → Can (sub (plug v) w) → False
@beforeWhole : ∀ {A : Type} {v x : T A} {a : T (Option A)} {s : Clock} {i : Nat} {σ : A → Closed},
  Beta (sub σ a.lam) s.Bc → Beta (sub σ v) s.Bc → Clip i (sub (plug v) a) x → ∃ p, Clip i a p ∧ sub (plug v) p = x
@finish : ∀ {A : Type} {m n : T A} {i : Nat} (s : Clock), Clip i m n → Finish s.bill m n
@varEnd : ∀ {A : Type} {m : T A} {s : Clock},
  Factor.normal s.Bc = true → ∀ {l : A}, Red m (var l) → Path s.bill 0 m (var l)
@atApp : ∀ {A : Type} {m x y : T A},
  Red m (x.app y) → ∀ (s : Clock), ∃ a b, Path s.bill (fee s (x.app y)) m (a.app b) ∧ Red a x ∧ Red b y
@sync : ∀ {A : Type} {m n x y : T A} {k : Mark} {i : Nat}, Path k i m n → Path k i x y → Path k i (m.app x) (n.app y)
@replay : ∀ {A : Type} {m n : T A} {s : Clock}, Factor.normal s.Bc = true → Red m n → Path s.bill (cap s n) m n
@computed : ∀ {A : Type} {m n : T A} {s : Clock}, Factor.normal s.Bc = true → Red m n → Path s.bill (appDepth n) m n
@focus : ∀ {A C : Type} {m t : T A} {s : Clock} {i : Nat} {ρ : A → C} {θ : C → T A} {w : T C},
  Factor.normal s.Bc = true →
    Route s ρ t w i → (∀ (j : A), θ (ρ j) = var j) → sub θ w = t → Red m t → ∃ z, Path s.bill i m (sub θ z) ∧ Red z w
@stored : ∀ {s : Clock} {i : Nat} {w : T (Option Empty)} {X Tgt : Closed},
  Factor.normal s.Bc = true →
    Route s some Tgt w i →
      sub (plug s.P) w = Tgt →
        Red X Tgt →
          ∃ z, Path s.bill i X (sub (plug s.P) z) ∧ Red z w ∧ ∀ (a : Closed), Red (sub (plug a) z) (sub (plug a) w)
'PaidMarker.Last.focus' depends on axioms: [propext, Classical.choice, Quot.sound]
siblingCheck : ∀ (s : Clock) (n : Nat),
  Red (pk s.P s.P) (pk s.P (s.spine n)) ∧ ∀ (i : Nat), Path s.bill i (pk s.P s.P) (pk s.P (s.spine n)) → n ≤ i
'PaidMarker.Last.siblingCheck' depends on axioms: [propext, Quot.sound]
````

<a id="out-2"></a>
## clip_check.log

````text
32 lengths, all literal last-whole endpoints agree
63 finite five/three exteriors, arbitrary marker depth is proved separately
32/32 exact clips reached (I B) B at lengths 2n-1
32/32 extra inner identity contractions rejected against clip endpoint
````

<a id="out-3"></a>
## controls.log

````text
32 lengths, all literal last-whole endpoints agree
63 finite five/three exteriors, arbitrary marker depth is proved separately
````
