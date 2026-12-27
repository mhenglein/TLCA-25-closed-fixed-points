# Recorded observations

Historical outputs for coordinator/no-delay-tags. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## Replay.log

````text
'Ordinary.high' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ordinary.Stage.before' depends on axioms: [propext, Quot.sound]
'Ordinary.Stage.Table.move' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ordinary.Stage.Table.avoids' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ordinary.Tags.reflectPositive' depends on axioms: [propext, Classical.choice, Quot.sound]
"4.33.1"
structure Ordinary.Tags.Headed (b : Ordinary.Stage) : Prop
number of parameters: 1
fields:
  Ordinary.Tags.Headed.start : ∀ (c v : Closed) (n : Nat),
      ∃ p l,
        b.state c v n = p.app v ∧
          WeakHead.Path p l.lam ∧
            sub (plug v) l = ((app b.quiet c).app (b.list c (b.state c v (n + 1)))).app (b.signal n)
constructor:
  Ordinary.Tags.Headed.mk {b : Ordinary.Stage}
    (start :
      ∀ (c v : Closed) (n : Nat),
        ∃ p l,
          b.state c v n = p.app v ∧
            WeakHead.Path p l.lam ∧
              sub (plug v) l = ((app b.quiet c).app (b.list c (b.state c v (n + 1)))).app (b.signal n)) :
    Ordinary.Tags.Headed b
structure Ordinary.Tags.Reading (S : Ordinary.Stage) : Type 1
number of parameters: 1
fields:
  Ordinary.Tags.Reading.raw : Closed → Prop
  Ordinary.Tags.Reading.read : ∀ {c x y : Closed} {t : T Empty},
      Red (S.list c x) t →
        Red (S.list c y) t →
          (∃ h, Ordinary.Tags.vol h ≤ Ordinary.Tags.vol t ∧ Red x h ∧ Red y h) ∨ ∃ e, self.raw e ∧ Beta x e
constructor:
  Ordinary.Tags.Reading.mk {S : Ordinary.Stage} (raw : Closed → Prop)
    (read :
      ∀ {c x y : Closed} {t : T Empty},
        Red (S.list c x) t →
          Red (S.list c y) t →
            (∃ h, Ordinary.Tags.vol h ≤ Ordinary.Tags.vol t ∧ Red x h ∧ Red y h) ∨ ∃ e, raw e ∧ Beta x e) :
    Ordinary.Tags.Reading S
structure Ordinary.Tags.Good {S : Ordinary.Stage} (w : S.Table) (r : Ordinary.Tags.Reading S) : Prop
number of parameters: 3
fields:
  Ordinary.Tags.Good.after : ∀ {n : Nat} {t : Closed}, 1 < n → r.raw t → w.ok n t
constructor:
  Ordinary.Tags.Good.mk {S : Ordinary.Stage} {w : S.Table} {r : Ordinary.Tags.Reading S}
    (after : ∀ {n : Nat} {t : Closed}, 1 < n → r.raw t → w.ok n t) : Ordinary.Tags.Good w r
@WeakHead.factor : ∀ {A : Type} {m n : T A}, Red m n → ∃ t, WeakHead.Path m t ∧ WeakHead.Below t n
@Ordinary.Tags.peel : ∀ {x y t : Closed} {l : T (Option Empty)},
  WeakHead.Path x l.lam → Red (app x y) t → (∃ o p, t = o.app p ∧ ¬Ordinary.Zero o ∧ Red y p) ∨ Red (sub (plug y) l) t
@Ordinary.Tags.openTag : ∀ {n : Nat} {v t : Closed} {b : Ordinary.Stage},
  Ordinary.Tags.Headed b → ∀ {c : Closed}, Red (b.state c v n) t → Ordinary.Tags.Out b c v n t
@Ordinary.Tags.reflectPositive : ∀ {n : Nat} {x y : Closed} {S : Ordinary.Stage} {c : Closed} {w : S.Table}
  {seeds : Nat → Nat → List Ordinary.Item} {r : Ordinary.Tags.Reading S},
  w.Ready seeds →
    Ordinary.Tags.Good w r → Ordinary.Tags.Headed S → 0 < n → Beta (S.state c x n) (S.state c y n) → Beta x y
Ordinary.Stage.before : ∀ (b : Ordinary.Stage) (c v : Closed) (n : Nat),
  Beta (b.state c v n) (b.field c (b.state c v (n + 1)))
@pairOnly : ∀ {F : Closed → Closed} {j b x y : Closed},
  Prints F j →
    (∀ {u v : T Empty}, Beta u v → Beta (F u) (F v)) →
      Beta (F j) b → Beta (F x) (F y) → ¬Beta x y → Beta x b ∧ Beta y j ∨ Beta x j ∧ Beta y b
@reflectZero : ∀ {j x y : Closed} {S : Ordinary.Stage} {c : Closed},
  Prints (S.field c) j →
    (∀ (t : Closed), ¬Beta (S.state c t 1) (S.field c (S.state c t 1))) →
      (∀ (u v : Closed), Beta (S.state c u 1) (S.state c v 1) → Beta u v) →
        Beta (S.state c x 0) (S.state c y 0) → Beta x y
'TagReview.pairOnly' does not depend on any axioms
'TagReview.reflectZero' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-2"></a>
## adverse.log

````text
PASS: identical last operands at mixed stops, six pending cases including binder work
1 exceptional input(s), ordered nonfixed collisions []
2 exceptional input(s), ordered nonfixed collisions [(1, 2), (2, 1)]
````

<a id="out-3"></a>
## controls.log

````text
2366 stack endpoints, 30 partially open list checks, 160 driver controls
````
