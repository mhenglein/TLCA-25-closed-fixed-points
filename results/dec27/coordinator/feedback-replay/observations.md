# Recorded observations

Historical outputs for coordinator/feedback-replay. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## BridgeRead.log

````text
'Access.generic' depends on axioms: [propext, Quot.sound]
'Access.Dark.dropFresh' depends on axioms: [propext, Quot.sound]
'Access.Still.dark' depends on axioms: [propext, Quot.sound]
'Access.demandAux' depends on axioms: [propext, Classical.choice, Quot.sound]
'Access.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidMarker.Alias.aliasZero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidMarker.Clock.rate' depends on axioms: [propext, Quot.sound]
'PaidMarker.Clock.shifted' depends on axioms: [propext, Quot.sound]
'PaidMarker.Clock.lower' depends on axioms: [propext, Quot.sound]
'PaidMarker.Clock.upper' depends on axioms: [propext, Quot.sound]
'PaidMarker.Embed.need' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidMarker.Embed.enter' depends on axioms: [propext, Quot.sound]
'PaidMarker.Row.Real.first' depends on axioms: [propext, Quot.sound]
'PaidMarker.Row.avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidMarker.Row.floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidMarker.Row.reach' depends on axioms: [propext, Quot.sound]
'PaidMarker.Row.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierResearch.Feedback.Setup.escape' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierResearch.Feedback.Setup.anchor' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidMarker.Test.standard' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidMarker.Test.permissive' depends on axioms: [propext, Classical.choice, Quot.sound]
"4.33.1"
def FrontierResearch.OpenLabels.Wait.Zero : Closed → Prop :=
fun x => ∀ (b : T (Option Empty)), ¬Red x b.lam
def FrontierResearch.Fixed : Closed → Closed → Prop :=
fun F X => Beta (app F X) X
def FrontierResearch.Infinite : Closed → Prop :=
fun F => ∃ u, (∀ (i : Nat), Fixed F (u i)) ∧ ∀ (i j : Nat), Beta (u i) (u j) → i = j
def FrontierResearch.Feedback.Many : Closed → Closed → Prop :=
fun q Y =>
  ∀ (l : List Closed),
    ∃ t,
      (∀ (i : Nat), OpenLabels.Wait.Zero (t i)) ∧
        (∀ (i : Nat) (a : Closed), a ∈ l → ¬hit q Y a (t i)) ∧
          ∀ (i j : Nat), Beta (app q (app Y (t i))) (app q (app Y (t j))) → i = j
structure FrontierResearch.Feedback.Setup (G F q Z : Closed) : Prop
number of parameters: 4
fields:
  FrontierResearch.Feedback.Setup.diag : ∀ (x : Closed), Beta (app G x) ((app F (app q x)).app x)
  FrontierResearch.Feedback.Setup.rows : ∀ (t c : Closed), Fixed (app F c) ((app Z t).app c)
constructor:
  FrontierResearch.Feedback.Setup.mk {G F q Z : Closed}
    (diag : ∀ (x : Closed), Beta (app G x) ((app F (app q x)).app x))
    (rows : ∀ (t c : Closed), Fixed (app F c) ((app Z t).app c)) : Setup G F q Z
structure PaidMarker.Embed (s : PaidMarker.Clock) : Type 1
number of parameters: 1
fields:
  PaidMarker.Embed.omega : Closed
  PaidMarker.Embed.quiet : PaidMarker.Zero self.omega
  PaidMarker.Embed.wrap : Closed → Closed
  PaidMarker.Embed.k0 : Closed
  PaidMarker.Embed.K : Closed
  PaidMarker.Embed.short : s.Short
  PaidMarker.Embed.nf : Factor.normal s.Bc = true
  PaidMarker.Embed.Q : Closed
  PaidMarker.Embed.links : Closed → Closed
  PaidMarker.Embed.family : PaidMarker.O
  PaidMarker.Embed.atI : sub (plug ident) self.family = s.S 0
  PaidMarker.Embed.deliver : PaidMarker.Path s.bill 0 self.K (self.wrap (PaidMarker.pk (self.links ident) self.k0))
  PaidMarker.Embed.openH : PaidMarker.Path s.bill 0 (app s.head s.P) (((app self.omega self.K).app self.Q).app s.P)
  PaidMarker.Embed.project : ∀ {i : Nat} {a b : Closed},
      PaidMarker.Meet s.bill i (self.wrap a) (self.wrap b) → PaidMarker.Meet s.bill i a b ∨ Beta a ident
  PaidMarker.Embed.read : ∀ {i : Nat} {a b : Closed},
      PaidMarker.Meet s.bill i (self.links a) (self.links b) →
        PaidMarker.Meet s.bill i a b ∨
          PaidMarker.Meet s.bill i a ident ∨
            ∃ t, PaidMarker.Meet s.bill i a (PaidMarker.pk t (sub (plug t) self.family))
  PaidMarker.Embed.entry : PaidMarker.Meet s.bill 0 (self.links (PaidMarker.pk ident (s.S 0))) (self.links ident)
  PaidMarker.Embed.lift : ∀ {i : Nat} {a b : T Empty},
      PaidMarker.Meet s.bill i a b →
        PaidMarker.Meet s.bill i (self.wrap (PaidMarker.pk a self.k0)) (self.wrap (PaidMarker.pk b self.k0))
constructor:
  PaidMarker.Embed.mk {s : PaidMarker.Clock} (omega : Closed) (quiet : PaidMarker.Zero omega) (wrap : Closed → Closed)
    (k0 K : Closed) (short : s.Short) (nf : Factor.normal s.Bc = true) (Q : Closed) (links : Closed → Closed)
    (family : PaidMarker.O) (atI : sub (plug ident) family = s.S 0)
    (deliver : PaidMarker.Path s.bill 0 K (wrap (PaidMarker.pk (links ident) k0)))
    (openH : PaidMarker.Path s.bill 0 (app s.head s.P) (((app omega K).app Q).app s.P))
    (project :
      ∀ {i : Nat} {a b : Closed},
        PaidMarker.Meet s.bill i (wrap a) (wrap b) → PaidMarker.Meet s.bill i a b ∨ Beta a ident)
    (read :
      ∀ {i : Nat} {a b : Closed},
        PaidMarker.Meet s.bill i (links a) (links b) →
          PaidMarker.Meet s.bill i a b ∨
            PaidMarker.Meet s.bill i a ident ∨ ∃ t, PaidMarker.Meet s.bill i a (PaidMarker.pk t (sub (plug t) family)))
    (entry : PaidMarker.Meet s.bill 0 (links (PaidMarker.pk ident (s.S 0))) (links ident))
    (lift :
      ∀ {i : Nat} {a b : T Empty},
        PaidMarker.Meet s.bill i a b →
          PaidMarker.Meet s.bill i (wrap (PaidMarker.pk a k0)) (wrap (PaidMarker.pk b k0))) :
    PaidMarker.Embed s
structure PaidMarker.Row.Real {s : PaidMarker.Clock} (r : PaidMarker.Row s) : Prop
number of parameters: 2
fields:
  PaidMarker.Row.Real.step : ∀ {x : Closed},
      r.stock x → ∃ d y i, r.stock y ∧ i ≤ r.bound ∧ PaidMarker.Meet s.bill i x (r.F d y)
  PaidMarker.Row.Real.unfold : ∀ (e j : Nat),
      PaidMarker.Path s.bill 0 (r.z e j) (r.field r.c (r.z e (j + e)) (r.w.Tm j))
  PaidMarker.Row.Real.lift : ∀ {i : Nat} {d : Closed} {x y : T Empty},
      PaidMarker.Meet s.bill i x y → PaidMarker.Meet s.bill i (r.F d x) (r.F d y)
  PaidMarker.Row.Real.literal : ∀ (x : T Empty), Beta (app r.f x) (r.F r.c x)
constructor:
  PaidMarker.Row.Real.mk {s : PaidMarker.Clock} {r : PaidMarker.Row s}
    (step : ∀ {x : Closed}, r.stock x → ∃ d y i, r.stock y ∧ i ≤ r.bound ∧ PaidMarker.Meet s.bill i x (r.F d y))
    (unfold : ∀ (e j : Nat), PaidMarker.Path s.bill 0 (r.z e j) (r.field r.c (r.z e (j + e)) (r.w.Tm j)))
    (lift :
      ∀ {i : Nat} {d : Closed} {x y : T Empty},
        PaidMarker.Meet s.bill i x y → PaidMarker.Meet s.bill i (r.F d x) (r.F d y))
    (literal : ∀ (x : T Empty), Beta (app r.f x) (r.F r.c x)) : r.Real
structure PaidMarker.Test.Standard {s : PaidMarker.Clock} (r : PaidMarker.Row s) (q Z slow : Closed) (e : Nat) : Type 1
number of parameters: 6
fields:
  PaidMarker.Test.Standard.user : Closed
  PaidMarker.Test.Standard.defaultAt : Closed → Closed
  PaidMarker.Test.Standard.pass : ∀ (x : Closed),
      Beta (app q x) r.c ↔
        Beta self.user s.P ∧ Beta x s.P ∨ Beta x (self.defaultAt r.c) ∨ Beta x (self.defaultAt (app q x))
  PaidMarker.Test.Standard.low : r.stock s.P
  PaidMarker.Test.Standard.usual : ∀ (c : T Empty), Beta c r.c → r.stock (self.defaultAt c)
  PaidMarker.Test.Standard.off : ∀ (c : Closed), ¬Beta c r.c → Beta ((app Z slow).app c) (self.defaultAt c)
  PaidMarker.Test.Standard.high : Beta ((app Z ident).app r.c) (r.z e 0)
  PaidMarker.Test.Standard.speed : r.bound < e
constructor:
  PaidMarker.Test.Standard.mk {s : PaidMarker.Clock} {r : PaidMarker.Row s} {q Z slow : Closed} {e : Nat}
    (user : Closed) (defaultAt : Closed → Closed)
    (pass :
      ∀ (x : Closed),
        Beta (app q x) r.c ↔ Beta user s.P ∧ Beta x s.P ∨ Beta x (defaultAt r.c) ∨ Beta x (defaultAt (app q x)))
    (low : r.stock s.P) (usual : ∀ (c : T Empty), Beta c r.c → r.stock (defaultAt c))
    (off : ∀ (c : Closed), ¬Beta c r.c → Beta ((app Z slow).app c) (defaultAt c))
    (high : Beta ((app Z ident).app r.c) (r.z e 0)) (speed : r.bound < e) : PaidMarker.Test.Standard r q Z slow e
@PaidMarker.Alias.aliasZero : ∀ {B : Closed},
  Factor.normal B = true →
    ¬UniformViews.Spine.Shows (app B B) → ∀ {X : Closed}, Beta X ident → PaidMarker.Path { op := B, arg := B } 0 X ident
@PaidMarker.Embed.need : ∀ {i j : Nat} {s : PaidMarker.Clock} {w : PaidMarker.Embed s},
  PaidMarker.Meet s.bill i (w.Tm j) s.P → j ≤ i
@PaidMarker.Embed.enter : ∀ {s : PaidMarker.Clock} (w : PaidMarker.Embed s), PaidMarker.Meet s.bill 0 (w.Tm 0) s.P
@PaidMarker.Row.avoid : ∀ {j : Nat} {x : Closed} {s : PaidMarker.Clock} {r : PaidMarker.Row s} {e : Nat},
  r.Real → r.bound < e → Beta (r.z e j) x → r.stock x → False
@ZeroReturn.Search.zeroMiss : ∀ {P : Closed → Prop}, ZeroReturn.Search.Avoid P → ∃ x, OpenLabels.Wait.Zero x ∧ ¬P x
@Setup.all : ∀ {q G F Z : Closed}, Setup G F q Z → ∀ (t : Closed), Fixed G ((loop Z q).app t)
@Setup.escape : ∀ {q G F Z K slow fast : Closed},
  Setup G F q Z →
    (∀ (x : Closed), Beta x ((app Z slow).app (app q x)) → Beta (app q x) K) →
      ¬Beta (app q ((app Z fast).app K)) K → Many q (loop Z q) ∧ Infinite G
@Setup.anchor : ∀ {q G F Z : Closed},
  Setup G F q Z → ¬Infinite G → ∃ x, Fixed G x ∧ ∀ (t : Closed), Beta x ((app Z t).app (app q x))
@PaidMarker.Test.standard : ∀ {s : PaidMarker.Clock} {r : PaidMarker.Row s} {e : Nat} {G F q Z slow : Closed},
  Setup G F q Z → r.Real → ∀ (test : PaidMarker.Test.Standard r q Z slow e), Many q (loop Z q) ∧ Infinite G
@PaidMarker.Test.permissive : ∀ {s : PaidMarker.Clock} {r : PaidMarker.Row s} {e : Nat} {G F q Z slow : Closed},
  Setup G F q Z →
    r.Real →
      r.bound < e →
        Beta ((app Z ident).app r.c) (r.z e 0) →
          (∀ (x : T Empty), Beta x ((app Z slow).app (app q x)) → Beta (app q x) r.c) →
            (∀ (x : T Empty), Beta (app q x) r.c → ∃ y, r.stock y ∧ Beta x y) → Many q (loop Z q) ∧ Infinite G
'FrontierResearch.Feedback.Setup.all' depends on axioms: [propext, Quot.sound]
@auditExtra : ∀ {s : Clock} {r : Row s} {e : Nat} {G F q Z slow u : Closed} (b : Closed → Closed),
  Setup G F q Z →
    r.Real →
      r.bound < e →
        Beta (Z ⬝ ident ⬝ r.c) (r.z e 0) →
          r.stock s.P →
            (∀ (c : T Empty), Beta c r.c → r.stock (b c)) →
              (∃ t, r.stock t ∧ Beta (Z ⬝ slow ⬝ r.c) t) →
                (∀ (x : T Empty),
                    Beta (q ⬝ x) r.c ↔
                      Beta u s.P ∧ Beta x s.P ∨ Beta x (b r.c) ∨ Beta x (b (q ⬝ x)) ∨ Beta x (Z ⬝ slow ⬝ (q ⬝ x))) →
                  Many q (loop Z q) ∧ Infinite G
'PaidMarker.Test.auditExtra' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-2"></a>
## controls.log

````text
5 closed tags including 2 identity spellings under different scopes and Omega
2 simultaneous stream substitutions and 35 direct five/three link joins
30 closed feedback loops and 180 exact driver openings
Finite templates only. No test of the simultaneous numeric program indices.
````
