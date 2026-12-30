# Recorded observations

Historical outputs for coordinator/key-command-review. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## Factor.log

````text
'PaidMarker.Restricted.factor' depends on axioms: [propext, Quot.sound]
'PaidMarker.Restricted.Inner.arg' does not depend on any axioms
'PaidMarker.Restricted.Inner.binder' does not depend on any axioms
"4.33.1"
@factor : ∀ {A : Type} {k : Mark} {m n : FrontierResearch.T A} {i : Nat},
  Path k i m n → ∃ t, FrontierResearch.WeakHead.Path m t ∧ Inner k i t n
@Inner.arg : ∀ {A : Type} {k : Mark} {m n p : FrontierResearch.T A} {i : Nat},
  Inner k i (m.app p) n → ∃ a b, n = a.app b ∧ Inner k i m a ∧ Path k i p b
@Inner.binder : ∀ {A : Type} {k : Mark} {n : FrontierResearch.T A} {i : Nat} {u : FrontierResearch.T (Option A)},
  Inner k i u.lam n → ∃ a, n = a.lam ∧ Path k i u a
@Meet.right : ∀ {A : Type} {k : Mark} {m n p : FrontierResearch.T A} {i : Nat},
  Meet k i m n → Path k 0 n p → Meet k i m p
@Meet.triangle : ∀ {A : Type} {k : Mark} {m n p : FrontierResearch.T A} {i j : Nat},
  Meet k i m n → Meet k j n p → Meet k (i + j) m p
def PaidMarker.Safe : {A : Type} → Mark → FrontierResearch.T A → FrontierResearch.T A → Prop :=
fun {A} k m n =>
  ∀ (s : A → FrontierResearch.Closed),
    FrontierResearch.Beta (FrontierResearch.sub s m) k.op →
      FrontierResearch.Beta (FrontierResearch.sub s n) k.arg → False
````

<a id="out-2"></a>
## Locks.log

````text
'PaidMarker.paid' depends on axioms: [propext, Quot.sound]
'PaidMarker.Row.avoid' depends on axioms: [propext, Quot.sound]
'PaidMarker.Row.count' depends on axioms: [propext, Quot.sound]
'PaidMarker.Row.price' depends on axioms: [propext, Quot.sound]
'PaidMarker.Row.attain' does not depend on any axioms
"4.33.1"
structure PaidMarker.Gate (k : Mark) : Type 1
number of parameters: 1
fields:
  PaidMarker.Gate.S : O
  PaidMarker.Gate.rigid : FrontierResearch.Rigid self.S
  PaidMarker.Gate.L : FrontierResearch.Closed → O
  PaidMarker.Gate.after : FrontierResearch.Closed → O
  PaidMarker.Gate.pending : ∀ {t : FrontierResearch.Closed} {c : FrontierResearch.T (Option Empty)},
      FrontierResearch.Red (self.L t) c → c ≠ z
  PaidMarker.Gate.tag : ∀ {t u : FrontierResearch.Closed} {c : FrontierResearch.T (Option Empty)},
      FrontierResearch.Red (self.L t) c → FrontierResearch.Red (self.L u) c → FrontierResearch.Beta t u
  PaidMarker.Gate.issue : ∀ {t : FrontierResearch.Closed} {b a : FrontierResearch.T (Option (Option Empty))},
      FrontierResearch.Red (self.L t) b.lam →
        FrontierResearch.Par b a →
          ¬Safe k b.lam self.S ∧
            ∃ v y,
              FrontierResearch.Beta t v ∧
                FrontierResearch.sub (FrontierResearch.plug self.S) a = out y ∧ Path k 0 y (self.after v)
constructor:
  PaidMarker.Gate.mk {k : Mark} (S : O) (rigid : FrontierResearch.Rigid S) (L after : FrontierResearch.Closed → O)
    (pending :
      ∀ {t : FrontierResearch.Closed} {c : FrontierResearch.T (Option Empty)}, FrontierResearch.Red (L t) c → c ≠ z)
    (tag :
      ∀ {t u : FrontierResearch.Closed} {c : FrontierResearch.T (Option Empty)},
        FrontierResearch.Red (L t) c → FrontierResearch.Red (L u) c → FrontierResearch.Beta t u)
    (issue :
      ∀ {t : FrontierResearch.Closed} {b a : FrontierResearch.T (Option (Option Empty))},
        FrontierResearch.Red (L t) b.lam →
          FrontierResearch.Par b a →
            ¬Safe k b.lam S ∧
              ∃ v y,
                FrontierResearch.Beta t v ∧
                  FrontierResearch.sub (FrontierResearch.plug S) a = out y ∧ Path k 0 y (after v)) :
    Gate k
structure PaidMarker.Row (b : FrontierResearch.Closed) : Type 1
number of parameters: 1
fields:
  PaidMarker.Row.key : FrontierResearch.Closed
  PaidMarker.Row.gate : Gate { op := b, arg := b }
  PaidMarker.Row.exactArg : self.gate.S = FrontierResearch.ren some b
  PaidMarker.Row.build : FrontierResearch.Closed → O → FrontierResearch.Closed
  PaidMarker.Row.finish : ∀ (t : FrontierResearch.Closed),
      self.gate.after t = FrontierResearch.ren some (pk self.key (self.build self.key (self.gate.src t)))
  PaidMarker.Row.raw : FrontierResearch.Closed → Prop
  PaidMarker.Row.read : ∀ {i : Nat} {a : O} {c d : FrontierResearch.Closed} {w : O},
      Meet { op := b, arg := b } i (self.build c a) (self.build d w) →
        Meet { op := b, arg := b } i a w ∨
          ∃ e, self.raw e ∧ Meet { op := b, arg := b } i a (out (FrontierResearch.ren some e))
  PaidMarker.Row.stock : FrontierResearch.Closed → Prop
  PaidMarker.Row.delivers : ∀ {e : FrontierResearch.Closed},
      self.raw e →
        Path { op := b, arg := b } 0 e FrontierResearch.ident ∨
          ∃ d x, Path { op := b, arg := b } 0 e (pk d x) ∧ (FrontierResearch.Beta self.key d → self.stock x)
  PaidMarker.Row.f : FrontierResearch.Closed
  PaidMarker.Row.actual : ∀ (x : FrontierResearch.T Empty),
      FrontierResearch.Beta (FrontierResearch.T.app self.f x)
        (self.build self.key (out (FrontierResearch.ren some (pk self.key x))))
constructor:
  PaidMarker.Row.mk {b : FrontierResearch.Closed} (key : FrontierResearch.Closed) (gate : Gate { op := b, arg := b })
    (exactArg : gate.S = FrontierResearch.ren some b) (build : FrontierResearch.Closed → O → FrontierResearch.Closed)
    (finish :
      ∀ (t : FrontierResearch.Closed), gate.after t = FrontierResearch.ren some (pk key (build key (gate.src t))))
    (raw : FrontierResearch.Closed → Prop)
    (read :
      ∀ {i : Nat} {a : O} {c d : FrontierResearch.Closed} {w : O},
        Meet { op := b, arg := b } i (build c a) (build d w) →
          Meet { op := b, arg := b } i a w ∨
            ∃ e, raw e ∧ Meet { op := b, arg := b } i a (out (FrontierResearch.ren some e)))
    (stock : FrontierResearch.Closed → Prop)
    (delivers :
      ∀ {e : FrontierResearch.Closed},
        raw e →
          Path { op := b, arg := b } 0 e FrontierResearch.ident ∨
            ∃ d x, Path { op := b, arg := b } 0 e (pk d x) ∧ (FrontierResearch.Beta key d → stock x))
    (f : FrontierResearch.Closed)
    (actual :
      ∀ (x : FrontierResearch.T Empty),
        FrontierResearch.Beta (FrontierResearch.T.app f x) (build key (out (FrontierResearch.ren some (pk key x))))) :
    Row b
structure PaidMarker.Row.Rules {b : FrontierResearch.Closed} (s : Row b) : Prop
number of parameters: 2
fields:
  PaidMarker.Row.Rules.push : ∀ {x : FrontierResearch.Closed},
      s.stock x → ∃ d y, s.stock y ∧ Meet { op := b, arg := b } 0 x (s.F d y)
  PaidMarker.Row.Rules.openZ : ∀ (t : FrontierResearch.Closed), Path { op := b, arg := b } 1 (s.Z t) (s.F s.key (s.Z t))
  PaidMarker.Row.Rules.lift : ∀ {i : Nat} {c : FrontierResearch.Closed} {x y : FrontierResearch.T Empty},
      Path { op := b, arg := b } i x y → Path { op := b, arg := b } i (s.F c x) (s.F c y)
constructor:
  PaidMarker.Row.Rules.mk {b : FrontierResearch.Closed} {s : Row b}
    (push : ∀ {x : FrontierResearch.Closed}, s.stock x → ∃ d y, s.stock y ∧ Meet { op := b, arg := b } 0 x (s.F d y))
    (openZ : ∀ (t : FrontierResearch.Closed), Path { op := b, arg := b } 1 (s.Z t) (s.F s.key (s.Z t)))
    (lift :
      ∀ {i : Nat} {c : FrontierResearch.Closed} {x y : FrontierResearch.T Empty},
        Path { op := b, arg := b } i x y → Path { op := b, arg := b } i (s.F c x) (s.F c y)) :
    s.Rules
def FrontierResearch.Infinite : FrontierResearch.Closed → Prop :=
fun F => ∃ u, (∀ (i : Nat), FrontierResearch.Fixed F (u i)) ∧ ∀ (i j : Nat), FrontierResearch.Beta (u i) (u j) → i = j
@paid : ∀ {b p : FrontierResearch.Closed} {c : O},
  FrontierResearch.Beta ((FrontierResearch.ren some p).app c).lam b →
    ∀ (u : FrontierResearch.T (Option (Option Empty))),
      ¬Safe { op := b, arg := b } (ready c u) (FrontierResearch.ren some b)
@Gate.sync : ∀ {k : Mark} {i : Nat} (G : Gate k) {t u : FrontierResearch.Closed},
  Meet k i (G.src t) (G.src u) →
    FrontierResearch.Beta t u ∨
      ∃ v w j, FrontierResearch.Beta t v ∧ FrontierResearch.Beta u w ∧ j < i ∧ Meet k j (G.after v) (G.after w)
@Gate.advance : ∀ {k : Mark} {i : Nat} (G : Gate k) {t : FrontierResearch.Closed} {y : O},
  Meet k i (G.src t) (out y) → ∃ v j, FrontierResearch.Beta t v ∧ j < i ∧ Meet k j (G.after v) y
@Row.reflect : ∀ {b t u : FrontierResearch.Closed} {s : Row b},
  s.Rules → FrontierResearch.Beta (s.Z t) (s.Z u) → FrontierResearch.Beta t u
@Row.avoid : ∀ {b x t : FrontierResearch.Closed} {s : Row b},
  s.Rules → s.stock x → FrontierResearch.Beta (s.Z t) x → False
@Row.count : ∀ {b : FrontierResearch.Closed} {s : Row b}, s.Rules → FrontierResearch.Infinite s.f
@Row.price : ∀ {i j : Nat} {b x t : FrontierResearch.Closed} {s : Row b},
  s.Rules → FrontierResearch.Beta (s.Z t) x → Meet { op := b, arg := b } i x (s.iterate j x) → j ≤ i
@Row.attain : ∀ {b : FrontierResearch.Closed} {s : Row b},
  s.Rules → ∀ (j : Nat) (t : FrontierResearch.Closed), Path { op := b, arg := b } j (s.Z t) (s.iterate j (s.Z t))
'PaidMarker.Row.reflect' depends on axioms: [propext, Quot.sound]
'PaidMarker.Gate.sync' depends on axioms: [propext, Quot.sound]
'PaidMarker.Gate.advance' depends on axioms: [propext, Quot.sound]
````

<a id="out-3"></a>
## cases.log

````text
B tag 2 pending 4 ready 1 specialization 14
B tag 4 pending 4 ready 1 specialization 14
B unreduced 8 ready 2
pair tag 2 pending 4 ready 1 specialization 27
pair tag 4 pending 4 ready 1 specialization 27
pair unreduced 8 ready 2
opened tag 2 pending 4 ready 1 specialization 5
opened tag 4 pending 4 ready 1 specialization 5
opened unreduced 8 ready 2
All finite-control specializations and literal recoveries passed.
````
