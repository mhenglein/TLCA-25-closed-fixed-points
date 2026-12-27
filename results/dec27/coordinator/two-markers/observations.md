# Recorded observations

Historical outputs for coordinator/two-markers. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## Price-0.log

````text
<stdin>:46:2: error: Type mismatch
  constApply (ren some P) ?m.39
has type
  Beta ((const (ren some P)).app ?m.39) (ren some P)
but is expected to have type
  Beta ((ren some (const P)).app (sub (up r) b)) (ren some P)
<stdin>:49:9: error: Only parameters appearing in the declaration header may have their binders kinds be overridden

Hint: If this is not intended to be an override, use a binder with a type: for example, `(x : _)`
<stdin>:56:24: error(lean.unknownIdentifier): Unknown identifier `Free`

Note: It is not possible to treat `Free` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:63:25: error(lean.unknownIdentifier): Unknown identifier `Free`

Note: It is not possible to treat `Free` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:63:51: error(lean.unknownIdentifier): Unknown identifier `Free`

Note: It is not possible to treat `Free` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:72:41: error(lean.unknownIdentifier): Unknown identifier `Free`

Note: It is not possible to treat `Free` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:73:9: error(lean.unknownIdentifier): Unknown identifier `Free`

Note: It is not possible to treat `Free` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:75:17: error: Application type mismatch: The argument
  x
has type
  ?m.17
but is expected to have type
  ?m.3
in the application
  h x
<stdin>:77:24: error(lean.unknownIdentifier): Unknown identifier `Free`

Note: It is not possible to treat `Free` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:77:63: error(lean.unknownIdentifier): Unknown identifier `Free`

Note: It is not possible to treat `Free` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:78:4: error(lean.unknownIdentifier): Unknown identifier `Free`

Note: It is not possible to treat `Free` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:87:48: error(lean.unknownIdentifier): Unknown identifier `Free`

Note: It is not possible to treat `Free` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:87:65: error(lean.unknownIdentifier): Unknown identifier `Free`

Note: It is not possible to treat `Free` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:88:4: error(lean.unknownIdentifier): Unknown identifier `Free`

Note: It is not possible to treat `Free` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:90:8: error: No goals to be solved
<stdin>:95:23: error(lean.unknownIdentifier): Unknown identifier `Free`

Note: It is not possible to treat `Free` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:95:66: error(lean.unknownIdentifier): Unknown identifier `Free`

Note: It is not possible to treat `Free` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:130:24: error(lean.unknownIdentifier): Unknown identifier `Free`

Note: It is not possible to treat `Free` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:130:67: error(lean.unknownIdentifier): Unknown identifier `Free`

Note: It is not possible to treat `Free` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:134:11: error: Tactic `rcases` failed: `x✝ : Prop` is not an inductive datatype
<stdin>:139:10: error: Only parameters appearing in the declaration header may have their binders kinds be overridden

Hint: If this is not intended to be an override, use a binder with a type: for example, `(x : _)`
<stdin>:143:22: error(lean.unknownIdentifier): Unknown identifier `Path`

Note: It is not possible to treat `Path` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:149:22: error(lean.unknownIdentifier): Unknown identifier `Path`

Note: It is not possible to treat `Path` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:149:41: error(lean.unknownIdentifier): Unknown identifier `Path`

Note: It is not possible to treat `Path` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:149:57: error(lean.unknownIdentifier): Unknown identifier `Path`

Note: It is not possible to treat `Path` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:155:28: error(lean.unknownIdentifier): Unknown identifier `Path`

Note: It is not possible to treat `Path` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:156:9: error(lean.unknownIdentifier): Unknown identifier `Path`

Note: It is not possible to treat `Path` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:168:50: error(lean.unknownIdentifier): Unknown identifier `Path`
<stdin>:170:8: error: declaration uses `sorry`
<stdin>:176:16: error(lean.unknownIdentifier): Unknown identifier `Path`
<stdin>:176:29: error: unsolved goals
A : Type
k : Mark
m n : T A
h : Beta m n
t : T A
a : Red m t
b : Red n t
w✝ : ?m.28
s : sorry
⊢ ∃ i, Meet k i m n
<stdin>:174:55: error: unsolved goals
A : Type
k : Mark
m n : T A
h : Beta m n
t : T A
a : Red m t
b : Red n t
⊢ ∃ i, Meet k i m n
<stdin>:188:9: error: Tactic `rcases` failed: `x✝ : ?m.20` is not an inductive datatype
<stdin>:195:9: error: Tactic `rcases` failed: `x✝ : ?m.39` is not an inductive datatype
<stdin>:198:43: error(lean.unknownIdentifier): Unknown identifier `Path`

Note: It is not possible to treat `Path` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
'PaidMarker.toll' depends on axioms: [sorryAx]
'PaidMarker.Meet.triangle' depends on axioms: [sorryAx]
````

<a id="out-2"></a>
## Price-1.log

````text
'PaidMarker.toll' depends on axioms: [propext, Quot.sound]
'PaidMarker.Meet.triangle' depends on axioms: [propext, Quot.sound]
````

<a id="out-3"></a>
## Price-2.log

````text
'PaidMarker.Gate.sync' depends on axioms: [propext, Quot.sound]
'PaidMarker.toll' depends on axioms: [propext, Quot.sound]
'PaidMarker.Meet.triangle' depends on axioms: [propext, Quot.sound]
````

<a id="out-4"></a>
## Price-3.log

````text
'PaidMarker.Gate.sync' depends on axioms: [propext, Quot.sound]
'PaidMarker.Setup.count' depends on axioms: [propext, Quot.sound]
'PaidMarker.Setup.price' depends on axioms: [propext, Quot.sound]
'PaidMarker.Setup.attain' does not depend on any axioms
'PaidMarker.toll' depends on axioms: [propext, Quot.sound]
'PaidMarker.Meet.triangle' depends on axioms: [propext, Quot.sound]
````

<a id="out-5"></a>
## pending-0.log

````text
g K_nodes pending non_head_early ready restarted
Traceback (most recent call last):
  File "swarm/C0/two-markers/pending.py", line 225, in <module>
    check(n)
  File "swarm/C0/two-markers/pending.py", line 212, in check
    wv=heads(wv,9)
       ^^^^^^^^^^^
  File "swarm/C0/two-markers/pending.py", line 107, in heads
    for _ in range(n):x=step(x,{head(x)})
                                ^^^^^^^
  File "swarm/C0/two-markers/pending.py", line 69, in head
    assert nodes[u][0]=='@'
           ^^^^^^^^^^^^^^^^
AssertionError
````

<a id="out-6"></a>
## pending-1.log

````text
g K_nodes pending non_head_early ready restarted
1 2341 38 20 12 12
2 2480 76 40 24 24
3 2619 114 60 36 36
5 2897 190 100 60 60
8 3314 304 160 96 96
13 4009 494 260 156 156
21 5121 798 420 252 252
34 6928 1292 680 408 408
PASS
````

<a id="out-7"></a>
## pending-rerun.log

````text
theorem CommandsCheck.pending : ∀ {A : Type} {m : T A} {v : A} {spine u u' : T (Option A)},
  Path m ((var (some v)).app spine).lam →
    Red m u.lam →
      Par u u' →
        ∀ (P : Closed), Beta (sub (fun x => const P) u.lam) (const P) ∧ ∃ b, u' = (var (some v)).app b ∧ Red spine b :=
fun {A} {m} {v} {spine u u'} h d r P =>
  have f := expose h d;
  ⟨Exists.casesOn (rigidArg f) fun b h =>
      And.casesOn h fun left right =>
        Eq.ndrec (motive := fun {u} =>
          Red m u.lam → Par u u' → Red ((var (some v)).app spine) u → Beta (sub (fun x => const P) u.lam) (const P))
          (fun d r f =>
            id
              (Eq.mpr
                (id
                  (congrArg (fun _a => Beta ((ren some _a).app (sub (up fun x => _a) b)).lam (ren some P).lam)
                    (const.eq_1 P)))
                (Eq.mpr
                  (id
                    (congrArg (fun _a => Beta (_a.app (sub (up fun x => (ren some P).lam) b)).lam (ren some P).lam)
                      (ren.eq_3 some (ren some P))))
                  (Eq.mpr
                    (id
                      (congrArg
                        (fun _a => Beta (_a.lam.app (sub (up fun x => (ren some P).lam) b)).lam (ren some P).lam)
                        (renRen P some (Option.map some))))
                    (have e := rfl;
                    Eq.mpr
                      (id
                        (congrArg
                          (fun _a =>
                            Beta ((ren _a P).lam.app (sub (up fun x => (ren some P).lam) b)).lam (ren some P).lam)
                          e))
                      (Eq.mpr
                        (id
                          (congrArg
                            (fun _a => Beta (_a.lam.app (sub (up fun x => (ren some P).lam) b)).lam (ren some P).lam)
                            (Eq.symm (renRen P some some))))
                        (Beta.lam (constApply (ren some P) (sub (up fun x => (ren some P).lam) b)))))))))
          (Eq.symm left) d r f,
    rigidArg (Red.trans f (Red.step r Red.refl))⟩
'CommandsCheck.pending' depends on axioms: [propext, Quot.sound]
````

<a id="out-8"></a>
## price-rerun.log

````text
'PaidMarker.Gate.sync' depends on axioms: [propext, Quot.sound]
'PaidMarker.Setup.count' depends on axioms: [propext, Quot.sound]
'PaidMarker.Setup.price' depends on axioms: [propext, Quot.sound]
'PaidMarker.Setup.attain' does not depend on any axioms
'PaidMarker.toll' depends on axioms: [propext, Quot.sound]
'PaidMarker.Meet.triangle' depends on axioms: [propext, Quot.sound]
````

<a id="out-9"></a>
## py-rerun.log

````text
g K_nodes pending non_head_early ready restarted
1 2341 38 20 12 12
2 2480 76 40 24 24
3 2619 114 60 36 36
5 2897 190 100 60 60
8 3314 304 160 96 96
13 4009 494 260 156 156
21 5121 798 420 252 252
34 6928 1292 680 408 408
PASS
````
