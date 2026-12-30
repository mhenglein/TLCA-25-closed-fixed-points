# Recorded observations

Historical outputs for hourly/20261227-0728/central. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## carry.log

````text
0 right depths 25 27 actual max use depths [1, 9, 1] body = a single passive frame by the grammar
1 right depths 27 35 actual max use depths [1, 9, 1] body = a single passive frame by the grammar
2 right depths 35 43 actual max use depths [1, 9, 1] body = a single passive frame by the grammar
3 right depths 43 51 actual max use depths [1, 9, 1] body = a single passive frame by the grammar
4 right depths 51 59 actual max use depths [1, 9, 1] body = a single passive frame by the grammar
open shallow control at use 1, projected use 2 gain in raw depth 1
open shallow control at use 1, projected use 4 gain in raw depth 3
open shallow control at use 1, projected use 8 gain in raw depth 7
````

<a id="out-2"></a>
## certified-base.log

````text
'Link.Step.plain' depends on axioms: [propext, Quot.sound]
'Link.Hit.more' depends on axioms: [propext, Quot.sound]
'Link.Step.diamond' depends on axioms: [propext, Quot.sound]
'Link.Path.grid' depends on axioms: [propext, Quot.sound]
'Link.Step.keeps' depends on axioms: [propext, Quot.sound]
'Link.Path.keeps' depends on axioms: [propext, Quot.sound]
'Link.bounded' depends on axioms: [propext, Quot.sound]
'Link.geometry' depends on axioms: [propext, Quot.sound]
'Link.cone' depends on axioms: [propext, Quot.sound]
'Link.Step.keepsR' depends on axioms: [propext, Quot.sound]
'Link.Path.keepsR' depends on axioms: [propext, Quot.sound]
'Link.boundedR' depends on axioms: [propext, Quot.sound]
'Link.geometryR' depends on axioms: [propext, Quot.sound]
'Link.coneR' depends on axioms: [propext, Quot.sound]
'Link.liftStep' depends on axioms: [propext, Quot.sound]
'Link.allReducts' depends on axioms: [propext, Quot.sound]
'Link.openPs' depends on axioms: [propext, Quot.sound]
'Link.openSurvives' depends on axioms: [propext, Quot.sound]
'Link.backward' depends on axioms: [propext, Classical.choice, Quot.sound]
'Link.permanent' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-3"></a>
## certified-grid.log

````text
'Link.Step.plain' depends on axioms: [propext, Quot.sound]
'Link.Hit.more' depends on axioms: [propext, Quot.sound]
'Link.Step.diamond' depends on axioms: [propext, Quot.sound]
'Link.Path.grid' depends on axioms: [propext, Quot.sound]
````

<a id="out-4"></a>
## certified-height.log

````text
'Link.Step.plain' depends on axioms: [propext, Quot.sound]
'Link.Hit.more' depends on axioms: [propext, Quot.sound]
'Link.Step.diamond' depends on axioms: [propext, Quot.sound]
'Link.Path.grid' depends on axioms: [propext, Quot.sound]
'Link.Step.keeps' depends on axioms: [propext, Quot.sound]
'Link.Path.keeps' depends on axioms: [propext, Quot.sound]
'Link.bounded' depends on axioms: [propext, Quot.sound]
'Link.geometry' depends on axioms: [propext, Quot.sound]
'Link.cone' depends on axioms: [propext, Quot.sound]
````

<a id="out-5"></a>
## certified.log

````text
'Link.Step.plain' depends on axioms: [propext, Quot.sound]
'Link.Hit.more' depends on axioms: [propext, Quot.sound]
'Link.Step.diamond' depends on axioms: [propext, Quot.sound]
'Link.Path.grid' depends on axioms: [propext, Quot.sound]
'Link.Step.keeps' depends on axioms: [propext, Quot.sound]
'Link.Path.keeps' depends on axioms: [propext, Quot.sound]
'Link.bounded' depends on axioms: [propext, Quot.sound]
'Link.geometry' depends on axioms: [propext, Quot.sound]
'Link.cone' depends on axioms: [propext, Quot.sound]
'Link.Step.keepsR' depends on axioms: [propext, Quot.sound]
'Link.Path.keepsR' depends on axioms: [propext, Quot.sound]
'Link.boundedR' depends on axioms: [propext, Quot.sound]
'Link.geometryR' depends on axioms: [propext, Quot.sound]
'Link.coneR' depends on axioms: [propext, Quot.sound]
'Link.liftStep' depends on axioms: [propext, Quot.sound]
'Link.allReducts' depends on axioms: [propext, Quot.sound]
'Link.openPs' depends on axioms: [propext, Quot.sound]
'Link.openSurvives' depends on axioms: [propext, Quot.sound]
'Link.backward' depends on axioms: [propext, Classical.choice, Quot.sound]
'Link.permanent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Link.Path.scoreBound' depends on axioms: [propext, Quot.sound]
'Link.reachesScore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Aperture.Mesh.project' depends on axioms: [propext]
'Aperture.Mesh.follow' depends on axioms: [propext]
'Aperture.Mesh.barrier' depends on axioms: [propext]
````

<a id="out-6"></a>
## first-bound.log

````text
'Link.Step.plain' depends on axioms: [propext, Quot.sound]
'Link.Hit.more' depends on axioms: [propext, Quot.sound]
'Link.Step.diamond' depends on axioms: [propext, Quot.sound]
'Link.Path.grid' depends on axioms: [propext, Quot.sound]
<stdin>:464:4: error: Tactic `apply` failed: could not unify the conclusion of `safePs b✝.lam l ?m.40 id d (belowRefl q) d`
  OK k p q (ps ?m.40 id b✝.lam)
with the goal
  OK k p q (ps (give a) id b✝)

Note: The full type of `safePs b✝.lam l ?m.40 id d (belowRefl q) d` is
  (∀ (i : A), OK k q q (?m.40 i)) → OK k p q (ps ?m.40 id b✝.lam)

case fire
A B : Type
m n o : D A B
k : Nat
B✝ : Type
b✝ : D (Option A) B✝
a : D A B✝
p q : B✝ → Nat
d : Below p q
l : OK k q q b✝.lam
r : OK k q q a
⊢ OK k p q (ps (give a) id b✝)
'Link.Step.keeps' depends on axioms: [propext, sorryAx, Quot.sound]
'Link.Path.keeps' depends on axioms: [propext, sorryAx, Quot.sound]
'Link.bounded' depends on axioms: [propext, Quot.sound]
'Link.geometry' depends on axioms: [propext, sorryAx, Quot.sound]
'Link.cone' depends on axioms: [propext, sorryAx, Quot.sound]
````

<a id="out-7"></a>
## first-box.log

````text
<stdin>:17:25: error: Application type mismatch: The argument
  t
has type
  D (Option A) B
but is expected to have type
  D A B
in the application
  drop t
<stdin>:19:34: error: Application type mismatch: The argument
  t
has type
  D A (Option B)
but is expected to have type
  D A B
in the application
  drop t
<stdin>:23:21: error: Application type mismatch: The argument
  Option.map f
has type
  Option A → Option C
but is expected to have type
  A → C
in the application
  rn (Option.map f)
<stdin>:26:43: error: Application type mismatch: The argument
  Option.map g
has type
  Option B → Option E
but is expected to have type
  B → E
in the application
  rn f (Option.map g)
<stdin>:35:21: error: Application type mismatch: The argument
  inc f
has type
  Option A → D (Option C) E
but is expected to have type
  A → D C E
in the application
  ps (inc f)
<stdin>:38:41: error: Application type mismatch: The argument
  wk f
has type
  A → D C (Option E)
but is expected to have type
  A → D C E
in the application
  ps (wk f)
<stdin>:52:4: error: No goals to be solved
<stdin>:56:4: error: No goals to be solved
<stdin>:48:29: error: declaration uses `sorry`
<stdin>:48:29: error: declaration uses `sorry`
<stdin>:48:29: error: declaration uses `sorry`
<stdin>:51:18: error: This simp argument is unused:
  ih

Hint: Omit it from the simp argument list.
  [apply] simp only [rn]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:55:18: error: This simp argument is unused:
  ih

Hint: Omit it from the simp argument list.
  [apply] simp only [rn, List.map_map]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:67:4: error: No goals to be solved
<stdin>:71:4: error: No goals to be solved
<stdin>:63:29: error: declaration uses `sorry`
<stdin>:63:29: error: declaration uses `sorry`
<stdin>:63:29: error: declaration uses `sorry`
<stdin>:63:32: error: declaration uses `sorry`
<stdin>:63:32: error: declaration uses `sorry`
<stdin>:63:32: error: declaration uses `sorry`
<stdin>:66:21: error: This simp argument is unused:
  ih

Hint: Omit it from the simp argument list.
  [apply] simp only [rn, ps]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:70:21: error: This simp argument is unused:
  ih

Hint: Omit it from the simp argument list.
  [apply] simp only [rn, ps, List.map_map]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:82:4: error: No goals to be solved
<stdin>:88:4: error: No goals to be solved
<stdin>:78:29: error: declaration uses `sorry`
<stdin>:78:29: error: declaration uses `sorry`
<stdin>:78:29: error: declaration uses `sorry`
<stdin>:78:32: error: declaration uses `sorry`
<stdin>:78:32: error: declaration uses `sorry`
<stdin>:78:32: error: declaration uses `sorry`
<stdin>:81:21: error: This simp argument is unused:
  ih

Hint: Omit it from the simp argument list.
  [apply] simp only [rn, ps]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:87:21: error: This simp argument is unused:
  ih

Hint: Omit it from the simp argument list.
  [apply] simp only [rn, ps, List.map_map]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:100:4: error: No goals to be solved
<stdin>:106:4: error: No goals to be solved
<stdin>:96:29: error: declaration uses `sorry`
<stdin>:96:29: error: declaration uses `sorry`
<stdin>:96:29: error: declaration uses `sorry`
<stdin>:99:18: error: This simp argument is unused:
  ih

Hint: Omit it from the simp argument list.
  [apply] simp only [ps]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:105:18: error: This simp argument is unused:
  ih

Hint: Omit it from the simp argument list.
  [apply] simp only [ps, List.map_map]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:118:18: error: unsolved goals
case lam
A✝ B✝ A B : Type
a✝ : D (Option A) B
ih : ps var id a✝ = a✝
e : inc var = var
⊢ sorry () = a✝
<stdin>:121:24: error: unsolved goals
case box
A✝ B✝ A B : Type
a✝³ : Nat
a✝² : Bool
a✝¹ : List B
a✝ : D A (Option B)
ih : ps var id a✝ = a✝
e : wk var = var
⊢ box a✝³ a✝² a✝¹ sorry = box a✝³ a✝² a✝¹ a✝
<stdin>:116:24: error: declaration uses `sorry`
<stdin>:116:24: error: declaration uses `sorry`
<stdin>:116:24: error: declaration uses `sorry`
<stdin>:120:13: error: This simp argument is unused:
  e

Hint: Omit it from the simp argument list.
  [apply] simp [ps, ih]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:120:15: error: This simp argument is unused:
  ih

Hint: Omit it from the simp argument list.
  [apply] simp [ps, e]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:123:18: error: This simp argument is unused:
  e

Hint: Omit it from the simp argument list.
  [apply] simp only [ps, oid, ih, List.map_id]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:123:20: error: This simp argument is unused:
  oid

Hint: Omit it from the simp argument list.
  [apply] simp only [ps, e, ih, List.map_id]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:123:24: error: This simp argument is unused:
  ih

Hint: Omit it from the simp argument list.
  [apply] simp only [ps, e, oid, List.map_id]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
````

<a id="out-8"></a>
## first-carry.log

````text
Traceback (most recent call last):
  File "hourly/20261227-0728/central/carry.py", line 2, in <module>
    from replay import c,I,P,at,bind,head,app
ModuleNotFoundError: No module named 'replay'
````

<a id="out-9"></a>
## first-grid.log

````text
<stdin>:355:25: error: Application type mismatch: The argument
  a
has type
  Step y✝ w✝
but is expected to have type
  Step y✝ o
in the application
  ih a
<stdin>:356:23: error: Application type mismatch: The argument
  q
has type
  Path o w✝
but is expected to have type
  Path w✝¹ w✝
in the application
  cons b q
'Link.Step.plain' depends on axioms: [propext, Quot.sound]
'Link.Hit.more' depends on axioms: [propext, Quot.sound]
'Link.Step.diamond' depends on axioms: [propext, Quot.sound]
'Link.Path.grid' depends on axioms: [propext, sorryAx, Quot.sound]
````

<a id="out-10"></a>
## first-hit.log

````text
<stdin>:143:57: error: unexpected token ',*'; expected ']'
<stdin>:142:40: error: unsolved goals
case lam
A B A✝ B✝ : Type
a✝ : D (Option A✝) B✝
a_ih✝ : ∀ {C E : Type} (f : Option A✝ → C) (g : B✝ → E), drop (rn f g a✝) = ren f (drop a✝)
C E : Type
f : A✝ → C
g : B✝ → E
⊢ (drop (rn (Option.map f) g a✝)).lam = (ren (Option.map f) (drop a✝)).lam

case app
A B A✝ B✝ : Type
a✝¹ a✝ : D A✝ B✝
a_ih✝¹ : ∀ {C E : Type} (f : A✝ → C) (g : B✝ → E), drop (rn f g a✝¹) = ren f (drop a✝¹)
a_ih✝ : ∀ {C E : Type} (f : A✝ → C) (g : B✝ → E), drop (rn f g a✝) = ren f (drop a✝)
C E : Type
f : A✝ → C
g : B✝ → E
⊢ (drop (rn f g a✝¹)).app (drop (rn f g a✝)) = (ren f (drop a✝¹)).app (ren f (drop a✝))

case tag
A B A✝ B✝ : Type
a✝¹ : B✝
a✝ : D A✝ B✝
a_ih✝ : ∀ {C E : Type} (f : A✝ → C) (g : B✝ → E), drop (rn f g a✝) = ren f (drop a✝)
C E : Type
f : A✝ → C
g : B✝ → E
⊢ drop (rn f g a✝) = ren f (drop a✝)

case box
A B A✝ B✝ : Type
a✝³ : Nat
a✝² : Bool
a✝¹ : List B✝
a✝ : D A✝ (Option B✝)
a_ih✝ : ∀ {C E : Type} (f : A✝ → C) (g : Option B✝ → E), drop (rn f g a✝) = ren f (drop a✝)
C E : Type
f : A✝ → C
g : B✝ → E
⊢ drop (rn f (Option.map g) a✝) = ren f (drop a✝)
<stdin>:146:31: error: unexpected token ',*'; expected ']'
<stdin>:145:47: error: unsolved goals
case app
A A✝ : Type
a✝¹ a✝ : T A✝
a_ih✝¹ : ren id a✝¹ = a✝¹
a_ih✝ : ren id a✝ = a✝
⊢ ren id a✝¹ = a✝¹ ∧ ren id a✝ = a✝

case lam
A A✝ : Type
a✝ : T (Option A✝)
a_ih✝ : ren id a✝ = a✝
⊢ ren id a✝ = a✝
<stdin>:186:24: error: Type mismatch: After simplification, term
  ih
 has type
  @Exists (T (Option A)) fun b => drop m✝ = b.lam ∧ drop o✝ = sub (plug (drop n✝)) b
but is expected to have type
  @Exists (T (Option A)) fun b =>
    drop (box i✝ live✝ ref✝ m✝) = b.lam ∧ drop (box i✝ false ref✝ o✝) = sub (plug (drop n✝)) b
````

<a id="out-11"></a>
## first-lift.log

````text
'Link.Step.plain' depends on axioms: [propext, Quot.sound]
'Link.Hit.more' depends on axioms: [propext, Quot.sound]
'Link.Step.diamond' depends on axioms: [propext, Quot.sound]
'Link.Path.grid' depends on axioms: [propext, Quot.sound]
'Link.Step.keeps' depends on axioms: [propext, Quot.sound]
'Link.Path.keeps' depends on axioms: [propext, Quot.sound]
'Link.bounded' depends on axioms: [propext, Quot.sound]
'Link.geometry' depends on axioms: [propext, Quot.sound]
'Link.cone' depends on axioms: [propext, Quot.sound]
'Link.Step.keepsR' depends on axioms: [propext, Quot.sound]
'Link.Path.keepsR' depends on axioms: [propext, Quot.sound]
'Link.boundedR' depends on axioms: [propext, Quot.sound]
'Link.geometryR' depends on axioms: [propext, Quot.sound]
'Link.coneR' depends on axioms: [propext, Quot.sound]
<stdin>:700:2: error: Unnecessary `generalizing` argument: Variable `t` is generalized automatically
'Link.liftStep' depends on axioms: [propext, Quot.sound]
'Link.allReducts' depends on axioms: [propext, Quot.sound]
````

<a id="out-12"></a>
## first-replay.log

````text
crossing breaks live box, missing lift reassigns actual predecessor despite identical erasure PASS
simultaneous copy square, identical event numbers do not add, left region broken PASS
Traceback (most recent call last):
  File "hourly/20261227-0728/central/replay.py", line 141, in <module>
    t=starts(P,[''],4)
      ^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 91, in starts
    t=step(t,{p+s for p in ps for s in r})
      ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 66, in step
    r=fire(t,'')
      ^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 63, in fire
    if isbox(t) or istag(t):return (*t[:-1],fire(t[-1],p))
                                            ^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 63, in fire
    if isbox(t) or istag(t):return (*t[:-1],fire(t[-1],p))
                                            ^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in fire
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in <genexpr>
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
             ^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 63, in fire
    if isbox(t) or istag(t):return (*t[:-1],fire(t[-1],p))
                                            ^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 63, in fire
    if isbox(t) or istag(t):return (*t[:-1],fire(t[-1],p))
                                            ^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 63, in fire
    if isbox(t) or istag(t):return (*t[:-1],fire(t[-1],p))
                                            ^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in fire
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in <genexpr>
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
             ^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in fire
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in <genexpr>
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
             ^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in fire
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in <genexpr>
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
             ^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 63, in fire
    if isbox(t) or istag(t):return (*t[:-1],fire(t[-1],p))
                                            ^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 63, in fire
    if isbox(t) or istag(t):return (*t[:-1],fire(t[-1],p))
                                            ^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 63, in fire
    if isbox(t) or istag(t):return (*t[:-1],fire(t[-1],p))
                                            ^^^^^^^^^^^^^
  [Previous line repeated 1 more time]
  File "hourly/20261227-0728/central/replay.py", line 64, in fire
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in <genexpr>
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
             ^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in fire
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in <genexpr>
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
             ^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in fire
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in <genexpr>
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
             ^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in fire
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in <genexpr>
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
             ^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 63, in fire
    if isbox(t) or istag(t):return (*t[:-1],fire(t[-1],p))
                                            ^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 63, in fire
    if isbox(t) or istag(t):return (*t[:-1],fire(t[-1],p))
                                            ^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 63, in fire
    if isbox(t) or istag(t):return (*t[:-1],fire(t[-1],p))
                                            ^^^^^^^^^^^^^
  [Previous line repeated 3 more times]
  File "hourly/20261227-0728/central/replay.py", line 64, in fire
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in <genexpr>
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
             ^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 63, in fire
    if isbox(t) or istag(t):return (*t[:-1],fire(t[-1],p))
                                            ^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 63, in fire
    if isbox(t) or istag(t):return (*t[:-1],fire(t[-1],p))
                                            ^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 63, in fire
    if isbox(t) or istag(t):return (*t[:-1],fire(t[-1],p))
                                            ^^^^^^^^^^^^^
  [Previous line repeated 24 more times]
  File "hourly/20261227-0728/central/replay.py", line 64, in fire
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in <genexpr>
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
             ^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in fire
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in <genexpr>
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
             ^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in fire
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in <genexpr>
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
             ^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 63, in fire
    if isbox(t) or istag(t):return (*t[:-1],fire(t[-1],p))
                                            ^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 63, in fire
    if isbox(t) or istag(t):return (*t[:-1],fire(t[-1],p))
                                            ^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 63, in fire
    if isbox(t) or istag(t):return (*t[:-1],fire(t[-1],p))
                                            ^^^^^^^^^^^^^
  [Previous line repeated 33 more times]
  File "hourly/20261227-0728/central/replay.py", line 64, in fire
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in <genexpr>
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
             ^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in fire
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in <genexpr>
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
             ^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in fire
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in <genexpr>
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
             ^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in fire
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in <genexpr>
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
             ^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 63, in fire
    if isbox(t) or istag(t):return (*t[:-1],fire(t[-1],p))
                                            ^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 63, in fire
    if isbox(t) or istag(t):return (*t[:-1],fire(t[-1],p))
                                            ^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 63, in fire
    if isbox(t) or istag(t):return (*t[:-1],fire(t[-1],p))
                                            ^^^^^^^^^^^^^
  [Previous line repeated 35 more times]
  File "hourly/20261227-0728/central/replay.py", line 64, in fire
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in <genexpr>
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
             ^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in fire
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in <genexpr>
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
             ^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in fire
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in <genexpr>
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
             ^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in fire
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 64, in <genexpr>
    xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
             ^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 63, in fire
    if isbox(t) or istag(t):return (*t[:-1],fire(t[-1],p))
                                            ^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 63, in fire
    if isbox(t) or istag(t):return (*t[:-1],fire(t[-1],p))
                                            ^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 63, in fire
    if isbox(t) or istag(t):return (*t[:-1],fire(t[-1],p))
                                            ^^^^^^^^^^^^^
  [Previous line repeated 70 more times]
  File "hourly/20261227-0728/central/replay.py", line 65, in fire
    return hit(*xs) if p in ps else xs
           ^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 42, in hit
    if istag(f):return tag(f[1],hit(f[-1],tag(f[1],x)))
                                ^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 42, in hit
    if istag(f):return tag(f[1],hit(f[-1],tag(f[1],x)))
                                ^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 42, in hit
    if istag(f):return tag(f[1],hit(f[-1],tag(f[1],x)))
                                ^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 143 more times]
  File "hourly/20261227-0728/central/replay.py", line 45, in hit
    return supply(f[0],x)
           ^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in <genexpr>
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in <genexpr>
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in <genexpr>
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in <genexpr>
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in <genexpr>
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in <genexpr>
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 37, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 37, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 37, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 289 more times]
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in <genexpr>
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 37, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 37, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 37, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 289 more times]
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in <genexpr>
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 37, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 37, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 37, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 16 more times]
  File "hourly/20261227-0728/central/replay.py", line 36, in supply
    if isbox(t):return box(*t[1:4],supply(t[-1],arg,d,h+1))
       ^^^^^^^^
RecursionError: maximum recursion depth exceeded
````

<a id="out-13"></a>
## first-right.log

````text
'Link.Step.plain' depends on axioms: [propext, Quot.sound]
'Link.Hit.more' depends on axioms: [propext, Quot.sound]
'Link.Step.diamond' depends on axioms: [propext, Quot.sound]
'Link.Path.grid' depends on axioms: [propext, Quot.sound]
'Link.Step.keeps' depends on axioms: [propext, Quot.sound]
'Link.Path.keeps' depends on axioms: [propext, Quot.sound]
'Link.bounded' depends on axioms: [propext, Quot.sound]
'Link.geometry' depends on axioms: [propext, Quot.sound]
'Link.cone' depends on axioms: [propext, Quot.sound]
<stdin>:551:4: error: `Link.Below` has already been declared
<stdin>:552:8: error: `Link.belowRefl` has already been declared
<stdin>:553:8: error: `Link.belowExt` has already been declared
<stdin>:559:8: error: `Link.bmono` has already been declared
<stdin>:565:8: error: `Link.lmono` has already been declared
'Link.Step.keepsR' depends on axioms: [propext, Quot.sound]
'Link.Path.keepsR' depends on axioms: [propext, Quot.sound]
'Link.boundedR' depends on axioms: [propext, Quot.sound]
'Link.geometryR' depends on axioms: [propext, Quot.sound]
'Link.coneR' depends on axioms: [propext, Quot.sound]
````

<a id="out-14"></a>
## first-score.log

````text
'Link.Step.plain' depends on axioms: [propext, Quot.sound]
'Link.Hit.more' depends on axioms: [propext, Quot.sound]
'Link.Step.diamond' depends on axioms: [propext, Quot.sound]
'Link.Path.grid' depends on axioms: [propext, Quot.sound]
'Link.Step.keeps' depends on axioms: [propext, Quot.sound]
'Link.Path.keeps' depends on axioms: [propext, Quot.sound]
'Link.bounded' depends on axioms: [propext, Quot.sound]
'Link.geometry' depends on axioms: [propext, Quot.sound]
'Link.cone' depends on axioms: [propext, Quot.sound]
'Link.Step.keepsR' depends on axioms: [propext, Quot.sound]
'Link.Path.keepsR' depends on axioms: [propext, Quot.sound]
'Link.boundedR' depends on axioms: [propext, Quot.sound]
'Link.geometryR' depends on axioms: [propext, Quot.sound]
'Link.coneR' depends on axioms: [propext, Quot.sound]
'Link.liftStep' depends on axioms: [propext, Quot.sound]
'Link.allReducts' depends on axioms: [propext, Quot.sound]
'Link.openPs' depends on axioms: [propext, Quot.sound]
'Link.openSurvives' depends on axioms: [propext, Quot.sound]
'Link.backward' depends on axioms: [propext, Classical.choice, Quot.sound]
'Link.permanent' depends on axioms: [propext, Classical.choice, Quot.sound]
<stdin>:883:63: error: This simp argument is unused:
  true_iff

Hint: Omit it from the simp argument list.
  [apply] simp only [score, OKR, Nat.max_le, Nat.zero_le, *]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'Link.Path.scoreBound' depends on axioms: [propext, Quot.sound]
'Link.reachesScore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Aperture.Mesh.project' depends on axioms: [propext]
'Aperture.Mesh.follow' depends on axioms: [propext]
'Aperture.Mesh.barrier' depends on axioms: [propext]
````

<a id="out-15"></a>
## first-slots.log

````text
<stdin>:21:36: error: Application type mismatch: The argument
  s
has type
  Only p (a✝¹.app a✝)
but is expected to have type
  Only p a✝
in the application
  r s
<stdin>:32:36: error: Application type mismatch: The argument
  s
has type
  Only p (a✝¹.app a✝)
but is expected to have type
  Only p a✝
in the application
  r s
<stdin>:66:9: error: Only parameters appearing in the declaration header may have their binders kinds be overridden

Hint: If this is not intended to be an override, use a binder with a type: for example, `(x : _)`
<stdin>:73:21: error: Function expected at
  Mesh
but this term has type
  ?m.1

Note: Expected a function because this term is being applied to the argument
  p

Hint: The identifier `Mesh` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.
<stdin>:74:4: error: Function expected at
  Mesh
but this term has type
  ?m.1

Note: Expected a function because this term is being applied to the argument
  q

Hint: The identifier `Mesh` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.
<stdin>:85:21: error: Function expected at
  Mesh
but this term has type
  ?m.1

Note: Expected a function because this term is being applied to the argument
  p

Hint: The identifier `Mesh` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.
<stdin>:86:21: error: Function expected at
  Mesh
but this term has type
  ?m.1

Note: Expected a function because this term is being applied to the argument
  q

Hint: The identifier `Mesh` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.
<stdin>:88:4: error: Function expected at
  Mesh
but this term has type
  ?m.1

Note: Expected a function because this term is being applied to the argument
  q

Hint: The identifier `Mesh` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.
<stdin>:108:44: error: Function expected at
  Mesh
but this term has type
  ?m.1

Note: Expected a function because this term is being applied to the argument
  (free p)

Hint: The identifier `Mesh` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.
<stdin>:108:68: error: Function expected at
  Mesh
but this term has type
  ?m.1

Note: Expected a function because this term is being applied to the argument
  p

Hint: The identifier `Mesh` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.
<stdin>:109:4: error: Function expected at
  Mesh
but this term has type
  ?m.1

Note: Expected a function because this term is being applied to the argument
  p

Hint: The identifier `Mesh` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.
<stdin>:111:2: error: No goals to be solved
<stdin>:118:42: error: Function expected at
  Mesh
but this term has type
  ?m.1

Note: Expected a function because this term is being applied to the argument
  p

Hint: The identifier `Mesh` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.
<stdin>:119:21: error: Function expected at
  Mesh
but this term has type
  ?m.1

Note: Expected a function because this term is being applied to the argument
  (free p)

Hint: The identifier `Mesh` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.
<stdin>:124:26: error: Function expected at
  Mesh
but this term has type
  ?m.1

Note: Expected a function because this term is being applied to the argument
  p

Hint: The identifier `Mesh` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.
<stdin>:125:19: error: Function expected at
  Mesh
but this term has type
  ?m.1

Note: Expected a function because this term is being applied to the argument
  p

Hint: The identifier `Mesh` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.
<stdin>:150:25: error: Function expected at
  Mesh
but this term has type
  ?m.1

Note: Expected a function because this term is being applied to the argument
  p

Hint: The identifier `Mesh` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.
<stdin>:151:19: error: Function expected at
  Mesh
but this term has type
  ?m.1

Note: Expected a function because this term is being applied to the argument
  p

Hint: The identifier `Mesh` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.
<stdin>:155:11: error: Tactic `rcases` failed: `x✝ : Prop` is not an inductive datatype
'Aperture.Mesh.project' depends on axioms: [propext, sorryAx]
'Aperture.Mesh.follow' depends on axioms: [propext, sorryAx]
````

<a id="out-16"></a>
## first-step.log

````text
<stdin>:146:28: error: This simp argument is unused:
  oid

Hint: Omit it from the simp argument list.
  [apply] simp [ren, *]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:234:32: error: don't know how to synthesize implicit argument `B`
  @Step (?m.5 m) (?m.6 m) A B m m
context:
A B C E H K : Type
m✝ n o u v x y m : D A B
⊢ Type

Note: All parameter types and holes (e.g., `_`) in the header of a theorem are resolved before the proof is processed; information from the proof cannot be used to infer what these values should be
<stdin>:234:32: error: don't know how to synthesize implicit argument `A`
  @Step (?m.5 m) (?m.6 m) A B m m
context:
A B C E H K : Type
m✝ n o u v x y m : D A B
⊢ Type

Note: All parameter types and holes (e.g., `_`) in the header of a theorem are resolved before the proof is processed; information from the proof cannot be used to infer what these values should be
<stdin>:236:17: error: unknown free variable `_fvar.7963`
<stdin>:237:22: error: unknown free variable `_fvar.7963`
<stdin>:238:25: error: unknown free variable `_fvar.7963`
<stdin>:239:24: error: unknown free variable `_fvar.7963`
<stdin>:240:28: error: unknown free variable `_fvar.7963`
<stdin>:242:24: error: don't know how to synthesize implicit argument `B`
  @Step ?m.1 ?m.2 A B m n
context:
A B C E H K : Type
m n o u v x y : D A B
⊢ Type

Note: All parameter types and holes (e.g., `_`) in the header of a theorem are resolved before the proof is processed; information from the proof cannot be used to infer what these values should be
<stdin>:242:24: error: don't know how to synthesize implicit argument `A`
  @Step ?m.1 ?m.2 A B m n
context:
A B C E H K : Type
m n o u v x y : D A B
⊢ Type

Note: All parameter types and holes (e.g., `_`) in the header of a theorem are resolved before the proof is processed; information from the proof cannot be used to infer what these values should be
<stdin>:243:2: error: Invalid target:
  s
has type
  @Step ?m.1 ?m.2 A B m n
but is expected to have type
  @Step ?m.11 ?m.12 ?A ?B ?a✝ ?a✝¹
<stdin>:256:4: error: don't know how to synthesize implicit argument `B`
  @Step (?m.17 s f g) (?m.18 s f g) C E (rn f g m) (rn f g n)
context:
A B C E H K : Type
m n o u v x y : D A B
s : Step m n
f : A → C
g : B → E
⊢ Type

Note: All parameter types and holes (e.g., `_`) in the header of a theorem are resolved before the proof is processed; information from the proof cannot be used to infer what these values should be
<stdin>:256:4: error: don't know how to synthesize implicit argument `A`
  @Step (?m.17 s f g) (?m.18 s f g) C E (rn f g m) (rn f g n)
context:
A B C E H K : Type
m n o u v x y : D A B
s : Step m n
f : A → C
g : B → E
⊢ Type

Note: All parameter types and holes (e.g., `_`) in the header of a theorem are resolved before the proof is processed; information from the proof cannot be used to infer what these values should be
<stdin>:255:26: error: don't know how to synthesize implicit argument `B`
  @Step ?m.1 ?m.2 A B m n
context:
A B C E H K : Type
m n o u v x y : D A B
⊢ Type

Note: All parameter types and holes (e.g., `_`) in the header of a theorem are resolved before the proof is processed; information from the proof cannot be used to infer what these values should be
<stdin>:255:26: error: don't know how to synthesize implicit argument `A`
  @Step ?m.1 ?m.2 A B m n
context:
A B C E H K : Type
m n o u v x y : D A B
⊢ Type

Note: All parameter types and holes (e.g., `_`) in the header of a theorem are resolved before the proof is processed; information from the proof cannot be used to infer what these values should be
<stdin>:257:2: error: Invalid target:
  s
has type
  @Step ?m.1 ?m.2 A B m n
but is expected to have type
  @Step ?m.20 ?m.21 ?A ?B ?a✝ ?a✝¹
<stdin>:266:34: error: don't know how to synthesize implicit argument `B`
  @Step (?m.26 s g e) (?m.27 s g e) C E (ps f g m) (ps k g n)
context:
A B C E H K : Type
m n o u v x y : D A B
s : Step m n
f k : A → D C E
g : B → E
e : ∀ (i : A), Step (f i) (k i)
⊢ Type

Note: All parameter types and holes (e.g., `_`) in the header of a theorem are resolved before the proof is processed; information from the proof cannot be used to infer what these values should be
<stdin>:266:34: error: don't know how to synthesize implicit argument `A`
  @Step (?m.26 s g e) (?m.27 s g e) C E (ps f g m) (ps k g n)
context:
A B C E H K : Type
m n o u v x y : D A B
s : Step m n
f k : A → D C E
g : B → E
e : ∀ (i : A), Step (f i) (k i)
⊢ Type

Note: All parameter types and holes (e.g., `_`) in the header of a theorem are resolved before the proof is processed; information from the proof cannot be used to infer what these values should be
<stdin>:266:14: error: don't know how to synthesize implicit argument `B`
  @Step (?m.24 s g i) (?m.25 s g i) C E (f i) (k i)
context:
A B C E H K : Type
m n o u v x y : D A B
s : Step m n
f k : A → D C E
g : B → E
i : A
⊢ Type

Note: All parameter types and holes (e.g., `_`) in the header of a theorem are resolved before the proof is processed; information from the proof cannot be used to infer what these values should be
<stdin>:266:14: error: don't know how to synthesize implicit argument `A`
  @Step (?m.24 s g i) (?m.25 s g i) C E (f i) (k i)
context:
A B C E H K : Type
m n o u v x y : D A B
s : Step m n
f k : A → D C E
g : B → E
i : A
⊢ Type

Note: All parameter types and holes (e.g., `_`) in the header of a theorem are resolved before the proof is processed; information from the proof cannot be used to infer what these values should be
<stdin>:265:27: error: don't know how to synthesize implicit argument `B`
  @Step ?m.1 ?m.2 A B m n
context:
A B C E H K : Type
m n o u v x y : D A B
⊢ Type

Note: All parameter types and holes (e.g., `_`) in the header of a theorem are resolved before the proof is processed; information from the proof cannot be used to infer what these values should be
<stdin>:265:27: error: don't know how to synthesize implicit argument `A`
  @Step ?m.1 ?m.2 A B m n
context:
A B C E H K : Type
m n o u v x y : D A B
⊢ Type

Note: All parameter types and holes (e.g., `_`) in the header of a theorem are resolved before the proof is processed; information from the proof cannot be used to infer what these values should be
<stdin>:267:2: error: Invalid target:
  s
has type
  @Step ?m.1 ?m.2 A B m n
but is expected to have type
  @Step ?m.29 ?m.30 ?A ?B ?a✝ ?a✝¹
````

<a id="out-17"></a>
## high-replay.log

````text
crossing breaks live box, missing lift reassigns actual predecessor despite identical erasure PASS
simultaneous copy square, identical event numbers do not add, left region broken PASS
Traceback (most recent call last):
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 43 more times]
  File "hourly/20261227-0728/central/replay.py", line 39, in supply
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in <genexpr>
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in supply
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in <genexpr>
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in supply
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in <genexpr>
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 289 more times]
  File "hourly/20261227-0728/central/replay.py", line 39, in supply
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in <genexpr>
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in supply
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in <genexpr>
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in supply
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in <genexpr>
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in supply
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in <genexpr>
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 289 more times]
  File "hourly/20261227-0728/central/replay.py", line 39, in supply
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in <genexpr>
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 289 more times]
  File "hourly/20261227-0728/central/replay.py", line 39, in supply
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in <genexpr>
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 57 more times]
RecursionError: maximum recursion depth exceeded
````

<a id="out-18"></a>
## replay.log

````text
crossing breaks live box, missing lift reassigns actual predecessor despite identical erasure PASS
simultaneous copy square, identical event numbers do not add, left region broken PASS
two consecutive BB openings after guards and discards, old roots ((1, ''), (2, '01001101'))
two boxes, two copies, extra supplies 0 decorated square and two disjoint physical chains PASS
two boxes, two copies, extra supplies 3 decorated square and two disjoint physical chains PASS
two boxes, two copies, extra supplies 6 decorated square and two disjoint physical chains PASS
````

<a id="out-19"></a>
## second-slots.log

````text
<stdin>:21:28: error: Application type mismatch: The argument
  s
has type
  Only p (a✝¹.app a✝)
but is expected to have type
  Only p a✝¹
in the application
  l s
<stdin>:32:28: error: Application type mismatch: The argument
  s
has type
  Only p (a✝¹.app a✝)
but is expected to have type
  Only p a✝¹
in the application
  l s
'Aperture.Mesh.project' depends on axioms: [propext, sorryAx]
'Aperture.Mesh.follow' depends on axioms: [propext, sorryAx]
````

<a id="out-20"></a>
## slot.log

````text
'Aperture.Mesh.project' depends on axioms: [propext]
'Aperture.Mesh.follow' depends on axioms: [propext]
'Aperture.Mesh.barrier' depends on axioms: [propext]
````

<a id="out-21"></a>
## stdin.log

````text
'Link.Step.plain' depends on axioms: [propext, Quot.sound]
'Link.Hit.more' depends on axioms: [propext, Quot.sound]
'Link.Step.diamond' depends on axioms: [propext, Quot.sound]
'Link.Path.grid' depends on axioms: [propext, Quot.sound]
'Link.Step.keeps' depends on axioms: [propext, Quot.sound]
'Link.Path.keeps' depends on axioms: [propext, Quot.sound]
'Link.bounded' depends on axioms: [propext, Quot.sound]
'Link.geometry' depends on axioms: [propext, Quot.sound]
'Link.cone' depends on axioms: [propext, Quot.sound]
'Link.Step.keepsR' depends on axioms: [propext, Quot.sound]
'Link.Path.keepsR' depends on axioms: [propext, Quot.sound]
'Link.boundedR' depends on axioms: [propext, Quot.sound]
'Link.geometryR' depends on axioms: [propext, Quot.sound]
'Link.coneR' depends on axioms: [propext, Quot.sound]
'Link.liftStep' depends on axioms: [propext, Quot.sound]
'Link.allReducts' depends on axioms: [propext, Quot.sound]
'Link.openPs' depends on axioms: [propext, Quot.sound]
'Link.openSurvives' depends on axioms: [propext, Quot.sound]
'Link.backward' depends on axioms: [propext, Classical.choice, Quot.sound]
'Link.permanent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Link.Path.scoreBound' depends on axioms: [propext, Quot.sound]
'Link.reachesScore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Aperture.Mesh.project' depends on axioms: [propext]
'Aperture.Mesh.follow' depends on axioms: [propext]
'Aperture.Mesh.barrier' depends on axioms: [propext]
````

<a id="out-22"></a>
## third-replay.log

````text
crossing breaks live box, missing lift reassigns actual predecessor despite identical erasure PASS
simultaneous copy square, identical event numbers do not add, left region broken PASS
Traceback (most recent call last):
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 43 more times]
  File "hourly/20261227-0728/central/replay.py", line 39, in supply
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in <genexpr>
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in supply
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in <genexpr>
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in supply
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in <genexpr>
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 289 more times]
  File "hourly/20261227-0728/central/replay.py", line 39, in supply
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in <genexpr>
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in supply
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in <genexpr>
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in supply
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in <genexpr>
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in supply
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in <genexpr>
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 289 more times]
  File "hourly/20261227-0728/central/replay.py", line 39, in supply
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in <genexpr>
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 289 more times]
  File "hourly/20261227-0728/central/replay.py", line 39, in supply
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 39, in <genexpr>
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
                                        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0728/central/replay.py", line 38, in supply
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
                                ^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 57 more times]
RecursionError: maximum recursion depth exceeded
````

<a id="out-23"></a>
## validation.log

````text
Sun Dec 27 08:11:02 UTC 2026
Python 3.12.5
2d6fe3160a8816a06a16f183d0a870122a509a89
8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7
Lean (version 4.33.1, arm64-apple-darwin24.6.0, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
3715306243c094bb6fbaae9650c11fb1943aac21ffa846a2514ee39ef722b08c  $REPO/formal/FrontierResearch.lean
e960aecd3e8a470d93540e165fd72a734681ea1028d59122d812647dcdbd71e1  $REPO/experiments/resolution/payments.py
9ac905ab4da5df572c4a480262a5e92109e8bf88f9695736a008bd387a15d281  $REPO/experiments/resolution/walk_words.py
a77a58aabd23240c46b5fd21b8e5623cf2569e659958fdc7a14211c36368291f  $REPO/experiments/resolution/padded_minimum.py
7c1fb9bb27714d08e006796d345c8acbd4b51fa22e254ca4fd729401ad86043c  ../../../TLCA-25-swarm-live/LB/candidate-v2.md
0b8af34af0d6f628b9e536da68be2e3b214df8a08f2389e8649a0f950058ae52  ../../../TLCA-25-swarm-live/lean-slot.py
ff5895111adb79231a7291c134b2d2607a3231fe333f959b0817efd74b0a37ba  ../../20261227-0324/central/deposit.py
54b2bccb84bf623e3bde4e36409cbbd85f46e56dafc5999554ec3f3e907ac0fb  ../../20261227-0423/delay/variant3.py
'Link.permanent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Link.Path.scoreBound' depends on axioms: [propext, Quot.sound]
'Link.reachesScore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Aperture.Mesh.project' depends on axioms: [propext]
'Aperture.Mesh.follow' depends on axioms: [propext]
'Aperture.Mesh.barrier' depends on axioms: [propext]
5213a310378e65dc533035a63bf1605a280b4ad774ff0ac674c422339dd83ef3  stdin.lean
    1112 stdin.lean
replay PASS
carry PASS
../headline/head_loop PASS
../headline/parked PASS
../blindcarrier/bfs PASS
../twins/canonical_marker PASS
../passiveref/counterexample PASS
Sun Dec 27 08:11:31 UTC 2026
````
