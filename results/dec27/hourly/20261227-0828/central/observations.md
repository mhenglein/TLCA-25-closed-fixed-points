# Recorded observations

Historical outputs for hourly/20261227-0828/central. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## certified-cell.log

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
'Lab.Walk.real' depends on axioms: [propext, Quot.sound]
'Lab.selector' depends on axioms: [propext, Quot.sound]
'Lab.zeroCell' depends on axioms: [propext, Quot.sound]
'Lab.succCell' depends on axioms: [propext, Quot.sound]
'Lab.read' depends on axioms: [propext]
````

<a id="out-2"></a>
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
'Lab.Walk.real' depends on axioms: [propext, Quot.sound]
'Lab.selector' depends on axioms: [propext, Quot.sound]
'Lab.zeroCell' depends on axioms: [propext, Quot.sound]
'Lab.succCell' depends on axioms: [propext, Quot.sound]
'Lab.read' depends on axioms: [propext]
'Lab.unlift' does not depend on any axioms
'Lab.Clears.after' depends on axioms: [propext, Quot.sound]
'Lab.excludes' depends on axioms: [propext, Quot.sound]
'Lab.PathClears' depends on axioms: [propext, Quot.sound]
'Lab.supplyCost' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lab.noCost' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-3"></a>
## check.log

````text
loop 0 tree flags 1 after fold 0
loop 1 tree flags 2 after fold 0
loop 2 tree flags 3 after fold 0
loop 4 tree flags 5 after fold 0
loop 8 tree flags 9 after fold 0
loop 16 tree flags 17 after fold 0
send T dd 3 exact consumed outputs, live=0
send T id 3 exact consumed outputs, live=0
send F dd 3 exact consumed outputs, live=0
send F id 3 exact consumed outputs, live=0
literal kernel rejections ((1,),) two unforced constants, live=0
literal kernel rejections ((0,),) two unforced constants, live=0
closure observations 1398089
````

<a id="out-4"></a>
## decorated_pending_index.confirm

````text
erase(one_boxed) is the plain closed Scott-one skeleton: PASS
one root beta and one internal beta retain the live box: PASS (1 box)
two literal pending-index uses retain two independent boxes: PASS (2 boxes)
the boxed erased operator is variable-headed, so it is not a BB birth: PASS
an outer erasing redex can also reach a box-free packet: PASS (0 boxes)
````

<a id="out-5"></a>
## extra-cap.log

````text
marked numeral 0 sites 11 of 11
marked numeral 1 sites 25 of 25
marked numeral 2 sites 39 of 39
marked numeral 7 sites 109 of 109
input 0 both marked, clean successors 0 final marks 4
input 0 both marked, clean successors 1 final marks 0
input 0 both marked, clean successors 2 final marks 0
input 1 both marked, clean successors 0 final marks 6
input 1 both marked, clean successors 1 final marks 0
input 1 both marked, clean successors 2 final marks 0
input 3 both marked, clean successors 0 final marks 10
input 3 both marked, clean successors 1 final marks 0
input 3 both marked, clean successors 2 final marks 0
frame number 1 syntax size 2065 one pre-fold root with marked outer successor, zero with clean S, clean fold
Traceback (most recent call last):
  File "hourly/20261227-0828/central/extra.py", line 56, in <module>
    frames()
  File "hourly/20261227-0828/central/extra.py", line 42, in frames
    ms=w.test(ap(direct,w.N(i+1)),tr(h.data(t)),1)
       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 66, in test
    z=normal(Closure(m),flags=marks)
      ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 2 more times]
  File "hourly/20261227-0828/central/check.py", line 52, in normal
    return normal(r[0],d,path+'0',flags),normal(r[1],d,path+'1',flags)
                                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 51, in normal
    return (normal(Closure(body,(Closure(str(d)),)+en,bc),d+1,path+'0',flags),)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 46, in normal
    b,k,r=y.wh() if isinstance(y,Closure) else y
          ^^^^^^
  File "hourly/20261227-0828/central/check.py", line 39, in wh
    c,tag,p=Closure(body,(xx,)+en,bc).wh()
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 34, in wh
    fx=Closure(t[0],e,b).wh()
       ^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 34, in wh
    fx=Closure(t[0],e,b).wh()
       ^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 39, in wh
    c,tag,p=Closure(body,(xx,)+en,bc).wh()
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 39, in wh
    c,tag,p=Closure(body,(xx,)+en,bc).wh()
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 34, in wh
    fx=Closure(t[0],e,b).wh()
       ^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 34, in wh
    fx=Closure(t[0],e,b).wh()
       ^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 39, in wh
    c,tag,p=Closure(body,(xx,)+en,bc).wh()
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 39, in wh
    c,tag,p=Closure(body,(xx,)+en,bc).wh()
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 34, in wh
    fx=Closure(t[0],e,b).wh()
       ^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 34, in wh
    fx=Closure(t[0],e,b).wh()
       ^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 39, in wh
    c,tag,p=Closure(body,(xx,)+en,bc).wh()
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 39, in wh
    c,tag,p=Closure(body,(xx,)+en,bc).wh()
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 39, in wh
    c,tag,p=Closure(body,(xx,)+en,bc).wh()
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  [Previous line repeated 1 more time]
  File "hourly/20261227-0828/central/check.py", line 34, in wh
    fx=Closure(t[0],e,b).wh()
       ^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 34, in wh
    fx=Closure(t[0],e,b).wh()
       ^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 39, in wh
    c,tag,p=Closure(body,(xx,)+en,bc).wh()
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 39, in wh
    c,tag,p=Closure(body,(xx,)+en,bc).wh()
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 34, in wh
    fx=Closure(t[0],e,b).wh()
       ^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 34, in wh
    fx=Closure(t[0],e,b).wh()
       ^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 39, in wh
    c,tag,p=Closure(body,(xx,)+en,bc).wh()
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 39, in wh
    c,tag,p=Closure(body,(xx,)+en,bc).wh()
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 22, in wh
    if calls>10000000:raise RuntimeError('tick cap UNKNOWN')
                      ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
RuntimeError: tick cap UNKNOWN
````

<a id="out-6"></a>
## extra-first.log

````text
marked numeral 0 sites 11 of 11
marked numeral 1 sites 25 of 25
marked numeral 2 sites 39 of 39
marked numeral 7 sites 109 of 109
input 0 both marked, clean successors 0 final marks 4
input 0 both marked, clean successors 1 final marks 0
input 0 both marked, clean successors 2 final marks 0
input 1 both marked, clean successors 0 final marks 6
input 1 both marked, clean successors 1 final marks 0
input 1 both marked, clean successors 2 final marks 0
input 3 both marked, clean successors 0 final marks 10
input 3 both marked, clean successors 1 final marks 0
input 3 both marked, clean successors 2 final marks 0
Traceback (most recent call last):
  File "hourly/20261227-0828/central/extra.py", line 54, in <module>
    frames()
  File "hourly/20261227-0828/central/extra.py", line 40, in frames
    ms=w.test(ap(expr,w.N(i)),tr(h.data(t)),1)
       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "hourly/20261227-0828/central/check.py", line 69, in test
    else:assert len(marks)==flag,(len(marks),flag,marks[:5])
                ^^^^^^^^^^^^^^^^
AssertionError: (0, 1, [])
````

<a id="out-7"></a>
## extra.log

````text
marked numeral 0 sites 11 of 11
marked numeral 1 sites 25 of 25
marked numeral 2 sites 39 of 39
marked numeral 7 sites 109 of 109
input 0 both marked, clean successors 0 final marks 4
input 0 both marked, clean successors 1 final marks 0
input 0 both marked, clean successors 2 final marks 0
input 1 both marked, clean successors 0 final marks 6
input 1 both marked, clean successors 1 final marks 0
input 1 both marked, clean successors 2 final marks 0
input 3 both marked, clean successors 0 final marks 10
input 3 both marked, clean successors 1 final marks 0
input 3 both marked, clean successors 2 final marks 0
observations before frame 1 133723
clean S observations 1195012
marked successor observations 1195001
frame number 1 syntax size 2065 one pre-fold root with marked outer successor, zero with clean S, clean fold
observations before frame 2 1786805
clean S observations 3703054
marked successor observations 3703043
frame number 2 syntax size 4128 one pre-fold root with marked outer successor, zero with clean S, clean fold
closure observations 4973133
````

<a id="out-8"></a>
## first-Case.log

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
'Lab.Walk.real' depends on axioms: [propext, Quot.sound]
'Lab.selector' depends on axioms: [propext, Quot.sound]
<stdin>:1103:36: error: Type mismatch
  v false ∘ some
has type
  A → W (Option A)
but is expected to have type
  Option A → W (Option A)
````

<a id="out-9"></a>
## first-Clear.log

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
'Lab.Walk.real' depends on axioms: [propext, Quot.sound]
'Lab.selector' depends on axioms: [propext, Quot.sound]
'Lab.zeroCell' depends on axioms: [propext, Quot.sound]
'Lab.succCell' depends on axioms: [propext, Quot.sound]
'Lab.read' depends on axioms: [propext]
<stdin>:1227:13: error: unsolved goals
case lam
A B A✝ B✝ : Type
a✝ : D (Option A✝) B✝
ih : ∀ (p q : B✝ → Nat), Blank (view allMark a✝) ↔ OKR 0 p q a✝
p q : B✝ → Nat
⊢ Blank (view allMark a✝) ↔ OKR 0 p q a✝
<stdin>:1228:16: error: unsolved goals
case app
A B A✝ B✝ : Type
a✝¹ a✝ : D A✝ B✝
l : ∀ (p q : B✝ → Nat), Blank (view allMark a✝¹) ↔ OKR 0 p q a✝¹
r : ∀ (p q : B✝ → Nat), Blank (view allMark a✝) ↔ OKR 0 p q a✝
p q : B✝ → Nat
⊢ Blank (view allMark a✝¹) ∧ Blank (view allMark a✝) ↔ OKR 0 p q a✝¹ ∧ OKR 0 q q a✝
<stdin>:1229:21: error: unsolved goals
case box.false
A B A✝ B✝ : Type
i : Nat
ref : List B✝
d : D A✝ (Option B✝)
ih : ∀ (p q : Option B✝ → Nat), Blank (view allMark d) ↔ OKR 0 p q d
p q : B✝ → Nat
⊢ Blank (view allMark d) ↔ OKR 0 (extend p 0) (extend q 0) d
<stdin>:1227:42: error: This simp argument is unused:
  ih

Hint: Omit it from the simp argument list.
  [apply] simp only [view, Blank, OKR, true_and]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:1228:45: error: This simp argument is unused:
  l

Hint: Omit it from the simp argument list.
  [apply] simp only [view, Blank, OKR, r, true_and]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:1228:47: error: This simp argument is unused:
  r

Hint: Omit it from the simp argument list.
  [apply] simp only [view, Blank, OKR, l, true_and]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:1230:53: error: This simp argument is unused:
  ih

Hint: Omit it from the simp argument list.
  [apply] simp [view, allMark, noPaint, OKR, level]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'Lab.unlift' does not depend on any axioms
'Lab.Clears.after' depends on axioms: [propext, sorryAx, Quot.sound]
'Lab.excludes' depends on axioms: [propext, sorryAx, Quot.sound]
'Lab.PathClears' depends on axioms: [propext, Quot.sound]
````

<a id="out-10"></a>
## first-Depth.log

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
'Lab.Walk.real' depends on axioms: [propext, Quot.sound]
'Lab.selector' depends on axioms: [propext, Quot.sound]
'Lab.zeroCell' depends on axioms: [propext, Quot.sound]
'Lab.succCell' depends on axioms: [propext, Quot.sound]
'Lab.read' depends on axioms: [propext]
'Lab.unlift' does not depend on any axioms
'Lab.Clears.after' depends on axioms: [propext, Quot.sound]
'Lab.excludes' depends on axioms: [propext, Quot.sound]
'Lab.PathClears' depends on axioms: [propext, Quot.sound]
<stdin>:1268:69: error: Application type mismatch: The argument
  w.right.right
has type
  Deep (d + 1) k a✝
but is expected to have type
  Deep d k a✝
in the application
  r w.right.right
<stdin>:1275:63: error: Application type mismatch: The argument
  w.right.right
has type
  Deep (d + 1) k a✝
but is expected to have type
  Deep d k a✝
in the application
  @r w.right.right
<stdin>:1275:73: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  e ≥ 0
  c ≥ 0
  b ≥ 0
  b - c - e ≤ 0
where
 b := ↑d
 c := ↑k
 e := ↑u
<stdin>:1280:43: error: Application type mismatch: The argument
  w.right.right
has type
  Deep (d + 1) k a✝
but is expected to have type
  Deep d k a✝
in the application
  r w.right.right
<stdin>:1298:46: error: Application type mismatch: The argument
  w.right.right
has type
  Deep (d + 1) k a✝
but is expected to have type
  Deep d k a✝
in the application
  r w.right.right
<stdin>:1327:53: error: Application type mismatch: The argument
  w.right.right
has type
  Deep (d + 1) k a✝
but is expected to have type
  Deep d k a✝
in the application
  r w.right.right
'Lab.supplyCost' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Lab.noCost' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
````

<a id="out-11"></a>
## first-Go.log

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
<stdin>:1046:9: error: don't know how to synthesize implicit argument `b`
  @And.intro (Path (ps s g m) (ps s g t)) (view h (ps s g t) = paint ?m.56 (view h (s i))) (supplied p s g) ?m.65
context:
A B C E : Type
m : D A B
i : A
red : Red (drop m) (T.var i)
h : Nat → Bool
s : A → D C E
g : B → E
t : D A B
p : Path m t
e : drop t = T.var i
b : bare (view h t) = T.var i
⊢ Prop
<stdin>:1046:12: error: don't know how to synthesize placeholder for argument `w`
context:
A B C E : Type
m : D A B
i : A
red : Red (drop m) (T.var i)
h : Nat → Bool
s : A → D C E
g : B → E
t : D A B
p : Path m t
e : drop t = T.var i
b : bare (view h t) = T.var i
⊢ Bool
<stdin>:1042:68: error: unsolved goals
A B C E : Type
m : D A B
i : A
red : Red (drop m) (T.var i)
h : Nat → Bool
s : A → D C E
g : B → E
t : D A B
p : Path m t
e : drop t = T.var i
b : bare (view h t) = T.var i
⊢ ∃ o b, Path (ps s g m) o ∧ view h o = paint b (view h (s i))
'Lab.Walk.real' depends on axioms: [propext, Quot.sound]
'Lab.selector' depends on axioms: [propext, sorryAx, Quot.sound]
````

<a id="out-12"></a>
## first-Q.log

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
<stdin>:906:43: error: unsolved goals
case v
A B : Type
b : Bool
s : A → W B
a✝¹ : Bool
a✝ : A
⊢ (match s a✝ with
    | v c x => v (b || a✝¹ || c) x
    | a c f x => a (b || a✝¹ || c) f x
    | l c t => l (b || a✝¹ || c) t) =
    match
      match s a✝ with
      | v c x => v (a✝¹ || c) x
      | a c f x => a (a✝¹ || c) f x
      | l c t => l (a✝¹ || c) t with
    | v c x => v (b || c) x
    | a c f x => a (b || c) f x
    | l c t => l (b || c) t
<stdin>:906:73: error: This simp argument is unused:
  paintPaint

Hint: Omit it from the simp argument list.
  [apply] simp [paint, ws]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:908:41: error: unexpected token ',*'; expected ']'
<stdin>:907:41: error: unsolved goals
case l
A A✝ : Type
a✝¹ : Bool
a✝ : W (Option A✝)
a_ih✝ : wr id a✝ = a✝
⊢ l a✝¹ (wr id a✝) = l a✝¹ a✝

case a
A A✝ : Type
a✝² : Bool
a✝¹ a✝ : W A✝
a_ih✝¹ : wr id a✝¹ = a✝¹
a_ih✝ : wr id a✝ = a✝
⊢ a a✝² (wr id a✝¹) (wr id a✝) = a a✝² a✝¹ a✝
<stdin>:921:65: error: unexpected token ',*'; expected ']'
<stdin>:920:43: error: unsolved goals
case lam
A B : Type
h : Nat → Bool
A✝ B✝ : Type
a✝ : D (Option A✝) B✝
a_ih✝ : ∀ {C E : Type} (r : Option A✝ → C) (k : B✝ → E), view h (rn r k a✝) = wr r (view h a✝)
C E : Type
r : A✝ → C
k : B✝ → E
⊢ l false (view h (rn (Option.map r) k a✝)) = l false (wr (Option.map r) (view h a✝))

case app
A B : Type
h : Nat → Bool
A✝ B✝ : Type
a✝¹ a✝ : D A✝ B✝
a_ih✝¹ : ∀ {C E : Type} (r : A✝ → C) (k : B✝ → E), view h (rn r k a✝¹) = wr r (view h a✝¹)
a_ih✝ : ∀ {C E : Type} (r : A✝ → C) (k : B✝ → E), view h (rn r k a✝) = wr r (view h a✝)
C E : Type
r : A✝ → C
k : B✝ → E
⊢ a false (view h (rn r k a✝¹)) (view h (rn r k a✝)) = a false (wr r (view h a✝¹)) (wr r (view h a✝))

case tag
A B : Type
h : Nat → Bool
A✝ B✝ : Type
a✝¹ : B✝
a✝ : D A✝ B✝
a_ih✝ : ∀ {C E : Type} (r : A✝ → C) (k : B✝ → E), view h (rn r k a✝) = wr r (view h a✝)
C E : Type
r : A✝ → C
k : B✝ → E
⊢ view h (rn r k a✝) = wr r (view h a✝)

case box
A B : Type
h : Nat → Bool
A✝ B✝ : Type
a✝³ : Nat
a✝² : Bool
a✝¹ : List B✝
a✝ : D A✝ (Option B✝)
a_ih✝ : ∀ {C E : Type} (r : A✝ → C) (k : Option B✝ → E), view h (rn r k a✝) = wr r (view h a✝)
C E : Type
r : A✝ → C
k : B✝ → E
⊢ paint (a✝² && h a✝³) (view h (rn r (Option.map k) a✝)) = paint (a✝² && h a✝³) (wr r (view h a✝))
````

<a id="out-13"></a>
## raw.log

````text
input 0 E-marks 0 numeral-marks 0 final marks 0 sample []
input 0 E-marks 0 numeral-marks 1 final marks 0 sample []
input 0 E-marks 1 numeral-marks 0 final marks 4 sample ['', '0', '00']
input 1 E-marks 0 numeral-marks 0 final marks 0 sample []
input 1 E-marks 0 numeral-marks 1 final marks 0 sample []
input 1 E-marks 1 numeral-marks 0 final marks 6 sample ['', '0', '00']
input 3 E-marks 0 numeral-marks 0 final marks 0 sample []
input 3 E-marks 0 numeral-marks 1 final marks 0 sample []
input 3 E-marks 1 numeral-marks 0 final marks 10 sample ['', '0', '00']
input 7 E-marks 0 numeral-marks 0 final marks 0 sample []
input 7 E-marks 0 numeral-marks 1 final marks 0 sample []
input 7 E-marks 1 numeral-marks 0 final marks 18 sample ['', '0', '00']
closure observations 202935
````

<a id="out-14"></a>
## scott_fold.confirm

````text
n=1 fields=1 live_boxes=1 boxes=[(0, False)]
n=2 fields=2 live_boxes=2 boxes=[(1, False), (0, False)]
n=3 fields=3 live_boxes=3 boxes=[(2, False), (1, False), (0, False)]
n=4 fields=4 live_boxes=4 boxes=[(3, False), (2, False), (1, False), (0, False)]
n=5 fields=5 live_boxes=5 boxes=[(4, False), (3, False), (2, False), (1, False), (0, False)]
n=6 fields=6 live_boxes=6 boxes=[(5, False), (4, False), (3, False), (2, False), (1, False), (0, False)]
n=7 fields=7 live_boxes=7 boxes=[(6, False), (5, False), (4, False), (3, False), (2, False), (1, False), (0, False)]
case n=1: root/arg live=0, body live=1
case n=1: earlier identity-redex body live=1
case n=2: root/arg live=0, body live=2
case n=2: earlier identity-redex body live=2
case n=3: root/arg live=0, body live=3
case n=3: earlier identity-redex body live=3
case n=4: root/arg live=0, body live=4
case n=4: earlier identity-redex body live=4
case n=5: root/arg live=0, body live=5
case n=5: earlier identity-redex body live=5
case n=6: root/arg live=0, body live=6
case n=6: earlier identity-redex body live=6
case n=7: root/arg live=0, body live=7
case n=7: earlier identity-redex body live=7
````

<a id="out-15"></a>
## second-Case.log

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
'Lab.Walk.real' depends on axioms: [propext, Quot.sound]
'Lab.selector' depends on axioms: [propext, Quot.sound]
<stdin>:1137:2: error: Type mismatch
  bx2 x ?m.25 ?m.26 g false f e
has type
  Walk (a e (a f (bx g false x) ?m.25) ?m.26) (paint e x)
but is expected to have type
  Walk
    (a e (a f (paint g (bx false false x)) (ws (fill (bx false false y)) (ws (lift (fill (bx false false x))) p)))
      (ws (fill (bx false false y)) (ws (lift (fill (bx false false x))) q)))
    (paint e x)
<stdin>:1135:35: error: This simp argument is unused:
  wr_paint

Hint: Omit it from the simp argument list.
  [apply] simp only [ws, lift, fill, ws_paint, paint0]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:1135:44: error: This simp argument is unused:
  paint0

Hint: Omit it from the simp argument list.
  [apply] simp only [ws, lift, fill, ws_paint, wr_paint]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:1143:2: error: Type mismatch
  Walk.L (bx2 y ?m.23 ?m.24 g false f e) ?m.28 ?m.29
has type
  Walk (a ?m.28 (a e (a f (bx g false y) ?m.23) ?m.24) ?m.29) (a ?m.28 (paint e y) ?m.29)
but is expected to have type
  Walk
    (a b
      (a e (a f (paint g (bx false false y)) (ws (fill (bx false false y)) (ws (lift (fill (bx false false x))) p)))
        (ws (fill (bx false false y)) (ws (lift (fill (bx false false x))) q)))
      (ws (fill (bx false false y)) (ws (lift (fill (bx false false x))) (bx d k (wr some (wr some t))))))
    (a b (paint e y) (bx d k t))
<stdin>:1142:35: error: This simp argument is unused:
  wr_paint

Hint: Omit it from the simp argument list.
  [apply] simp only [ws, lift, fill, ws_paint, paint0]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
````

<a id="out-16"></a>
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
'Lab.Walk.real' depends on axioms: [propext, Quot.sound]
'Lab.selector' depends on axioms: [propext, Quot.sound]
'Lab.zeroCell' depends on axioms: [propext, Quot.sound]
'Lab.succCell' depends on axioms: [propext, Quot.sound]
'Lab.read' depends on axioms: [propext]
'Lab.unlift' does not depend on any axioms
'Lab.Clears.after' depends on axioms: [propext, Quot.sound]
'Lab.excludes' depends on axioms: [propext, Quot.sound]
'Lab.PathClears' depends on axioms: [propext, Quot.sound]
'Lab.supplyCost' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lab.noCost' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-17"></a>
## third-Case.log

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
'Lab.Walk.real' depends on axioms: [propext, Quot.sound]
'Lab.selector' depends on axioms: [propext, Quot.sound]
<stdin>:1137:38: error: Invalid argument: Variable `r` is not a proposition or let-declaration
<stdin>:1137:16: error: unsolved goals
case a
A A✝ : Type
a✝² : Bool
a✝¹ a✝ : W A✝
l : ∀ {B C : Type} (f : A✝ → W B) (r : B → C), wr r (ws f a✝¹) = ws (wr r ∘ f) a✝¹
r✝ : ∀ {B C : Type} (f : A✝ → W B) (r : B → C), wr r (ws f a✝) = ws (wr r ∘ f) a✝
B C : Type
f : A✝ → W B
r : B → C
⊢ a a✝² (ws (wr r ∘ f) a✝¹) (wr r (ws f a✝)) = a a✝² (ws (wr r ∘ f) a✝¹) (ws (wr r ∘ f) a✝)
<stdin>:1163:35: error: This simp argument is unused:
  paint0

Hint: Omit it from the simp argument list.
  [apply] simp only [ws, lift, fill, ws_paint, paintBx, subBx, commute, cancel]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
````

<a id="out-18"></a>
## validation.log

````text
Sun Dec 27 09:13:25 UTC 2026
2d6fe3160a8816a06a16f183d0a870122a509a89
8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7
Lean (version 4.33.1, arm64-apple-darwin24.6.0, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
Python 3.12.5
7c1fb9bb27714d08e006796d345c8acbd4b51fa22e254ca4fd729401ad86043c  ../../../TLCA-25-swarm-live/LB/candidate-v2.md
ad1ed73b313234736c96b2500027f011c7485f5bf19717c73a5a87572a045736  ../../../TLCA-25-swarm-live/LB/install_v2.py
0b8af34af0d6f628b9e536da68be2e3b214df8a08f2389e8649a0f950058ae52  ../../../TLCA-25-swarm-live/lean-slot.py
3715306243c094bb6fbaae9650c11fb1943aac21ffa846a2514ee39ef722b08c  $REPO/formal/FrontierResearch.lean
5dd6f4bbe4ba102aae63e49152a19d4776608077fe38c7b25740e4dc4d9bf886  $REPO/notes/resolution/heights.md
cbd6388fc1398c3cf3ba5d1ee2867dc064ff227270d8e57bb450217d084f9e33  $REPO/notes/resolution/padded-minimum.md
8f9d1bd5a1e63aacfcd93001be1fd9808f810cf73bf202c6d461bd01d997deee  ../../20261227-0728/central/Box.lean
a3b06a03c3d9607f8c5662479fa8932f3a7bbc74091f9da4d6d7a58d6de8c24e  ../../20261227-0728/central/Hit.lean
d8436769f0257b951a40c272105b93533b9466e1d247d950364cfdf46f0c0c3b  ../../20261227-0728/central/Step.lean
6b1e2b6d324c91ead0d0792587cd5e49fb6024a1cb4d7f066a2c451bed2d2cd2  ../../20261227-0728/central/Grid.lean
a0cd7ad54e7720a6f653716ba505b494ddf03038776e4721d33258d2a77e34a5  ../../20261227-0728/central/Rank.lean
6f680e345ea400c9fca0551ef22d80dc21a6c54c9693d104a5ea40d59ad8a3a1  ../../20261227-0728/central/Bound.lean
0fc0c28ae9352bfb0d48c4351b8d70b74823b593cee41c1f58c0801eeb8e851c  ../../20261227-0728/central/Right.lean
4a5087f25019fd9c6b5da5bad0e68ee5190a162e073bd7dc0306c069e8588f42  ../../20261227-0728/central/Lift.lean
ec20d4d440d046a3ed57c0a5f3836367b9a488c12367da8700393c7602d648e7  ../../20261227-0728/central/Ports.lean
620a7dfdee862c15a8751dfe338de64f732593cf7f1d9ea484d8a9c699f50459  ../../20261227-0728/central/Witness.lean
'Lab.unlift' does not depend on any axioms
'Lab.Clears.after' depends on axioms: [propext, Quot.sound]
'Lab.excludes' depends on axioms: [propext, Quot.sound]
'Lab.PathClears' depends on axioms: [propext, Quot.sound]
'Lab.supplyCost' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lab.noCost' depends on axioms: [propext, Classical.choice, Quot.sound]
55e775b5a470f552c2f5da31de58b732b9d2f93d0467ceaa862174be91fe5d3d  stdin.lean
    1370 stdin.lean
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
'Lab.Walk.real' depends on axioms: [propext, Quot.sound]
'Lab.selector' depends on axioms: [propext, Quot.sound]
'Lab.zeroCell' depends on axioms: [propext, Quot.sound]
'Lab.succCell' depends on axioms: [propext, Quot.sound]
'Lab.read' depends on axioms: [propext]
'Lab.unlift' does not depend on any axioms
'Lab.Clears.after' depends on axioms: [propext, Quot.sound]
'Lab.excludes' depends on axioms: [propext, Quot.sound]
'Lab.PathClears' depends on axioms: [propext, Quot.sound]
'Lab.supplyCost' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lab.noCost' depends on axioms: [propext, Classical.choice, Quot.sound]
Lean identical PASS
check identical PASS
loop 0 tree flags 1 after fold 0
loop 1 tree flags 2 after fold 0
loop 2 tree flags 3 after fold 0
loop 4 tree flags 5 after fold 0
loop 8 tree flags 9 after fold 0
loop 16 tree flags 17 after fold 0
send T dd 3 exact consumed outputs, live=0
send T id 3 exact consumed outputs, live=0
send F dd 3 exact consumed outputs, live=0
send F id 3 exact consumed outputs, live=0
literal kernel rejections ((1,),) two unforced constants, live=0
literal kernel rejections ((0,),) two unforced constants, live=0
closure observations 1398089
raw identical PASS
input 0 E-marks 0 numeral-marks 0 final marks 0 sample []
input 0 E-marks 0 numeral-marks 1 final marks 0 sample []
input 0 E-marks 1 numeral-marks 0 final marks 4 sample ['', '0', '00']
input 1 E-marks 0 numeral-marks 0 final marks 0 sample []
input 1 E-marks 0 numeral-marks 1 final marks 0 sample []
input 1 E-marks 1 numeral-marks 0 final marks 6 sample ['', '0', '00']
input 3 E-marks 0 numeral-marks 0 final marks 0 sample []
input 3 E-marks 0 numeral-marks 1 final marks 0 sample []
input 3 E-marks 1 numeral-marks 0 final marks 10 sample ['', '0', '00']
input 7 E-marks 0 numeral-marks 0 final marks 0 sample []
input 7 E-marks 0 numeral-marks 1 final marks 0 sample []
input 7 E-marks 1 numeral-marks 0 final marks 18 sample ['', '0', '00']
closure observations 202935
extra identical PASS
marked numeral 0 sites 11 of 11
marked numeral 1 sites 25 of 25
marked numeral 2 sites 39 of 39
marked numeral 7 sites 109 of 109
input 0 both marked, clean successors 0 final marks 4
input 0 both marked, clean successors 1 final marks 0
input 0 both marked, clean successors 2 final marks 0
input 1 both marked, clean successors 0 final marks 6
input 1 both marked, clean successors 1 final marks 0
input 1 both marked, clean successors 2 final marks 0
input 3 both marked, clean successors 0 final marks 10
input 3 both marked, clean successors 1 final marks 0
input 3 both marked, clean successors 2 final marks 0
observations before frame 1 133723
clean S observations 1195012
marked successor observations 1195001
frame number 1 syntax size 2065 one pre-fold root with marked outer successor, zero with clean S, clean fold
observations before frame 2 1786805
clean S observations 3703054
marked successor observations 3703043
frame number 2 syntax size 4128 one pre-fold root with marked outer successor, zero with clean S, clean fold
closure observations 4973133
case n=6: root/arg live=0, body live=6
case n=6: earlier identity-redex body live=6
case n=7: root/arg live=0, body live=7
case n=7: earlier identity-redex body live=7
one root beta and one internal beta retain the live box: PASS (1 box)
two literal pending-index uses retain two independent boxes: PASS (2 boxes)
the boxed erased operator is variable-headed, so it is not a BB birth: PASS
an outer erasing redex can also reach a box-free packet: PASS (0 boxes)
controls PASS
Sun Dec 27 09:13:47 UTC 2026
````
