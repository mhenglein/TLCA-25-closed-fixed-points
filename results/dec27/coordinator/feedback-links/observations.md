# Recorded observations

Historical outputs for coordinator/feedback-links. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## import.log

````text
<stdin>:32:22: error(lean.unknownIdentifier): Unknown identifier `Shorten.binder`
<stdin>:32:9: error: Tactic `rcases` failed: `x✝ : ?m.27` is not an inductive datatype
'FrontierResearch.FeedbackLinks.shift' depends on axioms: [propext, Quot.sound]
'FrontierResearch.FeedbackLinks.different' depends on axioms: [sorryAx]
````

<a id="out-2"></a>
## lean.log

````text
'FrontierResearch.FeedbackLinks.shift' depends on axioms: [propext, Quot.sound]
'FrontierResearch.FeedbackLinks.different' depends on axioms: [propext, Quot.sound]
````

<a id="out-3"></a>
## rename.log

````text
<stdin>:43:44: error(lean.invalidField): Invalid field `rename`: The environment does not contain `Function.rename`, so it is not possible to project the field `rename` from an expression
  h
of type `Par t ?m.1561 → ?m.1561 = t`
<stdin>:47:46: error(lean.invalidField): Invalid field `rename`: The environment does not contain `Function.rename`, so it is not possible to project the field `rename` from an expression
  r
of type `Par d ?m.1697 → ?m.1697 = d`
'FrontierResearch.FeedbackLinks.shift' depends on axioms: [propext, Quot.sound]
'FrontierResearch.FeedbackLinks.different' depends on axioms: [propext, sorryAx, Quot.sound]
````

<a id="out-4"></a>
## scoping.log

````text
<stdin>:40:31: error: unsolved goals
case lam.app.app.var.var
d : Closed
r : Rigid d
one : Rigid ident
two : Rigid dd
t : Closed
h : Rigid t
p✝ : T (Option Empty)
l : Par (var none ·ₗ ren some M ·ₗ var none ·ₗ ren some d ·ₗ ren some t) p✝
⊢ (p✝ ·ₗ (var none ·ₗ var none)).lam = B d t
<stdin>:41:8: error: No goals to be solved
'FrontierResearch.FeedbackLinks.shift' depends on axioms: [propext, Quot.sound]
'FrontierResearch.FeedbackLinks.different' depends on axioms: [propext, sorryAx, Quot.sound]
````
