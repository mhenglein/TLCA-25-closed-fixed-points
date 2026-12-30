# Test.lean

Historical Lean input for coordinator/neutral-command. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.UniformViews.Expose

/- Does specializing both halves to the same normal form force the
   selector to demand a supplied input? Check the demand inference on
   finite terms and the normal-form lifting used for interrupted packets.
   This does not formalize the numeric installation or solve TLCA 25. -/
namespace Access
open FrontierResearch FrontierResearch.T FrontierResearch.Factor
open FrontierResearch.UniformViews FrontierResearch.WeakHead
open FrontierResearch.Probes
open FrontierResearch.UniformViews.Spine
set_option autoImplicit false
local infixl:70 " •ₐ " => T.app
variable {A C E : Type} {m n t u p k : T A} {x : A} {i j : Nat}
variable {X Y P B : Closed}

#check subRed
#check subSub
#check subRen
#check renAsSub
#check renSub
#check subId
#check contractSub
#check Par.mono
#check Par.subst
#check Par.same
#check Par.refl
#check Par.lam
#check Red.step
#check closedIn
#check closedInSub
#check Beta.subst
#check Beta.app
#check Beta.lam
#check churchRosser
#check closedSub
#check up
#check plug
#check normalRigid
#check Factor.Rigid.red
#check WeakHead.factor
#print FrontierResearch.WeakHead.Inner
#check FrontierResearch.T.Zero
#check FrontierResearch.T.Beta
#print FrontierResearch.T.up
#print FrontierResearch.T.plug

```
