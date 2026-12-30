# Recorded observations

Historical outputs for coordinator/replay3. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## Brackets.log

````text
'Geometry.Brackets.few' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-2"></a>
## Orbits-alone.fail

````text
<stdin>:8:33: error(lean.unknownIdentifier): Unknown identifier `Move`

Note: It is not possible to treat `Move` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:25:6: error(lean.unknownIdentifier): Unknown identifier `Move`

Note: It is not possible to treat `Move` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:26:6: error(lean.unknownIdentifier): Unknown identifier `Move`

Note: It is not possible to treat `Move` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:33:14: error(lean.unknownIdentifier): Unknown identifier `Grid`

Note: It is not possible to treat `Grid` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:33:29: error(lean.unknownIdentifier): Unknown identifier `Move`

Note: It is not possible to treat `Move` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:33:29: error(lean.unknownIdentifier): Unknown identifier `Move`

Note: It is not possible to treat `Move` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:34:4: error: declaration uses `sorry`
<stdin>:36:31: error(lean.unknownIdentifier): Unknown identifier `Move`

Note: It is not possible to treat `Move` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:38:8: error: Tactic `introN` failed: There are no additional binders or `let` bindings in the goal to introduce

A : Type
i : A
g : sorry
m : maps sorry g
p : sorry
⊢ sorry
<stdin>:53:22: error(lean.unknownIdentifier): Unknown identifier `b.transitive`
<stdin>:53:11: error: Tactic `rcases` failed: `x✝ : Sort u_2` is not an inductive datatype
<stdin>:63:51: error(lean.unknownIdentifier): Unknown identifier `Move`

Note: It is not possible to treat `Move` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:66:25: error(lean.unknownIdentifier): Unknown identifier `b`
<stdin>:74:40: error(lean.invalidField): Invalid field notation: Type of
  u
is not known; cannot resolve field `go`

Hint: Consider replacing the field projection with a call to one of the following:
  • `ByteArray.utf8Decode?.go`
  • `ByteArray.validateUTF8.go`
  • `Fin.induction.go`
  • `Fin.reverseInduction.go`
  • `List.brecOn.go`
  • `List.countP.go`
  • `List.filterMapTR.go`
  • `List.findFinIdx?.go`
  • `List.findIdx.go`
  • `List.findIdx?.go`
  • `List.mapFinIdx.go`
  • `List.mapFinIdxM.go`
  • `List.mapIdx.go`
  • `List.mapIdxM.go`
  • `List.modifyTailIdx.go`
  • `List.range'TR.go`
  • `List.splitAt.go`
  • `List.splitOnP.go`
  • `Nat.brecOn.go`
  • `Nat.div.go`
  • `Nat.modCore.go`
  • `Lean.Name.brecOn.go`
  • `Lean.ParserDescr.brecOn.go`
  • `Lean.RArray.brecOn.go`
  • `Lean.Syntax.brecOn.go`
  • `Lean.Syntax.brecOn_1.go`
  • `Lean.Syntax.brecOn_2.go`
  • `Std.Format.brecOn.go`
  • `Std.IterM.toArray.go`
  • `Std.IterM.toListRev.go`
  • `WellFounded.Nat.fix.go`
  • `String.Slice.Pos.prevAux.go`
  • `Int.Internal.Linear.Expr.brecOn.go`
  • `Int.Internal.Linear.Expr.toPoly'.go`
  • `Int.Internal.Linear.Poly.brecOn.go`
  • `Int.Internal.Linear.Poly.denote'.go`
  • `Lean.Data.AC.Expr.brecOn.go`
  • `Lean.Grind.AC.Expr.brecOn.go`
  • `Lean.Grind.AC.Seq.brecOn.go`
  • `Lean.Grind.CommRing.Expr.brecOn.go`
  • `Lean.Grind.CommRing.Expr.toPolyC.go`
  • `Lean.Grind.CommRing.Expr.toPolyC_nc.go`
  • `Lean.Grind.CommRing.Mon.brecOn.go`
  • `Lean.Grind.CommRing.Mon.denote'.go`
  • `Lean.Grind.CommRing.Mon.denoteAsIntModule.go`
  • `Lean.Grind.CommRing.Mon.mul.go`
  • `Lean.Grind.CommRing.Poly.addConst.go`
  • `Lean.Grind.CommRing.Poly.brecOn.go`
  • `Lean.Grind.CommRing.Poly.combine.go`
  • `Lean.Grind.CommRing.Poly.denote'.go`
  • `Lean.Grind.CommRing.Poly.insert.go`
  • `Lean.Grind.CommRing.Poly.insertC.go`
  • `Lean.Grind.CommRing.Poly.mul.go`
  • `Lean.Grind.CommRing.Poly.mulC.go`
  • `Lean.Grind.CommRing.Poly.mulC_nc.go`
  • `Lean.Grind.CommRing.Poly.mulConst.go`
  • `Lean.Grind.CommRing.Poly.mulConstC.go`
  • `Lean.Grind.CommRing.Poly.mulMon.go`
  • `Lean.Grind.CommRing.Poly.mulMonC.go`
  • `Lean.Grind.CommRing.Poly.mulMonC_nc.go`
  • `Lean.Grind.CommRing.Poly.mulMon_nc.go`
  • `Lean.Grind.CommRing.Poly.mul_nc.go`
  • `Lean.Grind.Linarith.Expr.brecOn.go`
  • `Lean.Grind.Linarith.Expr.toPoly'.go`
  • `Lean.Grind.Linarith.Poly.brecOn.go`
  • `Lean.Grind.Linarith.Poly.denote'.go`
  • `Nat.Internal.Linear.Expr.brecOn.go`
  • `Nat.Internal.Linear.Expr.toPoly.go`
  • `Nat.Internal.Linear.Poly.norm.go`
  • `Nat.Internal.Linear.Poly.toExpr.go`
  • `Nat.Internal.SOM.Expr.brecOn.go`
<stdin>:75:19: error(lean.invalidField): Invalid field notation: Type of
  v
is not known; cannot resolve field `go`

Hint: Consider replacing the field projection with a call to one of the following:
  • `ByteArray.utf8Decode?.go`
  • `ByteArray.validateUTF8.go`
  • `Fin.induction.go`
  • `Fin.reverseInduction.go`
  • `List.brecOn.go`
  • `List.countP.go`
  • `List.filterMapTR.go`
  • `List.findFinIdx?.go`
  • `List.findIdx.go`
  • `List.findIdx?.go`
  • `List.mapFinIdx.go`
  • `List.mapFinIdxM.go`
  • `List.mapIdx.go`
  • `List.mapIdxM.go`
  • `List.modifyTailIdx.go`
  • `List.range'TR.go`
  • `List.splitAt.go`
  • `List.splitOnP.go`
  • `Nat.brecOn.go`
  • `Nat.div.go`
  • `Nat.modCore.go`
  • `Lean.Name.brecOn.go`
  • `Lean.ParserDescr.brecOn.go`
  • `Lean.RArray.brecOn.go`
  • `Lean.Syntax.brecOn.go`
  • `Lean.Syntax.brecOn_1.go`
  • `Lean.Syntax.brecOn_2.go`
  • `Std.Format.brecOn.go`
  • `Std.IterM.toArray.go`
  • `Std.IterM.toListRev.go`
  • `WellFounded.Nat.fix.go`
  • `String.Slice.Pos.prevAux.go`
  • `Int.Internal.Linear.Expr.brecOn.go`
  • `Int.Internal.Linear.Expr.toPoly'.go`
  • `Int.Internal.Linear.Poly.brecOn.go`
  • `Int.Internal.Linear.Poly.denote'.go`
  • `Lean.Data.AC.Expr.brecOn.go`
  • `Lean.Grind.AC.Expr.brecOn.go`
  • `Lean.Grind.AC.Seq.brecOn.go`
  • `Lean.Grind.CommRing.Expr.brecOn.go`
  • `Lean.Grind.CommRing.Expr.toPolyC.go`
  • `Lean.Grind.CommRing.Expr.toPolyC_nc.go`
  • `Lean.Grind.CommRing.Mon.brecOn.go`
  • `Lean.Grind.CommRing.Mon.denote'.go`
  • `Lean.Grind.CommRing.Mon.denoteAsIntModule.go`
  • `Lean.Grind.CommRing.Mon.mul.go`
  • `Lean.Grind.CommRing.Poly.addConst.go`
  • `Lean.Grind.CommRing.Poly.brecOn.go`
  • `Lean.Grind.CommRing.Poly.combine.go`
  • `Lean.Grind.CommRing.Poly.denote'.go`
  • `Lean.Grind.CommRing.Poly.insert.go`
  • `Lean.Grind.CommRing.Poly.insertC.go`
  • `Lean.Grind.CommRing.Poly.mul.go`
  • `Lean.Grind.CommRing.Poly.mulC.go`
  • `Lean.Grind.CommRing.Poly.mulC_nc.go`
  • `Lean.Grind.CommRing.Poly.mulConst.go`
  • `Lean.Grind.CommRing.Poly.mulConstC.go`
  • `Lean.Grind.CommRing.Poly.mulMon.go`
  • `Lean.Grind.CommRing.Poly.mulMonC.go`
  • `Lean.Grind.CommRing.Poly.mulMonC_nc.go`
  • `Lean.Grind.CommRing.Poly.mulMon_nc.go`
  • `Lean.Grind.CommRing.Poly.mul_nc.go`
  • `Lean.Grind.Linarith.Expr.brecOn.go`
  • `Lean.Grind.Linarith.Expr.toPoly'.go`
  • `Lean.Grind.Linarith.Poly.brecOn.go`
  • `Lean.Grind.Linarith.Poly.denote'.go`
  • `Nat.Internal.Linear.Expr.brecOn.go`
  • `Nat.Internal.Linear.Expr.toPoly.go`
  • `Nat.Internal.Linear.Poly.norm.go`
  • `Nat.Internal.Linear.Poly.toExpr.go`
  • `Nat.Internal.SOM.Expr.brecOn.go`
<stdin>:76:20: error(lean.invalidField): Invalid field notation: Type of
  v
is not known; cannot resolve field `go`

Hint: Consider replacing the field projection with a call to one of the following:
  • `ByteArray.utf8Decode?.go`
  • `ByteArray.validateUTF8.go`
  • `Fin.induction.go`
  • `Fin.reverseInduction.go`
  • `List.brecOn.go`
  • `List.countP.go`
  • `List.filterMapTR.go`
  • `List.findFinIdx?.go`
  • `List.findIdx.go`
  • `List.findIdx?.go`
  • `List.mapFinIdx.go`
  • `List.mapFinIdxM.go`
  • `List.mapIdx.go`
  • `List.mapIdxM.go`
  • `List.modifyTailIdx.go`
  • `List.range'TR.go`
  • `List.splitAt.go`
  • `List.splitOnP.go`
  • `Nat.brecOn.go`
  • `Nat.div.go`
  • `Nat.modCore.go`
  • `Lean.Name.brecOn.go`
  • `Lean.ParserDescr.brecOn.go`
  • `Lean.RArray.brecOn.go`
  • `Lean.Syntax.brecOn.go`
  • `Lean.Syntax.brecOn_1.go`
  • `Lean.Syntax.brecOn_2.go`
  • `Std.Format.brecOn.go`
  • `Std.IterM.toArray.go`
  • `Std.IterM.toListRev.go`
  • `WellFounded.Nat.fix.go`
  • `String.Slice.Pos.prevAux.go`
  • `Int.Internal.Linear.Expr.brecOn.go`
  • `Int.Internal.Linear.Expr.toPoly'.go`
  • `Int.Internal.Linear.Poly.brecOn.go`
  • `Int.Internal.Linear.Poly.denote'.go`
  • `Lean.Data.AC.Expr.brecOn.go`
  • `Lean.Grind.AC.Expr.brecOn.go`
  • `Lean.Grind.AC.Seq.brecOn.go`
  • `Lean.Grind.CommRing.Expr.brecOn.go`
  • `Lean.Grind.CommRing.Expr.toPolyC.go`
  • `Lean.Grind.CommRing.Expr.toPolyC_nc.go`
  • `Lean.Grind.CommRing.Mon.brecOn.go`
  • `Lean.Grind.CommRing.Mon.denote'.go`
  • `Lean.Grind.CommRing.Mon.denoteAsIntModule.go`
  • `Lean.Grind.CommRing.Mon.mul.go`
  • `Lean.Grind.CommRing.Poly.addConst.go`
  • `Lean.Grind.CommRing.Poly.brecOn.go`
  • `Lean.Grind.CommRing.Poly.combine.go`
  • `Lean.Grind.CommRing.Poly.denote'.go`
  • `Lean.Grind.CommRing.Poly.insert.go`
  • `Lean.Grind.CommRing.Poly.insertC.go`
  • `Lean.Grind.CommRing.Poly.mul.go`
  • `Lean.Grind.CommRing.Poly.mulC.go`
  • `Lean.Grind.CommRing.Poly.mulC_nc.go`
  • `Lean.Grind.CommRing.Poly.mulConst.go`
  • `Lean.Grind.CommRing.Poly.mulConstC.go`
  • `Lean.Grind.CommRing.Poly.mulMon.go`
  • `Lean.Grind.CommRing.Poly.mulMonC.go`
  • `Lean.Grind.CommRing.Poly.mulMonC_nc.go`
  • `Lean.Grind.CommRing.Poly.mulMon_nc.go`
  • `Lean.Grind.CommRing.Poly.mul_nc.go`
  • `Lean.Grind.Linarith.Expr.brecOn.go`
  • `Lean.Grind.Linarith.Expr.toPoly'.go`
  • `Lean.Grind.Linarith.Poly.brecOn.go`
  • `Lean.Grind.Linarith.Poly.denote'.go`
  • `Nat.Internal.Linear.Expr.brecOn.go`
  • `Nat.Internal.Linear.Expr.toPoly.go`
  • `Nat.Internal.Linear.Poly.norm.go`
  • `Nat.Internal.Linear.Poly.toExpr.go`
  • `Nat.Internal.SOM.Expr.brecOn.go`
<stdin>:76:30: error(lean.invalidField): Invalid field notation: Type of
  u
is not known; cannot resolve field `go`

Hint: Consider replacing the field projection with a call to one of the following:
  • `ByteArray.utf8Decode?.go`
  • `ByteArray.validateUTF8.go`
  • `Fin.induction.go`
  • `Fin.reverseInduction.go`
  • `List.brecOn.go`
  • `List.countP.go`
  • `List.filterMapTR.go`
  • `List.findFinIdx?.go`
  • `List.findIdx.go`
  • `List.findIdx?.go`
  • `List.mapFinIdx.go`
  • `List.mapFinIdxM.go`
  • `List.mapIdx.go`
  • `List.mapIdxM.go`
  • `List.modifyTailIdx.go`
  • `List.range'TR.go`
  • `List.splitAt.go`
  • `List.splitOnP.go`
  • `Nat.brecOn.go`
  • `Nat.div.go`
  • `Nat.modCore.go`
  • `Lean.Name.brecOn.go`
  • `Lean.ParserDescr.brecOn.go`
  • `Lean.RArray.brecOn.go`
  • `Lean.Syntax.brecOn.go`
  • `Lean.Syntax.brecOn_1.go`
  • `Lean.Syntax.brecOn_2.go`
  • `Std.Format.brecOn.go`
  • `Std.IterM.toArray.go`
  • `Std.IterM.toListRev.go`
  • `WellFounded.Nat.fix.go`
  • `String.Slice.Pos.prevAux.go`
  • `Int.Internal.Linear.Expr.brecOn.go`
  • `Int.Internal.Linear.Expr.toPoly'.go`
  • `Int.Internal.Linear.Poly.brecOn.go`
  • `Int.Internal.Linear.Poly.denote'.go`
  • `Lean.Data.AC.Expr.brecOn.go`
  • `Lean.Grind.AC.Expr.brecOn.go`
  • `Lean.Grind.AC.Seq.brecOn.go`
  • `Lean.Grind.CommRing.Expr.brecOn.go`
  • `Lean.Grind.CommRing.Expr.toPolyC.go`
  • `Lean.Grind.CommRing.Expr.toPolyC_nc.go`
  • `Lean.Grind.CommRing.Mon.brecOn.go`
  • `Lean.Grind.CommRing.Mon.denote'.go`
  • `Lean.Grind.CommRing.Mon.denoteAsIntModule.go`
  • `Lean.Grind.CommRing.Mon.mul.go`
  • `Lean.Grind.CommRing.Poly.addConst.go`
  • `Lean.Grind.CommRing.Poly.brecOn.go`
  • `Lean.Grind.CommRing.Poly.combine.go`
  • `Lean.Grind.CommRing.Poly.denote'.go`
  • `Lean.Grind.CommRing.Poly.insert.go`
  • `Lean.Grind.CommRing.Poly.insertC.go`
  • `Lean.Grind.CommRing.Poly.mul.go`
  • `Lean.Grind.CommRing.Poly.mulC.go`
  • `Lean.Grind.CommRing.Poly.mulC_nc.go`
  • `Lean.Grind.CommRing.Poly.mulConst.go`
  • `Lean.Grind.CommRing.Poly.mulConstC.go`
  • `Lean.Grind.CommRing.Poly.mulMon.go`
  • `Lean.Grind.CommRing.Poly.mulMonC.go`
  • `Lean.Grind.CommRing.Poly.mulMonC_nc.go`
  • `Lean.Grind.CommRing.Poly.mulMon_nc.go`
  • `Lean.Grind.CommRing.Poly.mul_nc.go`
  • `Lean.Grind.Linarith.Expr.brecOn.go`
  • `Lean.Grind.Linarith.Expr.toPoly'.go`
  • `Lean.Grind.Linarith.Poly.brecOn.go`
  • `Lean.Grind.Linarith.Poly.denote'.go`
  • `Nat.Internal.Linear.Expr.brecOn.go`
  • `Nat.Internal.Linear.Expr.toPoly.go`
  • `Nat.Internal.Linear.Poly.norm.go`
  • `Nat.Internal.Linear.Poly.toExpr.go`
  • `Nat.Internal.SOM.Expr.brecOn.go`
<stdin>:77:20: error(lean.unknownIdentifier): Unknown identifier `fresh`
<stdin>:77:9: error: Tactic `rcases` failed: `x✝ : Prop` is not an inductive datatype
<stdin>:85:19: error(lean.unknownIdentifier): Unknown identifier `Move`

Note: It is not possible to treat `Move` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:95:13: error(lean.unknownIdentifier): Unknown identifier `b.hor`
<stdin>:94:60: error: unsolved goals
A : Type
o : List A
p : sorry
e : o.Nodup
h : sorry
k : sorry
⊢ (List.map sorry (List.map sorry o)).Perm (List.map sorry (List.map sorry o))
<stdin>:105:8: error: declaration uses `sorry`
<stdin>:115:8: error: declaration uses `sorry`
<stdin>:130:40: error: typeclass instance problem is stuck
  Membership A (?m.8 j)

Note: Lean will not try to resolve this typeclass instance problem because the second type argument to `Membership` contains metavariables. This argument must be fully determined before Lean will try to resolve the typeclass.

Hint: Adding type annotations and supplying implicit arguments to functions can give Lean more information for typeclass resolution. For example, if you have a variable `x` that you intend to be a `Nat`, but Lean reports it as having an unresolved type like `?m`, replacing `x` with `(x : Nat)` can get typeclass resolution un-stuck.
<stdin>:145:28: error(lean.unknownIdentifier): Unknown identifier `clean`
<stdin>:145:9: error: Tactic `rcases` failed: `x✝ : ?m.5` is not an inductive datatype
'Geometry.Brackets.unlimited' depends on axioms: [sorryAx]
````

<a id="out-3"></a>
## Orbits.log

````text
'Geometry.Brackets.few' depends on axioms: [propext, Classical.choice, Quot.sound]
'Geometry.Brackets.unlimited' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-4"></a>
## Pins.log

````text
'Geometry.Pins.outside' depends on axioms: [propext, Classical.choice, Quot.sound]
'Geometry.Pins.advance' depends on axioms: [propext, Quot.sound]
'Geometry.Pins.numbered' depends on axioms: [propext, Classical.choice, Quot.sound]
'Geometry.Pins.emptyRight' depends on axioms: [propext, Quot.sound]
'Geometry.Pins.allSame' does not depend on any axioms
````

<a id="out-5"></a>
## Prefix.log

````text
'Geometry.Prefix.twig' depends on axioms: [propext, Classical.choice, Quot.sound]
'Geometry.Prefix.shorten' depends on axioms: [propext, Classical.choice, Quot.sound]
'Geometry.Prefix.read' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-6"></a>
## Reuse.log

````text
'Geometry.Reuse.Plan.allPar' does not depend on any axioms
'Geometry.Reuse.Match.actual' depends on axioms: [propext, Quot.sound]
'Geometry.Reuse.Match.reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Geometry.Reuse.preserved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Geometry.Reuse.transmit' depends on axioms: [propext, Quot.sound]
'Geometry.Reuse.restore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Geometry.Reuse.askOpen' depends on axioms: [propext, Classical.choice, Quot.sound]
'Geometry.Reuse.everyVisit' depends on axioms: [propext, Quot.sound]
'Geometry.Reuse.Match.unique' depends on axioms: [propext]
'Geometry.Reuse.Match.strict' depends on axioms: [propext, Quot.sound]
'Geometry.Reuse.pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'Geometry.Reuse.Test.advance' depends on axioms: [propext, Quot.sound]
'Geometry.Reuse.Test.openMatch' depends on axioms: [propext, Classical.choice, Quot.sound]
'Geometry.Reuse.progression' depends on axioms: [propext, Quot.sound]
````

<a id="out-7"></a>
## Separate.log

````text
'Geometry.Scalar.firstCut' depends on axioms: [propext, Quot.sound]
'Geometry.Scalar.separate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Geometry.Scalar.avoided' depends on axioms: [propext, Classical.choice, Quot.sound]
'Geometry.Scalar.infinite' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-8"></a>
## control.log

````text
'OrbitCheck.onePrefix' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-9"></a>
## fresh.log

````text
TwoAudit.freshApp {A : Type} (m : T A) (v : T (Option A)) (h : Red ((ren some m).app (var none)) v) :
  Red m v.lam ∨ ∃ n, Red m n ∧ v = (ren some n).app (var none)
'TwoAudit.freshApp' depends on axioms: [propext, Quot.sound]
````

<a id="out-10"></a>
## height-two.log

````text
'ActionCheck.compose' depends on axioms: [propext]
'ActionCheck.reversePrepared' depends on axioms: [propext, Quot.sound]
'ActionCheck.zeroOuter' depends on axioms: [propext, Quot.sound]
'ActionCheck.second' depends on axioms: [propext, Quot.sound]
'ActionCheck.wrongRow' does not depend on any axioms
````

<a id="out-11"></a>
## parity.log

````text
theorem RotationAudit.onePath : ∀ {α : Type} (back : α → α) (color : α → Bool),
  (∀ (a : α), color (back a) = !color a) → ∀ (t : Nat) (a b : α), run back t a = run back (t + 1) b → a ≠ b :=
fun {α} back color flip t a b sameOrigin eq =>
  Eq.ndrec (motive := fun b => run back t a = run back (t + 1) b → False)
    (fun sameOrigin =>
      have bad := congrArg color sameOrigin;
      id
        (fun bad =>
          Bool.casesOn (motive := fun t_1 => color (run back t a) = t_1 → False) (color (run back t a))
            (fun h =>
              Eq.ndrec (motive := fun x => color (run back t a) = x → False)
                (fun h =>
                  False.elim
                    (Eq.mp
                      (Eq.trans (congr (congrArg Eq h) (Eq.trans (congrArg not h) Bool.not_false)) Bool.false_eq_true)
                      (Eq.mp (congrArg (fun _a => color (run back t a) = _a) (flip (run back t a))) bad)))
                (Eq.symm h) (Eq.refl (color (run back t a))))
            (fun h =>
              Eq.ndrec (motive := fun x => color (run back t a) = x → False)
                (fun h =>
                  False.elim
                    (Eq.mp
                      (Eq.trans (congr (congrArg Eq h) (Eq.trans (congrArg not h) Bool.not_true)) Bool.true_eq_false)
                      (Eq.mp (congrArg (fun _a => color (run back t a) = _a) (flip (run back t a))) bad)))
                (Eq.symm h) (Eq.refl (color (run back t a))))
            (Eq.refl (color (run back t a))))
        bad)
    eq sameOrigin
theorem RotationAudit.ceiling : ∀ (L h X t : Nat),
  h + t ≤ L → 1 ≤ h → X ≤ h → 1 + min (L - 1) (min (h - 1) X) ≤ X → X = h ∧ run (fun a => min L (a + 1)) t X = h + t :=
fun L h X t bound pos above below =>
  have e := Decidable.byContradiction fun a => ceiling._proof_1_1 L h X t bound pos above below a;
  ⟨e,
    Nat.recAux (motive := fun t => h + t ≤ L → run (fun a => min L (a + 1)) t X = h + t) (fun bound => e)
      (fun t ih bound =>
        Eq.mpr (id (congrArg (fun _a => _a = h + (t + 1)) (run.eq_2 (fun a => min L (a + 1)) X t)))
          (Eq.mpr
            (id
              (congrArg (fun _a => min L (_a + 1) = h + (t + 1))
                (ih (Decidable.byContradiction fun a => ceiling._proof_1_5 L h X e t bound a))))
            (Decidable.byContradiction fun a => ceiling._proof_1_6 L h X e t bound a)))
      t bound⟩
'RotationAudit.onePath' depends on axioms: [propext]
'RotationAudit.ceiling' depends on axioms: [propext, Quot.sound]
````

<a id="out-12"></a>
## trace.log

````text
REJECT capture v by h
PASS one step 239 nodes {'out': 5, 'O': 78, 'A': 78, 'B': 78}
outside [('', '000bbb01bbb1'), ('0', '000bbb01bbb10'), ('00', '000bbb01bbb100'), ('1', '000bbb01bbb11'), ('1b', '000bbb01bbb11b')]
REJECT stop at substituted variable instead of root
REJECT inert suffix to other identical D
REJECT one address bit shifted at spine root
REJECT capture v by h
PASS t=1..4 consecutive terminal pairs, including root, all descendants
Different paths overlap at B: long 000 gives short 01, long 01 gives long 01
REJECT off-by-one extra return
````
