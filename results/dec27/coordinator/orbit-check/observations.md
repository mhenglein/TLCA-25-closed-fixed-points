# Recorded observations

Historical outputs for coordinator/orbit-check. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## control-parse.log

````text
<stdin>:10:5: error: unexpected token 'prefix'; expected '_' or identifier
<stdin>:10:13: error: unexpected token '∀'; expected prec
<stdin>:19:66: error: unexpected identifier; expected ':'
<stdin>:25:79: error: unexpected identifier; expected ':'
<stdin>:26:14: error(lean.unknownIdentifier): Unknown constant `onePrefix`
````

<a id="out-2"></a>
## control.log

````text
'OrbitCheck.onePrefix' depends on axioms: [propext, Classical.choice, Quot.sound]
````
