# Recorded observations

Historical outputs for coordinator/replay/R4. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## compare.log

````text
MATCH 11 raw terms
MATCH left 8 rounds, all marks and endpoints
MATCH right 18 rounds, all marks and endpoints
````

<a id="out-2"></a>
## replay.log

````text
REJECT same syntax, swapped uses wrong source/use
REJECT closed, j shifted to r wrong residual
REJECT off-by-one index wrong position
REJECT accept threshold equality wrong threshold verdict
REJECT two supplies at once new redex
PASS {'heads': [1, 1], 'left': [1, 1, 1, 1, 251, 1, 2, 2], 'right': [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], 'key': [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]}
cost 36 slots 0/1: 35 pass, 36 reject
common endpoint 4c71855276bab056e39b58e3fd6dca2f731bb785de6afb609d14e794b4ee4b59
````
