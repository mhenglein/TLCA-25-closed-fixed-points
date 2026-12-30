# Evidence and scope of the eight-reading test

27 December 2026. Main 2d6fe3160a8816a06a16f183d0a870122a509a89, formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. No repository path. See plan.md, statement.md and eight.md. Comparison with #150/8110313412 and #150/8110099513 is in the opening of the argument. All uses of the statement below retain its hypotheses.

The independent reviewer on #150/8111207736 recorded UNKNOWN before reading the proof, then conditional PASS after checking the maps of token positions and the count. I read the report, verified the inputs from the project root and outputs from the review folder and separately replayed the final named-variable control. The first hash command on the review inputs was run from the wrong working directory and missed its three relative paths. Repeating at the repository root passed all 20. Earlier failed harness variants retained by the reviewer include confusing the first pending application with the old slot, then confusing dormant copies with the active s s.

## Direct checks

Python 3.12.5 with assertions, -B. Use the private folders defined by these shell variables. P is the project root, LIVE is the S26-2040 live folder. From P, check the hashes in inputs.sha256 and ../dates-review/inputs.sha256 (the second list has three relative dependencies). From the private folders themselves check eight.sha256 and ../dates-review/outputs.sha256.

    cd "$LIVE/C0/birth-round"
    export PYTHONPATH="$LIVE/C0/word-chain:$P/experiments/resolution"
    nice -n 16 python3.12 -B fan.py 1 2 3 8 9 12
    nice -n 16 python3.12 -B costTest.py
    nice -n 16 python3.12 -B decode.py
    PYTHONPATH="$P/experiments/resolution" nice -n 16 python3.12 -B ../dates-review/named.py

all.txt covers each exact indicated slot count, with both labelled endpoints for every reading and unlabelled parallel checks. clock-check.txt covers guard deferral and parallel t, arbitrary high labels at W and at the application in D, an actual high label at that application and a failure of a tempting general degree shortcut. The debugging attempts corrected the bound index under two extra binders, relocated the old slot when leaving guards or paying t, and used the third iteration when comparing the repeated right copy. In D D with D=λx.(λy.x x) I, the y operator of the right D recurs unchanged after that D becomes the operator. Its R is already present in the next y application, despite fresh distinct source letters. This defeats the proposed general shortcut, not the eight-reading test.

decoded.txt covers 32 decorated literal P starts, cut a=0,...,7 and seeds 1000a+s, s=1,...,4, five backward decodings each. Labels are synthetic probes of correctness including large decoys. Calendar checks separately mark actual operator letters in direct openings at eight offsets through the ninth start. The named-variable replay independently obtains the second date 16 for prearranged dates 8,16,101,1001, both on clean input and with arbitrary high labels including large false candidates. The slot constructions and replays use the finite list filler. They do not execute the installation.

## Lean

    nice -n 16 python3.12 -B "$LIVE/lean-slot.py" < Clock.lean
    nice -n 16 python3.12 -B "$LIVE/lean-slot.py" < ReadDate.lean

The private shared slot checks the existing library from formal with Lean 4.33.1, lake env lean -DwarningAsError=true -j1 --stdin. The retained successful logs are c3.log and w4.log. Draft errors involved a reserved Lean word, a missing name for reflexivity and a binder name lost in cases. The final axiom reports contain only propext, Quot.sound and where applicable Classical.choice. No sorry or project builds.

Clock.lean checks the height calculation for arbitrary parallel beta with nonnegative heights at each node, and the ordering, minimum separation and growth arithmetic given the word inclusions. In ReadDate.lean each bracket has a stored height and an arbitrary date. New brackets use the actual top-level height of their contents. Parts.decoded needs only equal lengths for the two copies of f. Its arbitrary prefixes and suffixes deliberately assume no equality of the other dates or histories beyond the necessary shape and upper bounds. It uses the last R of grade ≥14 instead of the equivalent largest in s. The input word in Host may be any interval containing the paid bracket with trailing height ≤14. ReadDate.disjoint proves equality of the starting cut and the opening ordinal for two such descriptions of the same host. The second starting date in Run is supplied, as are the time and shape facts at earlier brackets. Read back against eight.md §§1-3. This does not formalize residual cubes, those date premises, the installation or the minimum. The independent reviewer covered the ordinary proof separately and did not verify ReadDate.lean.

## Remaining implication

Large inputs can be produced by rapid vertical copying. No inference here says that eight protected histories are impossible there. In particular late marks on a common node do not by themselves refute the cap theorem, and the reverse order for wider pairs of second starts has not been decided. A decisive next test is to compare the cost of retaining the distinct histories with the cost of the projected vertical steps, including copies inside different closed zeros. No repository integration, publication or scoreboard update. Release this private scope with the issue handoff.
