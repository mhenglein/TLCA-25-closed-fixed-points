# Verification scope


## Repeat the local checks


From this directory use (cd anchor && bash replay-all.sh). This checks all four Lean outputs via the two-slot helper and compares deterministic test outputs byte for byte. It expects source versions exactly as recorded, including an unchanged checkout. The original first pass and rerun matched. In transport run python3.12 -IB transport_model.py and python3.12 ../../../TLCA-25-swarm-live/lean-slot.py < private.lean. In budget run python3.12 -IB cube_obstacle.py. Neither auxiliary model is an example of a minimizing trial. See the reports for the obsolete control interpretation and its correction.

The budget worker corrected “opens” to “creates” in the report but initially omitted that wording fix in the program's print string. After release the coordinator preserved the original as budget/original.py and adjusted only the final message in budget/cube_obstacle.py. Both scripts end at the same newly created P. See budget-original.log and budget-check.log.
