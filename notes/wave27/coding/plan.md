# W27 coding lane

This directory is the original plan for the unconventional finite-bound
test.  The question is whether a sound partial computable upper-bound
procedure, total on every finite fixed-point count, can be diagonalized by a
single halting-gated operator without assuming that the gate terminates.

`gate_switch.py` is a bounded syntax control.  It instantiates six small
contexts with an unsolvable non-halting payload and a terminating halting
payload.  It uses the repository's pure-β reducer under binders.  The output
is diagnostic only.  Cone exhaustion is not a proof of β-inequivalence and a
bounded head result is not a global fixed-point count.

The current result is recorded in [the report](report.md).
