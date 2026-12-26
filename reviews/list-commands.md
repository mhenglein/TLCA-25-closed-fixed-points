# Review of powers, waits and commands

26 December 2026. [Research scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8104046025) · [Integration](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/140#issuecomment-8104048572) · [Base 779e976](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/779e9762f19ac47d5ebc4315a6453ad8c396325a).

## Verdict and scope

The independent readings of the [upper bound obstruction](../notes/resolution/finite-bounds.md),
[fixed surrounding programs](../notes/resolution/waiting-switches.md),
[six-binder delay and general outer program](../notes/resolution/list-commands.md)
passed as ordinary arguments. The last note includes further deductions
from the readers. The first and last conditions on an external
procedure are different. Correctness when both the count and an
answer are finite is compatible with leaving some inputs unanswered.
In particular the proofs do not rule out a procedure required to
answer on every finite input and allowed to diverge elsewhere.
The possibility of a finite count greater than one is open.

The initial readings used the following draft SHA-256 digests, in
order of logical dependency. The evidence below describes the checks
on the revised statements and the separate source inputs.

```text
c0d74745a277129424be02351aa150335726dac19df2d764d9f50f61772e1e2e  powers
9ac8da24eabc7c630c801d78007ceef41a0fab56cc8f83a2841d3383f30d2730  surrounding programs
5e0d92995f9a72e65df4ed035fd3d1017f6d8f12f1d34380d44b3573eb9bfb57  outer pair
6cbf48bfa68489662e7d2506ba708ad2987e1d7c3c9541834751df77bb510d9b  arbitrary outer program
```

## Attempts to break the proofs

1. **Coverage.** A list of observations rarely identifies a closed
   term. Here X = D(R X) is the missing reconstruction equation.
   At length zero it forces D(I). At period dividing d the list uses
   the (d−1)st iterate. This part is independent of root activity.
   For the common tree, the cut is on a reduct of the open body.
   A bound on that whole template would have to terminate even at
   an infinite row. Testing it only at finite counts would change
   the argument.

2. **Wait and response.** Inequality with the chosen point is a
   hypothesis supplied by the two fixed witnesses. The procedure
   never tries to recognize inequality. Substitute under the binder
   in the second law, keeping its variable free. Substituting at one
   closed argument would give only another fixed-point equation.
   Read the coinciding marks in the original endpoint. Replacing
   by cofinal clean stages is used only in the contradiction when
   no marks coincide.

3. **Open prefix.** If the left comparison starts at an arbitrary
   reduct of the entire closed input, price zero says nothing.
   Work only in the selector or in a term with the current input
   still free. At a command read the complete operand stack,
   including appended arguments. Each selected operand is open in
   at most that one name. At the final head x all the free work
   still lies in its argument. During the delay that argument may
   work in every paid round. The next comparison must therefore
   admit such a residual.

4. **No leading binder.** In the six-binder form with
   Q w = ⟨F(w K),I⟩ at a literal lambda, the output after supplying
   the selector has a permanent lambda root. This argument alone
   cannot apply to arbitrary Q. Reserve h guards. A whole late
   argument at an early root acquires a proper zero operator in h
   rounds, before all initial guards can have disappeared. For a
   mark inside the selector do the same work first. At a fresh input
   the current command spine cannot be closed. An inner mark of
   matching arity cannot occupy a proper prefix of that spine,
   since its operator can reach a stage with no proper closed zero
   subterm. The fresh-variable argument is needed to exclude the
   whole spine. The reserve costs h on each side, hence g > 3h.

5. **Promises.** A command that must output arbitrary syntax can be
   asked to return a specific good wait. A numerical interface need
   only handle its advertised answers. A fixed lambda decoder
   realizing just two successful list lengths is enough for the
   obstruction on *closed commands*. In the index version the
   decoder on the special pair of signals is an extra hypothesis.
   In the one-recovery criterion, the observation of the original
   operator is open at every input. Merely agreeing on its fixed
   points gives no such estimate.

## Lean inputs

At the base above use the built library under `formal/`. Save each
linked fenced block verbatim, ending with one LF. Check each published
SHA-256 before use. From `formal/` the command for each file is

```sh
LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin < "$file"
```

For Reply supply `cat Guard.lean Reply.lean` through the same command
on stdin. The original attempt at a standalone Reply lacked the
definitions from Guard. The combined input passes. The other seven
checks are independent inputs. All eight replays of the downloaded
sources passed at Lean 4.33.1. The 24 distinct declarations with
axiom reports use subsets of propext, Quot.sound and Classical.choice.

**[Powers and waiting](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8104069377)**

* Trays implements the list, inverse and period calculation in actual
  syntax. Cut proves strict comparison under the lambda and infinitude
  at an arbitrary zero under the nonconstancy hypothesis. Inspect
  Trays.shell, TraysCut.body and Shorten.fn. Both definitions give
  λx z.Q(z(R x)).
* Guard proves the mixed case and all label comparisons under the
  zero, gap and strict reading hypotheses at arity one. Reply checks
  the binder calculation, the common term realizing the output
  operation, and invariance under changes of spelling.

**[Command readings and controls](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8104071572)**

* DoubleProbe proves reduction to an arbitrary rigid open target
  from equality at the two closed probes. Products checks the open
  prefix, application, the command script under the first reading
  hypothesis, and separation for the six-binder version. Its
  `different` assumes the return script, the reading, the reset
  and compatibility. DelayTest checks extraction separately.
* Spine proves the prefix exclusion and bound for a mark at the
  whole root, including the parallel rectangle, for use without
  the extra output lambda. Neither test represents a whole formal
  proof of the arbitrary outer theorem. Search by program recursion,
  the general marked reading, extraction of scripts and the last
  two corollaries remain ordinary mathematics.

## Finite controls

Run from the root with Python 3.12.5 and assertions enabled.

```sh
python3.12 -IB experiments/resolution/list_commands.py
```

Five short and long pairs (0,1), (0,3), (1,2), (2,5), (5,6)
each use a direct and a more demanding selector. The latter
reconsults the command while carrying a divergent unused argument,
the original input and the cell's continuation. The direct script
at (5,6) has 23 contractions and one command with three arguments.
The second script has 39 and consults the command at arities
2, 9, 8, 7, 6, 5, 3, 4, 2. At every step the script is compared to
ordinary beta after filling the command, and replayed on three
different substitutions. A separate calculation consumes 145
guards and takes 145 steps in the selector in those same rounds,
followed by 9 reset steps. It checks both tags. These are counts
for the test terms only.

The independent [Hostile.py](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8104071572)
uses its own head evaluator. Run `python3.12 -IB Hostile.py`.
All ten pairs of step and arity records agree. Neither finite
test runs the self-referential program or infers a total count
from the examples.
