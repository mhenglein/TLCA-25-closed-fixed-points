# Review of the eight-round comparison

26 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8091751280) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8091981720) · [Baseline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/e6ecd4ee7d93ef20e571549fdaa40a59f8a1e367) · [Argument](../notes/resolution/payments.md)

**Accept the counterexamples to uniform separation.** The
lower bound on the left arm is conditional on the repaired
field argument. The merger proof needs only the indicated
outputs of the installed controller, the list identities
and the actual certificate. The minimum calculation and
the tester are separate. No finite count follows.

## What was challenged

Two independent reviews checked the single trial and the
growing families. The first tried changing a guarded key,
using the wrong copy of P and moving a print to an
unrelated level. The second checked both arms at a fixed
index, the two distinct counter binders and the effect
of charging for written syntax. The following differences
matter.

* In the earlier [one-step example](../notes/resolution/minimum-test.md)
  the input is itself a default. Under the height formula
  it already has height L, so cannot minimize. In the new
  example the input reduces to Y and Y can reach F_K(P).
  Its last operator cannot reach an abstraction. These two
  facts give height one before the new trial is used.
* Both copies of K inside the selected decoder must be
  changed. Guarding the new supplies would prevent their
  use on the right. On the left the fresh old P takes
  exactly two steps and the terminal takes none. Holding
  both idle gives F_d(P), a different literal target.
* The original two-sided cost check used the pair binder
  itself in the counter. This is a valid second example.
  The written construction has a separate binder. The
  independent check `RefLayers.counterTrial` and the Python
  test use that exact spelling.
* The old bound on a join starting at P needs the other
  endpoint at height L. [Heights §6](../notes/resolution/heights.md#6-a-fresh-packet-after-arbitrary-work)
  now states the restriction. The zero-round self-join
  demonstrates why. The new lower bound also explicitly
  requires a finite minimum.
* A proposal language with all primitive recursive
  descriptions and a complete literal enumeration can
  both list the same proofs. Only the former guarantees
  a suitable index by running the description on its
  own index. With literal padding the rejection may occur
  by equality. Neither result implies that every
  computable enumeration has been decided.

The growth argument can be read without arithmetic on
infinity. Given a reading at h, seven left steps or fewer
force readings of all later developments at h by induction.
The old-or-print argument forbids a reading that low for
the field. The minimum enters by excluding a cheaper print.
Its computation may run arbitrarily long.

## Checks and boundaries

The following three sets of public inputs give full text,
SHA-256 values and commands. The tests use Lean 4.33.1 with
warnings as errors. All eleven modules and the earlier
seven-block concatenation passed after extraction from the
issue text. The existing library was unchanged.

1. [Clock, fresh level and minimum](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8092055681).
   `ClockReview.char` and `growth` concern the literal
   bottom. `eightMinimum` has the two directed field
   premises and an actual reading. The arbitrary-history
   experiment `freshFromZero` uses its local list laws.
2. [Literal arms, charges and counters](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8092061107).
   `ClockReview.Rungs.extreme` uses one W with two holes
   for all the keys and a common closed terminal. No
   switch of controller is hidden in the notation F_c.
   `RefLayers.oneTrial` and `counterTrial` check the
   nested comparisons and the separate minimum costs
   of both sides of the key join. `Installed.certificate`
   gives the additional reading for the other binder.
3. [Link, normalized levels and enumeration](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8092061540).
   `Referee.floorEight` assumes `splitField`. The
   connection of that statement to the actual print
   history uses [the repaired occurrence proof](heights.md).
   `Referee.Real.computedMerger` checks the link and a
   direct reading of depth three starting from controller
   computations on Scott inputs. It uses normalized list
   levels. Merely joining a print from an unnormalized
   index would risk changing the literal output.
   `Listing.off` assumes completeness and the required
   outputs, and `Listing.diagonal` assumes the specified
   diagonal property and majorant. Both quantify over
   the same syntax for the two controllers.

The existence and self-reference of the total programs,
their implementation of the indicated computable functions,
the unrestricted occurrence argument, and the tagged-key
variant are ordinary mathematics. No Lean theorem here
asserts either separation or a finite fixed set of size
greater than one.

Run the finite controls from the repository root with
Python 3.12.5 and assertions enabled.

```sh
python3.12 -B experiments/resolution/heights.py
python3.12 -B experiments/resolution/payments.py
```

The latter checks all marked rounds of the short example
at indices 0, 1 and 5, with costs 36, 38 and 46, each one
above threshold. A separate enumerator allows reductions
inside the key. It checks all possible meetings up to the
first success on these small keys. Additional controls
check simultaneous right updates through 18 fields and
the literal zero-right comparison at 0, 1 and 3 fields.
The program uses a normal finite filler in the actual list
templates. It does not execute the self-referential enumeration.

**Next test.** To handle literal padding, one must bound or
exploit hidden computations in an arbitrary minimizing
certificate. Counting the explicitly nested fields in
these examples does not suffice.
