# Which occurrences must a comparison test?

26 December 2026 · [Proof](../notes/resolution/ordered-histories.md) ·
[Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8099860803) ·
[Independent control and Lean inputs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8099878759).
Base d219e8e318d8fb9cc7533ada2df8a65033f20480.
This review concerns a modified list. No change to the original
fixed-count question or the unrestricted schedule follows.

## Adverse checks

The independent reader supported the conditional ordinary argument
in the draft with SHA-256
`e1db1b34bba59862f3ecbbdcec52e60f7b1baae9a70dc098ae0291d96aa23aee`.
The integrated text makes the following boundaries explicit.

* Use one preorder and price function throughout a key class.
  A reset may add entries inside a history. A pattern must keep
  its immediate parents. In particular removing an enclosing entry
  cannot bring its children to the outer list. The insertion and
  concatenation rules preserve this form of inclusion.
* At the written endpoint of the comparison in §4 the six visible
  marks agree. Later emissions have strictly different counts.
  Domination needs to cover **new** marks on a common continuation.
  This includes occurrences first made inside a pending argument.
  The proof does not give a procedure deciding the general test.
* The isolated raw calculation replays the same closed pair,
  subsequent steps, remaining field depth and order, keeping the
  chosen mark. A cheaper occurrence at an unrelated site would
  not justify the induction on depth. Prefixing the root leaves
  the interior observations here unchanged because the subterm is
  reduced internally. Supplying its root as a binder could instead
  change an interior history.
* A minimal price in a preorder need not be comparable with other
  prices. The argument uses only readings at most the chosen price.
  It first gives unbounded orders at that price up to equivalence.
  One may then choose an order exceeding e(i+1) for the front at
  the minimizing approval, so the order stays positive even before
  entering its mandatory fields.
* The pair frames in the new state have a fresh head and exactly
  one tail. Work on a head P can change its syntax. The rightmost
  copy in every reduct is determined, and its marked M persists.
  This is the far right of a separate terminal, independent of the
  choice of an old site in the list. At unequal speeds the hidden
  field path in the pending operator ends with different frame
  counts. The lambda frames do not resemble either removable
  application.

The inherited assumptions are the single-list construction and
old position in [Heights](../notes/resolution/heights.md), including
the [tail case](heights.md#the-application-of-a-child-to-a-tail),
the free delivery and projection, the ordered substitution rule of
[Padded minimum](../notes/resolution/padded-minimum.md) and the
pending operator grammar in [Hidden state](../notes/resolution/hidden-state.md).
The review checked their use. It did not independently implement a
self-referential enumeration.

## Finite controls

From the repository root with Python 3.12.5 and assertions enabled,
run the following commands. Save endpoint.py from the linked comment
in a directory D outside the checkout.

```sh
python3.12 -IB experiments/resolution/ordered_histories.py
python3.12 -IB "$D/endpoint.py" "$PWD/experiments/resolution"
```

The [direct control](../experiments/resolution/ordered_histories.py)
uses De Bruijn indices and compares each selected step with the
unlabelled contraction in walk_words. It tests 21 emissions, the
two worker updates and the right M before and after the first
opening. It checks all patterns through depth three and tests an
all-R sequence that is too long one emission earlier. At depths
0,1,2,3 the respective numbers of patterns are 1,3,19,723, since
each nonempty pattern chooses its first kind, child and tail.

The independently written control reads the finite example as
syntax, assigns names to the binders and implements substitution
for the closed supplies itself. Both calculations give the same
six initial marks and subsequent counts 3 against 13, 13 against
43, and 43 against 135. The named calculation also tests repeated
rightmost openings, postponed supplies, a reset with extra entries
and all 723 patterns on three sources. There is no random seed or
unbounded search in either control.

## Lean scope

Save the two Lean blocks from the linked comment verbatim with their
final newlines. Run from formal/ on Lean 4.33.1.

```sh
cat "$D/Forest.lean" "$D/Audit.lean" | LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin
```

Forest computes the ordered updates and proves universal embedding
by depth. Its last result assumes cheap observations directly on the
given recurrence. Audit checks transitivity, transfer at a node
getting two prefixes, the strict comparison at a front and the
shifted reset argument. The latter assumes inclusion at the
observations, deletion monotonicity and a cheap subsequence. The
reported dependencies are subsets of propext, Classical.choice
and Quot.sound. These checks do not formalize the lambda calculus
proof of the recurrence, the pending grammar or the full count.

All three external inputs were downloaded again and replayed.
SHA-256 digests are for the complete blocks, with LF endings.

```text
eba3da09b865adaf9b6f43a2b8c01ba9f69986babf4933ebd5a5ef6f536f44d5  Forest.lean
a82a2528b957744c6409461fd06414eef1d127c13a88e944b56c894d4bdc6ca2  Audit.lean
d153227f46466d772c1da7b00e18926455b72c68beef1a15ef5a06c74500e5cc  endpoint.py
```
