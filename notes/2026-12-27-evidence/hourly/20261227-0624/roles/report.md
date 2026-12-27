# H27-0624 roles: phase payloads versus source sites

Base checked: `2d6fe3160a8816a06a16f183d0a870122a509a89`.  This is a
private role report only; no repository path was edited.

## Question and notation

For a firing `(lambda b. f) x`, I record the payload

`([lambda b. f]_{beta,G}, [x]_{beta,G})`,

where `G` is the set of binders at the firing site.  The first component is
the whole operator abstraction, not just its body.  A later closing
substitution `rho` acts on *both* components:

`rho . ([op],[arg]) = ([op rho],[arg rho])`.

Thus an R or A color changes the route/order of the record, but does not
permit changing just its operand or matching records by their printed syntax.
The scratch quotient calculation in `central/Value.lean` gives this action on
open beta classes, and `central/Tile.lean` proves its substitution and
parallel-diamond identities.  Those identities are transport facts, not a
uniformity theorem for different copies of a site.

Write

```
M2 = lambda l. lambda d. d
D_j = the residual abstraction after the D I (j-supply) firing
E   = the residual operator at the s-supply firing, after the r-round's
      selected identity guards have fired
```

`E` is deliberately named as the actual residual, rather than silently
replacing the simultaneous r-round by a sequential normal form.

## Exact protected-line table

The eight named head openings of `P = B B` are the following.  All entries in
this table are closed at the named firing, so the brackets are closed beta
classes.  `A^n` means one A record at each of the `n` substituted occurrences;
R is the result record.

| phase | redex at firing | payload carried by each R/A record | color/use count |
|---|---|---|---|
| `B B` | `B B` | `([B],[B])` | `R + A^4` (`x` occurs four times in B) |
| `B M` | `B M` | `([B],[M])` | `R + A^4` |
| `i` | `M M` | `([M],[M])` | `R` only (`i` is erased) |
| `l` | `M2 M` | `([M2],[M])` | `R` only (`l` is erased) |
| `d` | `I D` | `([I],[D])` | `R + A` |
| `j` | `D I` | `([D],[I])` | `R + A` |
| `r` | `D_j (M M)` | `([D_j],[M M]) = ([D_j],[M2])` | `R` only (`r` is erased) |
| `s` | `E B` | `([E],[B])` | `R + A^2` (`s s`) |

The first six rows are the direct head trace.  The r row is fired in the
same parallel round as the under-binder guard work; therefore its payload is
the local `D_j` class at the instant of firing.  The s row uses the actual
post-round residual `E`, not an invented sequential spelling.  The two A
copies in the last row are exactly the two copies which expose the fresh
`B B` in the old pair.

The table has eight named pair classes.  The fresh `B B` and `B M` opened in
the two post-s cleanup rounds repeat rows 1 and 2, respectively; they do not
add classes.  Distinctness of the named rows is witnessed by the outer
abstraction arity and the normal/non-normal split: `B`, `M`, `M2`, `I`, and
`D` are distinct normal representatives where applicable; `D_j` has four
outer binders, and `E` has the remaining decoder body (including the
non-normal `delta delta` branch), so neither decoder residual can be beta-
identified with the normal selector rows.  In particular this is a count of
the named closed pair classes, not a count of physical sites.

## Under-binder guards are a separate open phase

At the r round, the actual `payments.py` path selects 250 identity redexes
under the `D_j` operator in addition to the r root.  Every one has the local
payload

`([I]_{beta,G}, [q]_{beta,G})`,

and contributes an R record plus the A record for the one occurrence of the
identity binder.  The finite protected spelling has 39 different raw local
operand representatives `q` among those 250 occurrences.  They are under
the surrounding decoder binders, so they are not additional *closed* rows of
the table above.  Some `q` contain divergent redexes; the finite spelling
does not justify asserting that all 39 raw representatives are pairwise
inequivalent in the open beta quotient.  The safe exact census is therefore:

* 8 named closed pair-class rows;
* 250 open guard bracket occurrences in the r round;
* 39 raw local guard operand shapes, with quotient equalities left explicit.

Collapsing the 250 guards into a guessed number of closed classes would be a
blind phase recount and would be unsound.  The important point for the site
argument is that these guards are local open records, not extra evidence that
the named eight rows came from eight different source sites.

## Falsification of the distinct-site/common-argument inference

The proposed inference “different phase payloads require different original
sites in `U`” is false even with a closed source site.  Let

```
I  = lambda z. z
K2 = lambda u. lambda w. w
C  = any closed term
S  = lambda a. C
T  = (lambda x. (x I) (x K2)) S
```

One beta step copies the single original occurrence of `S`:

`T -> (S I) (S K2)`.

The two descendant firings carry the exact pairs
`([S],[I])` and `([S],[K2])`.  `I` and `K2` are distinct beta-normal forms,
so these are genuinely different payload classes.  Yet both calls reduce to
`C`, and the endpoint after the calls is the same `C C` syntax.  This is the
small closed check in `copied/copy_arguments.py` and its output
`copied/copy_arguments.log` (`different copy arguments: I and K_right`,
`identical endpoint syntax: True`).  The example can use `k` calls and `k`
pairwise distinct closed arguments, so one source site can feed arbitrarily
many finite phases.

This also covers the requested occurrence-dependent external substitution:
if the original site is open, each copied descendant can receive its own
closing map `rho_i`; even when the source is closed and the initial map is
common, the subsequent applications already give different occurrence
arguments.  A common initial source substitution therefore does not imply a
common call pair at later phases.

## Strongest justified restriction

For one fixed residual lineage, one fixed local firing shape, and one fixed
closing substitution `rho`, the entire R/A word and its payload pair are
transported by the same map.  In particular, if a source pair is `p_z` at a
site `z`, every occurrence reached through that one lineage has the form

`(sv rho_i)(p_z)`

for its own occurrence map `rho_i`; when the maps coincide, the pair classes
coincide.  The formal substitution laws justify this statement for open
terms, including binders and copied operands.  They do **not** justify
setting `rho_i = rho_j` for two descendants, two sites, two phases, or two
independently chosen residual diagrams.

Therefore a distinct-pair count can bound the number of observed bracket
occurrences, but it cannot lower-bound the number of original sites in `U`.
The eight named rows above, and the 250 guard occurrences, do not discharge
the missing common-substitution/lineage lemma.  The distinct-site route is
decisively blocked by copying; any continuation must prove an additional
occurrence-sensitive compatibility theorem or abandon that inference.

## Verdict and release

Decisive after the phase audit plus the closed-copy counterexample: retain the
exact pair payload and same-substitution transport lemma, but reject the
stronger distinct-site/common-argument claim.  No further phase recount is
warranted.  I release the role and all paths; the only artifact written for
this role is this new `roles/report.md`.
