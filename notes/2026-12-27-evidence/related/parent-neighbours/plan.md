# Merger costs from neighbouring programs

26 Dec 2026. Private, #150 comment 8104279273. Initial base 779e976,
unchanged construction notes at 2d6fe31. Pure beta on finite closed terms.

Question. Is it enough to choose several installations and make the
padding of each print exceed a previous merger cost, allowing the other
installation to see that merger? The primary target is a finite example.
If the activation schedule is total at a separated row, use the fixed
point count reduction of C027. Test first whether positive scheduling
and cost comparisons alone could enforce such a row.

Write D(n,h) for a certificate of a merger in n at height at most h.
In an actual program this can be tested positively by enumerating the
evidence. The release function R(D,n,p) says a possible cause of merger
in n at cost p has been issued, allowing any number of positive
dependencies. D may consist of all upper certificates, R records all
offers, including earlier ones that are dominated in cost. Test a
monotone R first. Conclude D(n,h) only possibly if some R(D,n,p) with
p ≤ h. This includes a requirement that every trigger charge at least
one prior certificate strictly, if encoded into R. Completeness C(D,n)
guarantees some finite offer at that row. Is there a consistent assignment
with no complete separated row regardless of what other release conditions
are built into R? Test the exact quantifiers using Lean, including actual
minimal heights and a nonempty infinite chain example. Positive answer
would rule out this abstraction alone, not bounds on the semantic side of
an actual approval. New implications forcing separation through
information that is not present in R or not monotone remain candidates.

## Attempt 1. A conditional release graph

If each merger proof needs an approval with height greater than
the least merger height of a successor row, no row can merge.
This can be implemented by having each trial wait for a successor
merger before allowing a genuine activation. One must not withhold
a closed answer forever in a list that needs all raw terms to
reach a value. Even granting an asynchronous stage enumeration,
on the independent assumption that *no* such release occurs the
ordinary argument for off-key coverage has no active trial for
any of the certified off-key inputs. Charging earlier mergers
through the simple chain loses the needed hypothesis everywhere.

There is an abstraction in which this failure applies even to
nonmonotone online price selection. At each finite time a schedule
can inspect the entire previous ledger D(j,h) of upper certificates
and issue any set of prices (n,p) for possible merger at a row n.
Allow any finite lower estimate for p, including comparisons to
previous prices and all text-dependent estimates. The candidate
argument needs only the conditions

* a price certificate (n,h) must be supported by an issued price
  (n,p) with p ≤ h,
* anytime a row has full printing, some price was issued there.

The following *abstract response*, not an actual lambda model,
satisfies these and admits no complete separated row. Immediately
add (n,h) for **every** h≥p after an offer (n,p). Take the union
over finite times. Thus the least certificate exactly equals the
least offer whenever any is issued, with a least value even for
infinitely many later changes. This permits any test or known
positive dependency on earlier costs. It rules out a proof relying
only on the two displayed requirements and this type of schedule.
If completeness for a row needs no potential price because every
dangerous offer there is excluded by an independent semantic
implication, the second requirement fails and the argument no
longer applies. The certificate ledger does not supply beta proofs.

Offers.lean is the actual online calculation. History uses all upper
certificates and a possibly infinite set of proposals per time. It
does not impose monotonicity on the schedule. The success case
requires one potential offer, not one confirmed merger. At a fixed
deterministic schedule the simulated history is defined recursively,
independently of any finitary computability of the schedule. Earlier
views are functions of this history or can be threaded as external
deterministic state. The proof does not reconstruct hidden origins.

## Attempt 2. Revising a finite prefix after a merger

At an approval both endpoints already agree in beta by heights §2,
even for an alias to the exceptional key. This suggests presenting
all cheap front packets by their backs and using an arbitrarily high
first possible delivery as a lower bound. Review heights §7 first.
In the literal normal syntax the change is not an open beta law.
With an explicit live stream it is a beta law for a finite prefix,
but it removes the fresh delivery needed to upper-bound every
spelling. See 8069003429 and the earlier private table example
singleton2.md. It gives arbitrarily deep readings of one class,
consistent with every individual recovery being finite. Do not mix
the ceiling proof for the normal generator with changes to the live
table. Look for an asymmetric way to retain the ceiling.

Offers.lean 33b0167a5a5c5f268fb1568137135841035707a1ab8374f75ed1ee78e140e8b8. PASS at 2d6fe31, Lean 4.33.1 on stdin, -DwarningAsError=true -j1. propext, Classical.choice, Quot.sound.

## Attempt 3. Alternating live and permanent sites

Grant the strongest live preparation inequality at sort j, namely
that a field on y can be prepared to have height at least
1+min(k,height(y)) for every k. Take a normal ceiling L at the
next sort, for all spellings of its merged solution, and retain
the old-site upper bound at both sorts. Now every prepared live
field on a spelling of that solution has height at most 1+L.
At k≥L the upper bound *is attained* when the input height is L.
The next normal field can still have height L by an entirely
different fresh route. Even arbitrarily many live fields in a
row merely add the number of such fields to both estimates when
the underlying normal suffix was saturated. Numerically the
consistent maxima solve h(j)=1+h(j+1) for live positions and
h(j)=L(j) at resets of cost L(j)≤1+h(j+1). Constant L at resets
already suffices. No uniform ceiling across the live positions
results from the normal-site estimate.

## Attempt 4. A free position with arbitrarily long runs

The previous maximum bounds need not be uniform in a closed
index. A single beta proof of a merger at a free index does
specialize with a uniform parallel budget. But this gives a
reading from each original default, not its every spelling.
Advancing a table by reductions projects that budget to a
comparison against a *later* spelling on the other side. There
is no bound on its work down the old spine. Substitution for a
completely free table would give the stronger uniformity, but
would also require every off-key link to work openly with that
table, even if its lookups are blocked.

## Attempt 5. A permanent self-pair alongside the live table

In the merged class, a fresh constant [K,P] printed on BOTH
sides of a level immediately gives the upper bound one by the
argument of Heights §6. The same front contributes zero in the
minimum over all eligible children in §5. It is not permissible
to drop it in just the latter estimate, even though its edge is
redundant for beta equality in the kernel path of C021. The
witness to the upper bound actually chooses this front. Stop
these ceiling tests. A different question about actual old-site
transitions is whether their label transfers can be constrained
by surviving local binders, which the numerical offers ignore.
