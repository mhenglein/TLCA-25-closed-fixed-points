# Which counts follow from feedback on pairs alone?

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7887711019)
· [Previous construction](route-c-counts.md) · [Checks](../experiments/route-c/circuits.py)

**Exactly the finite counts 2ⁱ3ʲ**, for i,j ≥ 0. This answers whether the
prime-period exception in the walk construction can be removed by
arbitrary finite wiring using just its two laws. In particular five
cannot be forced this way. This is an ordinary result over sets. The
countermodel below has simultaneous solutions but no lambda calculus
is claimed for it. [TLCA 25](../research/problem.md) remains open.

## Scope

Take T = (L,H) with range in a reflexive relation R. Both coordinates
preserve R on pairs of inputs (square), and H(x,y) = L(y,z) whenever
x R y R z (overlap). Suppose exactly aa, ab, bb are fixed pairs, a ≠ b.
A circuit has one defining expression per unknown, using L,H, variables
and constants. Count **all simultaneous solutions**. Subexpressions can
be named with new equations without changing that count.

A single circuit forces a count if the count holds in every such system,
even restricting to systems admitting solutions to every finite circuit
with arbitrary parameters. For two use x = L(x,x), by overlap. For three
use T itself. Independent copies multiply counts. A constant gives one.

Here is **one countable system** in which every circuit has solutions
and every finite count has this form, even with arbitrary parameters.

## Four coordinates

An element carries a bit, a colour, a phase and a finitely supported
array of heights. Write x R y when their colours agree and the bit of
x is at most that of y. Use the following rules for T on inputs x,y.

* Bits u,v become (min(u,v), v).
* Colours c,d both become t(c,d). On a countable colour set with
  distinguished 0 choose t with t(c,c) = c only at 0 and with the
  finite extension property below.
* Advance each input's own phase by a permutation with one fixed value
  0 and infinitely many cycles of each finite length ≥ 2.
* For each cap h ≥ 1 take countably many coordinates with values
  0,…,h. At bits 10 give both outputs height h if either input there
  is positive, zero otherwise. At other bits each input's own height
  drops by one, stopping at zero.

Take a,b with bits 0,1 and all other entries zero. Square follows
from monotonicity on bits and equality of the respective input colours.
On R the outputs just advance each input separately, giving overlap.
In a fixed pair the bits are ordered. The colours must coincide at 0,
the phases must be fixed and the heights zero. This proves the exact
three-pair claim.

Any finite prescription extending the table on finitely many named
colours by fresh colours can be realized, subject only to consistency
and the diagonal rule. Here the old entries demanded must already
hold. To construct t start with t(0,0) = 0. Repeatedly schedule every
finite request on natural-number names with placeholders for fresh
colours. When its old entries have been installed and agree, use
previously untouched numbers for the placeholders and install the new
entries. Also fill every input pair eventually, respecting the diagonal
rule. Each finite request true on the old entries is eventually served.
One may include extra names to avoid any finite set.

## Solving the colour equations

Remove variable aliases by substitution. An alias cycle leaves a free
parameter. We will have solutions at every setting, so such a cycle
gives infinitely many. Otherwise each node has two ordered children
and is labelled L or H. Initially keep parameters as assigned leaves
and each gate in its own unassigned block. Apply the following rules
until none applies. An assigned child is identified by its colour,
an unassigned one by its block.

1. Merge unassigned blocks with the same ordered pair of children,
   ignoring L,H. All nodes in a block keep the same child pair.
2. When both children are assigned, evaluate t and assign the block.
3. When both children are the block itself, assign 0. Call this an
   autonomous block. Every node in it uses only nodes of this block.

These rules preserve all colour solutions. At a stop any remaining
blocks can be given distinct fresh colours. Their defining input pairs
are distinct, each has a fresh argument, and no forbidden diagonal
is prescribed. Use the extension property. This gives infinitely many
assignments if even one block remains.

Other coordinates always extend. For bits iterate the monotone system
from zero to stability. For phases follow each node's designated wire,
first for L and second for H. Use phase zero on cycles and propagate
back from cycles and parameters. Given the bits, heights are monotone
at each coordinate, so iterate from zero on the finitely many coordinates
used by the parameters and leave all others zero. This also justifies the
alias and fresh-colour cases.

## Finite counts

Now suppose the count is finite. Every block was assigned. In a block
from rule 2 evaluate each gate separately on earlier blocks and
parameters. The block identifies colours only.
Consequently the count is the product over independent autonomous blocks.
Within one such block at most one L node designates itself. Two such
nodes could never first merge since their first children would still be
in distinct blocks. Likewise at most one H node designates itself.

A designated cycle of length r > 1 would give infinitely many phase
solutions, by choosing cycles of length r and propagating. Thus phases
are unique. At each bit solution draw arrows to designated children,
adding the other child at each node with reversed input bits 10.

No directed cycle can visit a reversed node. Otherwise take a fresh
height coordinate with cap the block size. Iterate from the all-cap
vector down to stability in this block. Along a simple cycle visiting
a reversed node, that node keeps full height and each preceding step
towards it costs at most one. Formally each cycle node stays at least
the cap minus its forward distance to the next reversed node, distance
zero at such a node. This bound is preserved at a reversed node too,
since its successor is positive. Infinitely many fresh coordinates
give infinitely many solutions. Conversely any nonzero height traces
back through positive children forever and must revisit reversed nodes,
since elsewhere the height strictly increases on tracing back. Hence
only zero heights remain.

The bits on self-designating nodes now determine all bits. In two
solutions follow a difference 0 versus 1, using the graph of the first.
For H follow the second child. For L the second solution needs both
children 1. Follow the first child if it is 0 in the first solution,
otherwise the inputs there are 10 and one can follow the second child.
A difference persists. A cycle must therefore occur, necessarily a
designated self-loop. This proves the assertion. There are at most
two such nodes per block, hence one to four possibilities. Multiplying
gives only 2ⁱ3ʲ.

## Tests and limit

Run `python3.12 -B experiments/route-c/circuits.py`. A finite 36-element
test checks the two laws, range and fixed pairs. On all 126,042 circuits
of one to three gates with a,b available, and 256 eight-gate shift
circuits, the script checks the block invariant, enumerates bit solutions
after the first exclusions, and compares the cycle test with direct
height iteration. Of the shift circuits, 196 trigger the phase test and
eight more trigger the height test. The finite tests do not prove the
extension property.

A route to five using these data would need more than this wiring.
In particular the proof does not cover applying unknowns as functions,
abstracting variables or relying on special properties of β-conversion.
