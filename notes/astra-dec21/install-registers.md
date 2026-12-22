# Installation check for the literal-cycle obstruction

The external Lean proof for the list has a hypothesis on the two
dispatch programs. Here is an ordinary construction meeting it, with
no self-evaluation and no estimate on dispatch time.

## Direct scheme

Fix one n, W = Ω n̄, and Y = F[W] with F[·] inlined. Use the rows and
packets from [the list](onto.md#2-a-single-operator) and two normal tags.
On inputs j, install the following linked pairs at computable disjoint
addresses. Use the same literal spellings throughout.

1. At one address print αW and αY.
2. Enumerate closed t and print αS(t) and αU where U = S(I).
3. Enumerate finite triples (z,p,ρ). Check closedness, p > 0, and a
   supplied finite β path from z to the syntax Fᵖ[z]. If successful print
   αz and αU. Invalid data give the filler ⟨1̄,I⟩ on both sides.

These are literal applications of a syntax algorithm to *given finite*
data. No search to decide whether a path exists is included. Additional
copies or omissions of these entries, or any total computable masking of
their addresses by filler, are harmless for the infinitude result. No
arbitrary chain links of the onto example are present.

Use a computable coding of syntax, ordered pairs and finite paths, with
decidable validity. Use any fixed effective representation of numbers by
closed β-normal numeral terms. Let e be the code of a pair of finite
program templates with one designated numeral parameter each. From e
one can substitute its own normal numeral in both templates, obtaining
the two actual closed dispatcher texts, hence the finite text of the
list, F, Y, S(t), U, and any Fᵖ[z]. Reject malformed template data to
filler by a finite syntactic check. This defines the algorithm before
choosing the actual e. It only constructs terms as data. It never runs
the reconstructed dispatchers.

For each side δ, implement the resulting total computable function of
(e,j) in the lambda calculus with output the *normal four-argument
Church tree* for a bracket abstraction of the desired literal packet M.
This uses representability of computable functions on numerals. For
clarity, first compute an integer coding a finite tree. To turn the
integer into the normal tree data, build the tree under the four binders
by recursion on its proper subtrees, with variable heads at applications.
The result is β-equal to those normal data, hence reduces **forward** to
them. Supply J,S,K,I as in
[Generator](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b93cc680c04d4a13bb734b0ee6239fb62a97c00c/formal/FrontierResearch/Generator.lean#L43-L77)
to obtain a forward reduction to M even when M itself has no normal form.
This does not use a β-invariant quotation map.

The index Nⱼ = λh.h I … I has j+1 occurrences of I on the spine.
For instance to read j, take a recursive counter with the equations

    T k b = b ⟨T (succ k), k⟩ true
    end = λp q.p false.

Here true and false select the first and second pair fields respectively.
Thus T k I reduces to T (succ k) and T k end reduces to k. The input
Nⱼ (T 0) end computes j+1. Predecessor gives j. Standard fixed points
supply T without evaluating the recursive argument first.

Write Machineδ(v,u) for the term just described, with numeral parameter
v and input u, ending in the four-argument decoder. Put Aδ(v,u) =
λw.Machineδ(v,u), with w fresh, to discard the final tag. To obtain the required
normal syntax, guard every application recursively by a fresh variable g,
replacing P Q by g P′ Q′. Define the two templates by

    Dδ(v) = λg u.guard_g(Aδ(v,u))
    Cδ(v) = λu.u I Dδ(v) I u.

Take e to be the code of this very pair Cδ(v) before substitution.
Capture avoidance is built into substitution. The occurrence of a
parameter in guarded syntax is never an applied head. Filling v with
a normal numeral preserves normality. The installed templates are exactly
those which the algorithm constructs from this particular e.

For every j, the ready term Cδ(ē) Nⱼ ⟨Nⱼ,δ⟩ has the following
forward path. Nⱼ I →* I exposes Dδ(ē) I Nⱼ, guards reduce away under binders,
the w binder discards the tag, and the computation reduces forward to
the literal packet. This establishes the exact live direction required
by Installed, including the two occurrences of the recursive generator
in a call.

## Relation to the padded convention

A separate choice of scheduling can use [the padded implementation](../fixed-endpoint.md#literal-dispatch-and-sparse-addresses).
That implementation places the output inside λw s.(Eval v) s so the
first binder after removing the tag has a bounded cost to the literal
packet once the syntax number has been built. The accumulator supplies
the literal numeral and the last β-step produces the packet because it
is a pair. Our proof uses only a forward reduction from the ready term,
so in this case one may also normalize the computed number before entering
the accumulator. This avoids any need to analyze the first exposed binder.
The packet code and the bound of that fixed continuation can be computed
from the finite candidate independently of its padding. Deciding whether
to use a particular address, including choosing the first qualifying one,
takes finitely many checks. The scheme above avoids any padding requirement.
This is an ordinary compiler argument. The Lean theorem quantifies over
dispatchers with the stated forward property. It does not formalize the
general representability or self-reference construction.

## Machine bridge and checks

An [external Lean extension](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7937166409)
also checks a second way to make the two closed programs normal. For
an arbitrary machine m, use normal data for the bracket tree of m
in place of guarded syntax. Write d(m) for these data. Set

    Dₘ = λg u w.g d(m) J S K I u,        Cₘ = λu.u I Dₘ I u.

The code d(m) here describes the *machine*. The machine's output
may itself be obtained by evaluating a second tree encoding the exact
packet. The proof checks that Cₘ is normal and that its ready term
reduces to m Nⱼ. For a tree-producing program, a β-equality to the
specified normal tree is enough for the final forward computation.
In the self-referential case the output contract uses the two **actual**
resulting arms. There is no assumption that the generator can inspect
a β-class. The ordinary algorithm can reconstruct this alternative
compiler's arms by the same finite code substitution, computing d(m)
as syntax after instantiating the machine code parameter.

Independent review checked the six points of normality, forward output,
self-reference, total eligibility, spelling and tag arithmetic, and also
checked the padded alternative. The bridge was replayed from the issue
source by inserting the Generator import and appending the block as
directed. Its SHA-256 is
`9d2f15c99a7747983f702ea113baafe901d8b9a6dffffd52b11c7d3869a7e1f5`.
The two independent Lean 4.33.1 runs and the issue replay had identical
logs at b93cc68, with 82 reports using at most propext, Classical.choice
and Quot.sound. The general representation algorithm and the syntactic
diagonal argument remain ordinary proofs.
