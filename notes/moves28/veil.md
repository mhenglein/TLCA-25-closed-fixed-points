# Every closed selector admits a diagonal injection

29 December 2026 · [Plan](veil-plan.md) · [Lean fragment](Veil20.md) · [Controls](veil-limits.md) · [Replay](veil-replay.md) · [Review](../../reviews/moves28/veil.md)

## Quantifiers

A selector h is a closed term such that X (h X) =β h X for every **closed** X. For **every** such h there are closed Z and U with

```text
h(P(Z)) =β Z
F X      = W(Z,h X)
F P(Z)  =β P(Z)
F (U t) =β U t                       for every closed t
U t     ≠β P(Z)                      for every closed t
U t     =β U s   iff   t =β s        for all closed t,s.
```

The definition of F here means λx.W(Z,h x). Thus each of these F has countably infinitely many closed fixed classes. The construction of Z depends on h. This is theorem `Cloak.every`. The inputs are terms, and the only equality on their values is β-conversion. No η, open fixed-point axiom, computable recognition of solutions or coverage by the supplier is needed.

Use [the literal rows](fresh.md), with L(z,a,x) the list with fields I, I, λ_.z and a, starting at x. It links a and z. Put

```text
Ω = (λr.r r)(λr.r r)            ⟨b,t⟩ = λp.p b t
W(z,y) = λa.Ω a L(z,a,y)       P(z) = λa.Ω a L(z,a,a)
p(z,y) = h (W(z,y)).
```

[The selector correspondence](selector.md) reduces the task to making y =β p(Z,y) hold for many distinct y. W(Z,–) is injective and W(Z,Z) =β P(Z).

## Closed programs

Use the following abbreviations for literal lambda terms, with first w = w (λa b.a).

```text
E(z,y,w) = (first w) p(z,y) L(z,p(z,y),y)
R = λr w.E(r r w,r r w,w)
Z = R R ⟨Ω,I⟩
Q = λr w.E(Z,r r w,w)
V(t) = Q Q ⟨Ω,⟨I,t⟩⟩
U = λt.W(Z,V(t)).
```

The base Z has label I. V(t) has label ⟨I,t⟩. For either such y with label s, two head contractions give E(Z,y,⟨Ω,s⟩). Hence y =β W(Z,y) p(Z,y) =β p(Z,y) by the selector law. This proves the required fixedness, including the anchor equation. It does not show that the labels survive. We prove that next.

## Forcing a head from two closed tests

Call a term m with only f potentially free a stream here if m[Ω] is fixed by Ω and m[Ω Ω] is fixed by Ω Ω. Brackets mean substitution for f. The initial h f qualifies. A stream has a weak-head path to f n for a new stream n.

Indeed the first fixedness equation gives a reduction of m[Ω] to Ω u, since Ω is rigid. Substitution of Ω cannot create a new redex across the substitution boundary. Pull back this reduction to m. The resulting application has an operator which becomes exactly Ω. It is either f or a literal application with both children becoming λr.r r. These normal children cannot involve an occurrence of the substituted Ω and remain unchanged under the second substitution. The latter case would give m[Ω Ω] both one and two arguments beyond Ω, impossible by confluence and rigidity. The first case gives an open reduction to f applied once. Weak-head factorization gives a path to f n, allowing an earlier version of the argument. Cancel the rigid prefixes in **both** fixedness equations to show that n passes the same tests. See `opens`, `starts` and `streamStep`.

In particular m[W(z,y)] always has the shape Ω b l up to β. This fact alone gives no control over intermediate reductions of m[W(z,y)].

## Excluding a match before the last argument

A reduct of either raw recursion has one of two descriptions by `pieces`.

* Early, it is k v where v =β ⟨Ω,s⟩. For every open body w the operator k sends the packet λp.p A w to I modulo β, with A = λu v.I. The last field w may depend on p. Indeed first returns A and the two remaining arguments are discarded.
* Late, it is u b l with u =β Ω and l an actual reduct of L(Z,p(Z,y),y). This follows because an operator β-equal to Ω can never become a lambda.

Early and late contradict one another by the packet test. Two early descriptions yield equal labels by projection. We must also exclude early contact with a stream m[W(Z,y)]. This needs an argument about actual intermediate syntax.

Write W = W(Z,y). Substitution of W can create redexes. To pull a reduction back, allow a mismatch at any subterm whose actual side is a lambda with body Ω a l, an application Ω a l, or a further application of these forms. These shapes are stable under substitution and parallel reduction. If a hidden lambda consumes an argument, the result stays hidden by the Ω shape. The inductive relation `Keep` therefore lifts reductions to the open side while retaining every visible constructor. In particular neither an exact Ω b nor a packet with literal first field Ω can hide its outer structure. In the packet case no requirement is made on the second field. See `liftOne` and `liftPacket`.

Suppose an open application l b along the head path reduces to f n and l[W] passes the packet test while b[W] =β ⟨Ω,s⟩. By confluence with the pair and the previous lifting property, b itself can reduce to λp.p Ω w for some w. Continue the application to a common reduct with f n. The head f remains and has one argument. Now replace just this occurrence of Ω in the packet by A. The same free head can be reached. To see it, abstract that occurrence by a new variable and lift the reduction through substitution of the inert Ω, then substitute A. There is no assertion that the argument is unchanged. Substituting W for f now forces the result to be β-equal to Ω with two arguments. The packet test gives I instead. This contradiction proves `blocked`.

## Getting the actual endpoint

Given the path m →* f n, use weak-head factorization one step at a time against the given reduction from m[W]. A reduction stopping below the current head of an application would have to match both of its components. For an early target the preceding packet argument forbids this, including the f n step itself. For an exact target Ω b l, the left component would reduce to Ω b. The lifting property for one argument forces an open reduction to Ω applied once in that component. Then the application cannot also go to f n, as is already seen by substituting Ω. Thus the given reduction must go through the actual layer Ω n[W] L(Z,n[W],y). See `mustPass`, `noEarly`, `noSpread`.

An early target is now impossible by the packet test. At a late common reduct u b l we can reduce u alone to Ω. **The final argument l is untouched.** We compare l from the original left reduction with l from this forced right reduction. Its size is measured against the original u b l. No bound on a new common reduct is used.

## Descending through all successive calls

Compare V(t) to a raw y or to m[W(Z,y)] for any stream m, at an identical finite endpoint r. The claim is that the label of y equals ⟨I,t⟩ modulo β. Earlier cases either settle it or reduce it to two actual lists with common final argument l. For a raw right side its parameter p(Z,y) is the initial stream applied to W. For a stream right side the parameter is n[W] for the next stream.

The two-list comparison produces a strictly smaller common reduct of V(t) with the old y or a literal printed on the right. A printed literal consists of identity wrappers around the chosen stream value or an application of λ_.Z to an identity iterate of it. Pending identities and constants cannot be mistaken for the prefix of a reduct of V(t). In the early case their last argument would have to be a pair, whereas a stream at W and Z have Ω with two arguments. In the late case the prefix u b distinguishes I from Ω and does not send Ω to Ω. Thus we may peel the wrappers to the **same endpoint**, as proved in `peelLiteral`.

The smaller comparison is therefore with y, another stream at the same W, or Z. Each is an allowed recursive case. In the last case the label would be I, impossible for ⟨I,t⟩. The measure `bsize` counts applications. The decrease is strict even if the two streams have arbitrarily many further calls. This proves `uniqueTag`. Projection gives t =β s from V(t) =β V(s), and the base case excludes V(t) =β Z. The W kernel transfers the result to U.

[The controls](veil-limits.md) record the failed shortcuts. [The next test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8169469301) changes the quantifier over Z. The proof above uses the displayed syntax of Z precisely when a right print returns that anchor.
