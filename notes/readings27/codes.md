# Collapsing the default readers

27 December 2026 · [Test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8131216346) · [construction](construction.md) · [Lean input](Quotient.md)

## 1. The proposed two-class carrier

Take T, P, Q, A, B as in the construction. Fixed states of the two-slot machine are in bijection with T-fixed readers. Put

    D₀ = {u | T u = u, u P = B P, u Q = B Q}.

Here D₀ names the default set of readers in this note only. Write d₀(f) for the open Curry body from Paired spectrum. D₀ contains B and excludes A. The other fixed class is exactly A. All equalities are pure β. D₀ is c.e. by enumeration of finite conversion proofs on closed syntax. Use an enumeration b₀,b₁,… with b₀ = B, repeating B for unsuccessful bounded trials.

Use the literal [C021 list](../../research/claims/C021.md) L with links [bᵢ] to [B], writing [u] = λh.h u. Define C u = L([u]). The pack reflects equality by applying I. A path in the C021 kernel either stays in a single β-class or runs between listed ends, all packed members of D₀. Conversely all these ends are linked to [B]. Thus for **all** closed u,v

    C u = C v  iff  u = v or (u ∈ D₀ and v ∈ D₀).                (1)

Define the following operation J on the image of C, taken modulo β.

    J(C u) = C(T u).

This is well-defined. In the nontrivial case of (1), T fixes both u and v. Also C(T u) = C u implies T u = u, since even the second alternative of (1) puts u in D₀. It follows that J fixes precisely C A and C B. They are distinct. This is a genuine two-fixed-class **set map on the image**. It does not claim that a closed λ term computes J there or that this image exhausts closed terms.

The [first attempt](../../reviews/readings27/quotient-first.md) found the useful kernel but imposed two unnecessary requirements. An update on a quotient needs compatibility with that update. It need not respect arbitrary applications. An implementation on codes need not select preimages. We remove both requirements and test a closed H satisfying just H(C u) = C(T u) on every closed u. If it exists, all of its fixed classes in the image are accounted for. The decisive question is what H fixes **outside** the image.

## 2. A particular implementation of C

For the next argument the syntax matters. Use the keyed list in [Paired spectrum §2](../resolution/paired-spectrum.md#what-gets-printed). With I the identity and Θ Turing's combinator, use

    key(n) = λa b.n               strip(r) = r I I
    s r = key(succ(strip(r)))     d r = key(0)
    E = Θ (λe r.[decoder(strip(r))]).

Here n denotes a Church numeral, and the unused e allows exactly the same head path as the earlier printer. The decoder at k is the total bounded trial for bₖ followed by the usual interpreter on syntax. Closed syntax can be converted to SKI and evaluated by a fold, as in [Common output §1](../resolution/common-output.md#1-a-single-term). No quotation of an unknown argument is involved. Start with key(0), branch to the successor by s and print the partner using d. Write out the closed generator L of the cited C021 construction with these parameters. The only change to the printer shape is **inside** the pack. In particular no check on a proposed reader runs before the pack has been reached by the deterministic head steps.

## 3. Why leaving out a decoder still fails for this C

**Ordinary argument using the earlier guarded-change results.** Any closed operator H having C A and C B on complete backward histories has an injection of all closed β-classes into its fixed set. This includes any closed implementation of J. No inverse to C is needed. The claim is specific to this list and printer, not every implementation of the relation (1).

Suppose the long-seed map for H from [Guarded representations §§2–4](../resolution/guarded-representations.md#2-a-change-that-cannot-make-a-new-positive-reading) has a collision on unequal tags. Use exactly its extended steps, ordinary β and the indicated change of a mixed seed to a predecessor wrapper. The two-history argument of §4, with observation I, gives a common extended descendant of the two literal lists L([A]) and L([B]). The input representatives may be taken to be the displayed list abstractions, by the joins before the two remaining changes in that argument.

Use as a positive test on a reader u the open equation

    u (λv.f v) = d₀(f)                    at fresh f.           (2)

The mixed-seed lemma in §2 preserves (2) in **both directions** under any sequence of the extended steps inside u. Apply it in the context that supplies λv.f v and abstracts f. The normal halves of the Curry body contain no mixed seed in their cofinal displays. In particular A is positive and B is negative. Every bₖ is negative because a positive reader gives A's first answer by substitution of P for f and (λv.P v) = P, whereas bₖ gives B's distinct answer.

We use the following precise endpoint properties from [the extended stage argument](../resolution/guarded-representations.md#3-what-happens-under-the-list-binder) and [the head calculation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/guarded-observations.md#checking-the-machinery).

1. Open the list binder at fresh c. In a common raw extended descendant, either the two old packs occur at the same place or the old pack of A meets a print on the other side. The stage and tail operators are literally unchanged. The stage head still takes eight steps, the tail six, with at most five exposed binders at the contracted operators, below the seven required by the extra rule. The input variable is merely transported in c [u]. Neither c nor the pack head h can be consumed by an edit across this boundary. This is the old-position argument at the given endpoint, including unfinished stages under a binder.
2. Every exposed print which meets an old pack has negative content. In fact before pack exposure the print has application form and cannot literally equal the old abstraction. Factor the head path to first exposure as in the cited proof. In the present E the argument to Θ has three leading binders through the pack, with h at the head. Removing the extra arguments formerly inside its payload does not increase that count. At standard exposure the payload is β-equal to bₖ or B. Its remaining work may include arbitrary edits to the decoder and even to the certificate computation. It stays negative by (2). We never assume that the edited decoder is correct. The argument uses no positivity test on a code still waiting to print.

In the matched case, the common pack would have content positive from A and negative from B. In the displaced case, the same conflict arises between the old A pack and the opposing print. The surviving contents are closed, since they began closed behind a variable and the target of an edit is closed. Renaming or opening the surrounding binders introduces no free names into them. This contradicts the common descendant. The seed map is therefore injective, as asserted.

## 4. Consequence and exact scope

[Quotient](Quotient.md) checks compatibility, reflection of fixedness, separation, the two fixed codes, and coverage inside the image. Its `outside` theorem assumes an infinite family for H. From that family discard a prefix containing the at-most-one occurrence of each of C A and C B. Every remaining fixed term lies outside the **entire** image of C, by coverage. Thus **if a closed implementation of this particular update exists, it has infinitely many additional fixed classes outside the codes**. There is no assertion that an implementation exists. The C021 instance, long-seed collision argument and the two endpoint properties are ordinary inputs to this conclusion.

A different encoder could have precisely the same β-kernel and react differently to the mixed-seed changes. To defeat this proof it would have to allow the two exceptional codes to meet after changes, for example by making the choice of a printed link depend on work outside the protected pack. Such a scheme would need a new proof of (1) and a bound on all extra fixed terms.
