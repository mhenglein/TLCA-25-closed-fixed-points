# A test that works without knowing the encoder

28 December 2026 · E28 · [question and notation](plan.md) · [Lean check](Probe.md). Pure β throughout. An iterate with exponent zero is the identity.

## Result

Let C, H be arbitrary closed terms. Assume

1. H(C x) = C(T x) for every closed x.
2. C identifies distinct T-fixed classes U,V.
3. If C x = C y then x = y or T x = x.

The proposed default kernel implies 2 and 3. Condition 2 uses the existence of two distinct default readers, for instance [Y₁ and Y₂](../readings27/construction.md#3-instantiating-the-table-and-isolating-the-infinite-family). We never assume a decoder. Let

    Z = Ω (λa b.b),       Ω = (λs.s s)(λs.s s).

Suppose that for **one** n ≥ 0 and one closed R we have

    Hⁿ(C Z) = C(R(C Z)).                                             (1)

Then **R(C x) = Tⁿ Z for every closed x**. In particular R cannot recover a representative for any fixed code at the same time. It cannot even send any code to a reader whose re-encoding is H-periodic. The proof uses no property of the way C is written. In 3 it suffices to require singletons over the particular Tⁿ Z being tested for the constancy conclusion. The claims about nonperiodicity use the whole orbit.

Compare the [list argument](../resolution/list-actions.md#consequences-for-all-closed-inputs), where the forest supplies a finite choice of programs. Here there is no need to extract a program from a list, cover all inputs by finitely many tests or assume an informative return everywhere. The conclusion is a constraint on any proposed reconstruction. The [T3 example](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8142400688) implements the update without needing this reconstruction. The related [isolation result](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8141945595) requires two tests with a particular literal list, distinguishes all packets from packs, and concludes infinitude. This result uses a single test for a different conclusion.

## Why one probe suffices

For a fresh f put E = λv.f v. Define the display of Tⁿ x to be x at n = 0 and

    λf.fⁿ (x E)                                                     (2)

otherwise, with x closed. The equation follows by induction. Substituting E for f in the previous display replaces each applied head f by one β step back to f at the corresponding argument. The new λv.E v contracts under its binder to E. No η is used. At x = Z these displays are rigid. Every parallel reduct is identical to its source, since the only redex is the self-reproducing Ω. Different n give different displays by the binder at zero versus a positive depth, and by size at two positive depths. Confluence thus separates their β classes. In particular no Tⁿ Z is T-fixed. Condition 3 implies all these code fibres are singletons and Hⁿ(C Z) never repeats.

By 1 and 3, (1) gives R(C Z) = Tⁿ Z. Reduce R(C Z) to its rigid display by confluence. Lift that reduction to R(C z) with z free, as in [Relevant.Filling.pull](../../formal/FrontierResearch/Relevant.lean). No β step can consume a boundary of an inserted Z, since Z remains an application and all steps inside Z leave it unchanged. At the endpoint refilling z with Z gives the literal display. The display has precisely one subtree identical to Z. Neither any applied f nor the short wrapper E contains such a copy. The filled term may have manufactured this subtree internally, so **two** cases must be considered.

* No z survives. Every replacement gives the same answer Tⁿ Z.
* A z survives. It occupies the only possible position. Substitution then gives R(C x) = Tⁿ x for every closed x. At U and V the left sides are equal and the right sides unequal by 2. This is impossible.

Thus the first case holds, as claimed. The input test extends the [rigid marker argument of #195](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dde4abed7877944bdc96303978318f77dbe41b08/notes/wave27/example/diagonal-application.md) to the entire sequence of nontrivial output shapes.

## Consequences and controls

* No positive power of H is C composed with a single closed recovery program, even on codes. For (1) would force that power to be constant on codes, whereas the orbit of C Z has no repetition.
* The same obstruction applies if R looks at any finite tuple of observations of the starting state, at arbitrary times. Substitute the corresponding expressions into one unary program. Even a different program chosen for each input cannot handle C Z if each candidate is required to re-encode some code to a periodic value. For example, if C(R(C U)) is periodic, no n,j can give Hⁿ(C Z) = C(R(Hʲ(C Z))). The input at U stays fixed. The two exponents are independent.
* At each n the constant R = λz.Tⁿ Z does satisfy (1). Identity encoding, with H = T, gives the other case of the display argument if condition 2 is removed. If one drops 3, take constant C and H equal to the identity. Then even the re-encoded periodic value is possible.
* An extensional computable operation on names need not be a closed λ term. In particular, given syntax of a code one may search for a witness to membership in the image. That search may choose different representatives when given two convertible spellings. Neither that search nor mere range containment supplies R.

The [next test](escape.md) treats the objection that a recovery routine need only work **outside** the code image. The central open question is about fixed points. A term avoiding reconstruction can have a nonrepeating orbit.
