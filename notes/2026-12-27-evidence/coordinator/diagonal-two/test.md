# Can two computations force a whole program?

S26-2040/C0. 27 December 2026. #151 8107781568. Base 2d6fe3160a8816a06a16f183d0a870122a509a89. All terms finite, equality pure beta modulo renaming. No eta rule. Local mathematical question only.

Write Ω=(λx.x x)(λx.x x), tag(n)=λx.xⁿ x and E(f)=λu.f u, with u fresh. Take four different natural numbers a,b,r,s. Let A and B be **any** two closed beta-injections on closed terms, with closed L,M and
    A = λx.Ω tag(a) (L x)
    B = λx.Ω tag(b) (M x).
Beta-equal choices of representatives are allowed. For example L=M=I works. Put Z=Ω tag(r), W=Ω tag(s). Closed G and arbitrary integers p,q≥0 are given. Test only
    (G Z) A = A^p(Z A)
    (G W) B = B^q(W B).
The exponent is iteration, not ordinary application to a Church numeral.

Conjecture to attack. These two equalities imply p=q. In fact G is beta-equal to one of
    I (possible only at p=0)
    λy f.f^p(y f)
    λy f.f^p(y(E(f))).
Consequently G has countably infinitely many closed fixed classes modulo beta. The converse in this classification is predicted to hold. A singleton constant operator always suffices for just one computation.

The earlier guarded-representations obstruction requires different values at actual backward histories. These two inputs need be neither fixed nor on such histories. This would block a particular implementation of the paired-spectrum interpolation by even two isolated checks on unrelated inputs. It does not show that an arbitrary operator has these tests or classify the general spectrum.

First falsifiers. An unmarked enclosing syntax could acquire a misleading head through the substitution of A. A program ignoring one of the inputs may work at zero exponent. An argument received under a lambda might only be determined up to eta and the stated three classes could omit a representative. For coverage of the positions, no special assumptions on L,M except as stated. A proof must address all four tags and the zero-exponent cases. A failure of this particular count reduction does not refute Q001.
