# Two literal parameters with a key list fixed before any approvals

27 December 2026. C0. Use plan.md and its base. This is a different installation. In particular no trial address is allocated on the key list itself.

## Installation

Use two five/three literal lists as in heights §§2–4, with the extra tail rule of reviews/heights. Write L and J for the output abstractions. Use exactly the retained normal halves of heights at the objects below. Brackets mean the literal λt.t x y. All the displayed operations are templates, with capture avoided. I, Ω are the usual identity and self-application loop.

    K = J(I)                      q(a,x) = J([a,x])
    V(c,x) = L([c,x])             F_c(x) = Ω c V(c,x) P
    P = B₁ B₁ →* F_K(P)           B = R R,  R = λs.F_K(s s)
    T(c) = Ω c V(K,B) P           G_a(x) = F_{q(a,x)}(x).

Here B₁ is called B in heights. In particular the P decoder really gives K in both places. No recursive argument is used in those positions. No η is used. Closed normal half B₁ contains the guarded spelling of K and V with its old supply s s. The two P occurrences at the output are distinct.

J links just the following literal packets to I. All c range over **all written closed terms**, in any computable complete order independent of the trial results.

    [P,P],  [P,B],  [B,B],   [P,T(c)],  [B,T(c)].

Use trivial I on both sides for an unused slot. Every nontrivial packet is a pair and not I. A beta join to I after supplying J is characterized by the single block of these packets and I, by C021. In particular

    q(a,x) =β K iff (a =β P and x =β P) or
                     (a =β P or a =β B) and (x =β B or x =β T(c) for some closed c).    (1)

Pair cancellation proves the reverse implication from the kernel as well as ruling out bare I. No distinctness assumption. For a fixed x of G_a, if x =β T(c) then c =β q(a,x) by the rigid Ω field. Thus for the two parameters, with q(a,x) =β K, that case reduces to B by T(K) = F_K(B) =β B.

A script consists of a bit selecting a literally either P or B, a closed x and a complete written join

    x ⇒ᵖ N ⇐ʳ G_a(x).                                                       (2)

Use a fixed complete enumeration by full literal scripts, not a search inside the validation of (2). It includes all valid joins, including all divergent x. No spelling of a distinct from the chosen word itself is a permitted input. The first threshold rejects a valid script when j(q(a,x),K) ≤ s, a finite test on both arms. Here j is the least total parallel join length. The budget s and integer d≥0 are computable from the script and its index. Test strengthened rules separately. On approval put just

    [c,F_c^d(x)]  ~  [K,B]              c = q(a,x)                          (3)

on L at the script's address, otherwise print I against I. Order and gaps immaterial for the present statement. Regular choices include s=i+2p+r+1 and d=i+1. A direct test can also reject by a bounded comparison of x to B, or of x to P in the row at P.

Use joint numerical self-reference exactly as for heights, with distinct side flags. A numerical index suffices to construct the normal program texts, K, P, B, q, V, T and the checked inputs, by finite template operations. Computing a print in either list never requires running a term to be printed. Checking a bounded join in a proposed expansion does not require waiting for a lambda evaluation, even of its own generator. The hypotheses on the literal lists here and below are the kernel of C021 and ordinary delivery of the specified packets, with any extra cost assumption stated when used.

## Coverage proof

For an approval the certified solution is fixed by F_c, so F_c^d(x) =β x. Link (3) immediately gives V(c,x) =β V(K,B), hence x =β T(c). By (1), c =β K, and then x =β B. Thus all genuine ends of L are in the one beta class [K,B], *before* using either separation or exhaustivity. The kernel of L on closed inputs is exactly beta. This installation should not be confused with a demand for uniqueness in all the unrelated rows. In particular at every independent c ≠β K the old pair cannot meet any true print or I.

For x an arbitrary closed solution at either stipulated literal parameter, confluence gives a written proof (2). If q(a,x) ≠β K then every finite key threshold admits that proof. The extra rejections just indicated could not hold either, by (1). An approval forces q(a,x) =β K as just shown, impossible. Therefore the key is K. Apply (1), using the rigid field as above. Conversely the P solution at P and the B solutions at both parameters follow by direct unfolding. Thus

    S(G_P) = {P,B},                   S(G_B) = {B}                            (4)

as sets of beta classes, even when they coincide. If P ≠β B, λa x.G_a(x) meets C027 and gives all positive finite counts. If P =β B these sets are singletons.

A useful strengthening follows from the same proof. For an arbitrary a,x, the two extra projection templates T(c) and B may be recognized under any bounded search at the point of admission, with c merely a wildcard. To test a join x ⇒ᵖ Y ⇐ʳ T(c) for *some* c, enumerate the left endpoints. Only Ω u v w are possible. Check that u is closed and v,w are r-round descendants of V(K,B),P. Then take c literally u. Conversely every hit of T(c) has that shape. A bound on the total or on both arms stays finite. This does not decide the corresponding unbounded test. It permits charging repetitive portions of the tester before any actual key print is delivered.

## Boundary

Because of (4), P =β B is itself equivalent to the collapse of the two answers. No argument above separates them. The generic occurrence of c in T(c) makes J(X) against J(I) less restrictive than a direct comparison X against P. This is deliberate. The approval proof only needs contact with T(c), and the terminal field and V(K,B) are completely fixed at that contact. All c, including complicated spellings generated much later, are allowed there.
