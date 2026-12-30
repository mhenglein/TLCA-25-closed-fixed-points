# A single program for readers with bounded extra depth

S26-2040/C0. 27 December 2026. Ordinary proof for #149. Use statement.md and the game in normal.md. Here the reader is allowed the entire root prefix through depth j+a at depth j. The integer a≥0 is fixed. G is closed and G z has no abstraction reduct. An observation at one site can examine the other sites. We will not assume that the same list index can safely be reused across them.

## 1. Why change the call?

In the earlier U, at the end of arbitrarily many literal G wrappers the final right child of a call is a lambda containing its label. An adaptive reader can notice the binder. Two right moves before the forced left move do not suffice to blind such a reader. We want two possibilities at a fork with identical depth-a prefixes. One requires going left, the other right. An extra final operand with no input is needed in the short case, and its visible prefix must look like the long case.

## 2. Finite construction

Write [k] for k successive operands I=λx.x, with no enclosing tuple. Let k=a+1. The dashes in d₁…dₖ below stand only for lists of distinct vacuous binders. Use

    J = I [k],       T₀ = I,       T_{i+1} = J T_i,       T = T_{a+1},
    G* = (λd₁…dₖ.G) [k].

Take closed normal Q and S with Q I →* G* and S I →* T. Guarding every application by a fresh variable and supplying I gives such terms. In the following λ lists, e ranges over k+1 fresh vacuous binders. Define

    D   = λd e₁…e_{k+1} q b r q' c.q I
    C   = λd e₁…e_{k+1} q b r.d I [k+1] S I I I I
    W(x) = x C [k+1]
    P(t) = λx d₁…dₖ w.x D [k+1] Q t (x x [k] W(x))
    R(s,t,u) = P(s) P(t) [k] u
    U_a(t) = R(t,t,T).

This is finite syntax. P(t) is normal outside its label. Choose binders fresh for arbitrary open labels.

The first contraction at the prefix P(s) P(t) makes a lambda with k+1 unused binders. Its body is

    K(s,t) R(t,t,W(P(t))),       K(s,t) = P(t) D [k+1] Q s.

Consume the k+1 remaining operands, all discarded. The following calculations use no reduction inside a label.

    K(s,t) →* D D [k+1] Q t (D D [k] W(D)) Q s →* Q I →* G*
    W(P(t)) →* C D [k+1] Q t (C C [k] W(C))
             →* D I [k+1] S I I I I →* S I →* T.

Hence from any R(s,t,u) there is a reduction to G* U_a(t), and G* →* G. In particular λt.U_a(t) is the promised fixed point program. The left head histories and the final right operand are separate. The renewed final operand can be restored to the exact T even when the previous one has been reduced beyond it.

## 3. Marking, overlaps and a hidden decision

Mark the whole R with its k+1 operands, allowing any last operand u. Before the prefix P(s) P(t) fires, all proper work other than that one step is in s,t,u. At this prefix step, immediately transfer the mark to the whole R(t,t,W(P(t))) inside the pending body and increase age, before firing any of the unused binders. There are no variables from those binders in it. The surrounding pending applications are no longer part of the mark.

The power cut and replay of readings.md §1 hold unchanged. On the prefix step the cut at the new mark can discard the k+1 operands and use K(s,t)=βG for the missing layer. A marked root is still an application and cannot itself cross a binder from its exterior. A path from a marked R to an abstraction would yield an abstraction after cutting and hence contradict a zero power by confluence. Thus arbitrary R with labels and last argument open only in the global names are zeros. In restoring a cut, finish the chosen number of renewals as in §2 including the new terminal supply. For zero renewals use the current whole R. The renewed labels are always reducts of the initial input label along a history from U_a.

Opposite marks from distinct labels cannot agree at a root. A proper occurrence of a marked R inside another lies entirely in s,t or u. In fact P outside the label has normal syntax, and the I operands are normal. The proper prefixes of the left application spine have fewer operands than the required fixed k+2 after the head lambda. They cannot be another whole R. Thus in an outermost marked region its owner's cut gives a power and any other cut leaves an R, possibly changing either label or the entire final payload. This is why u was allowed to be arbitrary. The common-exterior alignment of readings.md §3 now applies, including after any prescribed prefix.

Here is the observation about finite prefixes. For every m≥1 and any s,t,u the call R(s,t,u) reaches (G*)^m U_a(t), written as m literal applications on the right, with **no** reduction of the G* terms. Any remaining free z comes from t. A successful route at the outside must turn right at each G* and left at the root of the final U_a(t), since the terminal T is closed. All these expressions, including the case of no G* in front of U_a(t), agree through depth a at the root. The left child is either G* or P(t) P(t) [k], and these agree there with J to the required depth because of their k applications with right child I. The right branch T of the short case continues the same visible pattern. More precisely, for each 0≤i≤a, each such expression and each T_j with j≥i+1 have identical prefixes through depth i. Prove this by induction on i, comparing the two children. Neither bound nor free names at deeper positions can affect the comparison.

Consequently any fixed-word result in readings.md §§2–4 holds for this new program. In the disjoint path trick use 1+i rather than 2i extra renewals in entry i. The distinguishing choice is immediately L at the end of the right moves, with no reliance on a lambda test. The additional argument work, including any edited label in u, is discarded in the first of those renewals. The rest of the finite-list proof uses only the zero, cut and overlap facts just checked.

## 4. Suppression after an arbitrary prefix

Consider any fixed finite exterior with free z only inside disjoint specified reducts of R (the labels and last arguments have no free names except possibly z). All regions may have different histories and may be under binders. Starting there one can generate any number L≥1 of equiprobable actual reducts in which an adaptive reader succeeds in at most one entry.

For each indicated region take a fresh cut above all ages in its history and join to an actual reduct of the corresponding open power at a different variable. Replay with calls restored. Thus all free z is inside disjoint **current whole calls**. Fix the resulting expression. At each such call position r let |r| be its edge depth from the root, including binders. Let A exceed the maximum depth of a call on this finite list. With no calls the conclusion is immediate. In entry i, 0≤i<L, unroll at position r exactly A−|r|+i more times to the uncontracted G* stack and U_a as in §3. Every new terminal call is at depth A+i.

Compare entries i<j. All trees agree through depth A+i+a, by §3 at every corresponding call. Thus until depth A+i the reader must make exactly the same choices in both, even if it inspects unrelated siblings. If successful in both, it must have entered one of the designated regions and followed right applications to depth A+i. Now it must go left for i and right for j. This contradicts equal observations. The argument works if the exterior also contains independent identical external data but no other counted z. Entry-specific information about these hidden choices must not be supplied to the reader.

## 5. The induction, including leakage through a sibling

Suppose b≥2 pairwise inequivalent closed labels have equal values under U_a. Fix actual histories to a common reduct and a positive age bound p as before. Let d≥0 and n≥p(d+a+1). For any E=βG^n z and ε>0 we construct a finitely supported distribution on actual reducts of E satisfying both of the following.

* All supported terms have the same prefix through depth a, with no free z there.
* Every deterministic reader permitted the global prefix through j+a at depth j has success probability at most b^(−d)+ε under this distribution.

For d=0 the fixed-word estimate from §3 suffices. Apply the fair word law with exponent a+1 in the bound. The infimum probability is at most b^(−a−1)<2^(−a). A free z through edge depth a would give probability at least 2^(−a) by its one route prefix. Choose a single further reduct without such a z.

For d>0 align the b readings with E as in §3. This gives a common exterior H with no free z and one owner at each surviving placeholder. At a placeholder, its owner's actual filling is a reduct of G^r z, where r=n−j and j≤p. In each other row the filling is a reduct of some R(s,t,u) with possible free z. All these fillings have no local free names.

**Match the visible prefixes at the site.** For each nonowner filling join to the spelling G^r U_a(t) given by r forward renewals from its own original R(s,t,u). Here r≥1. Project to G^r z using that U_a(t) is a zero. For this projection use a separate fresh placeholder in place of z and restore the name in the open exterior afterwards. Join all these open exteriors and the owner filling to a single actual reduct B(z) of G^r z. Replay on the filled arms. The owner has reached B(z) and each nonowner has the same exterior with every z replaced independently by a reduct of a call. No release of equality between edited labels is needed.

At this site give the owner the distribution from the induction hypothesis for B(z) at depth parameter d−1 and the same ε. Choose one supported B₀(z) and replay the path to it on each nonowner arm. Thus each nonowner has B₀ with the z sites filled by reducts of calls. Apply §4 to each such arm with L chosen so 1/L≤ε. This work remains strictly below depth a in the sense of greater edge depth. All owner and nonowner realizations now agree through depth a and have no free z in that prefix. Within each nonowner the success probability is at most ε for any reader. We may select these distributions separately for each surviving site of H.

**Combine without giving the reader a correlated key.** Draw a uniform row. Conditional on it draw the choices for the different sites of H **independently**, reducing each occurrence separately. This is a finite distribution on actual reducts of E even when several occurrences initially had identical text. All resulting samples agree through depth a. Until the reader first enters a site, every observation and therefore every choice is identical. Indeed on a visit at depth j before entering a site of depth t, it can read down to depth j+a anywhere, potentially arbitrarily far into a *different, shallower* site. We address that point below.

The correct restriction for using a site of depth t is to condition on the samples of all **other** sites. On the path to this site, a reader at j<t can inspect only its fixed initial prefix through relative depth a. But a shallower sibling can reveal its own row, which can change the choice of a deeper site. Thus equal local prefixes alone do **not** make a common first site for globally inspecting readers. To prove the claimed bound one needs joint prefix agreement through max-depth(H)+a or another argument. This is the pending step. A reader with lookahead restricted to the subtree of its current node would be covered by the local prefix argument, since off-path sites cease to be seen after a different branch is chosen.
