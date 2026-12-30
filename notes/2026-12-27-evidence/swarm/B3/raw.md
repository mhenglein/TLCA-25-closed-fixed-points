# For R4 via C0 | symbolic paths and point of failure

These are the scripts I attempted, not valid merger witnesses. The guard mismatch in report.md takes precedence. B below denotes B₀. Write O_k(z)=Ω k V(k,z), E_k(z)=(λu.O_k(z)) I P, X=B M B D I P, Y=M M M D I (M M) B D I P. All macros from LB/candidate.md, with C_m(t) the left-associated application of λy₁…yₘ.t to m copies of I, all y fresh. D_h wraps exactly the two designated guarded K terms in D in C_h after guarding. Y_h changes just the first D to D_h. Put d_h=C_h(K).

## Full mark convention

Encode p then q as unary (ones then zero), then c,x, each of p left sources, each of q right sources, T. Encode a variable as 00 then its unary de Bruijn index, a binder as 01 then body, and an application as 10 then its children unless marked, in which case use 11. No other marks or suffix. In the following lists mark the next supply on the indicated spine only, plus the explicitly simultaneous selections. At guard restoration mark I δ and all I m created by substituting for the decoder j in a protected application. At a dummy chain mark its innermost application on the supply spine. All other subtrees idle. The trailing P of every field idles.

## Control p=8 q=18

c=d₃₆, x=Y₁₈. The proposed left sources S₀(h)…S₇(h) at h=18 and proposed end are below. The suffix after D_h consists of the six arguments I, M M, B, D, I, P.

    S₀  M M M D_h I (M M) B D I P
    S₁  (λl d.d) M D_h I (M M) B D I P
    S₂  (λd.d) D_h I (M M) B D I P
    S₃  D_h I (M M) B D I P
    S₄  (D_h body after supplying j=I, still binding r s t u) (M M) B D I P
    S₅  (λs t u.O_{d_h}(s s)) B D I P
    S₆  (λt u.O_{d_h}(P)) D I P
    S₇  E_{d_h}(X)
    end F_{d_h}(Y)

Use three M supplies, j, r plus guard restoration, s, t plus old P→X, u plus B M in X. At S₄→S₅ the inner raw j was not supplied I in the Python installation. The script does not restore literal V there. Right sources intended at r=0…17 are F_{d_{36-r}}(Y_{18-r}), stripping the two outer chains and two D chains. At 18 this gives the proposed end. The controller also checks its own literal F at the first right source.

## Nine rounds, q=20

c=d₄₀, x=E_{d₂₀}(P). Proposed left sources are x, F_{d₂₀}(X), then F_{d₂₀}(S₀(0)) through F_{d₂₀}(S₆(0)). Proposed end F_{d₂₀}(E_K(X)). In round one take outer u and old P→X. In round two take B M inside X. Then the first seven control transitions inside the same old child. Failure at round seven is the same S₄→S₅. In round eight the intended old s s receives B, in nine t would fire with the second old B B→X. This is the child of the first start, not its tail. Right sources F_{d_{40-r}}(E_{d_{20-r}}(Zᵣ)), r=0…19, where Z₀=P and Zᵣ=X for positive r. Strip both pairs of dummy chains throughout and take P→X only in round one. In the proposed fresh-binder calculation the two first starts cancel under projection. The projected split would start at E_K(X), take u, then the same rounds 2…9, and leave the old E_K(X) again. The restricted opposing path would idle. No old-to-print switch was witnessed. This is a diagnosis of the attempted script, not a result about an accepted trial.

## Off-key control

p=1, q=0, c=Ω, x=b(Ω), mark the root only and use T=F_Ω(b(Ω)). The standalone unfolding works for either consistent choice of F. Ω has just itself as reduct and K is an abstraction. Mixing the Python spelling of F in this record with the controller's reconstructed spelling fails the literal zero-round check. No approval inferred for that mixed record.

## First wrong bit source

With b=body, 0=operator, 1=operand, the path from V is b00000bbbbb01101bbb. Replacing every 0 by 01 and appending 00 follows the inserted guard. From a half the path is b001bbbbb1b0101010101bbbbb0111011bbb00. The variable field is 000 for the named version, versus 00 followed by thirteen 1s and 0 for the fresh version. See capture.log. No claim of β-inequivalence follows from this mismatch.
