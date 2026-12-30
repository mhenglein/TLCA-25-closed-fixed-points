# B3 | S26-2040 | stop on literal discrepancy

**First independent assessment superseded.** The sealed Python half and the controller's reconstructed half disagree on a guard variable. The actual Python term uses index **0** where the mathematical template and the object-level decoder require **13**. This refutes the claimed literal agreement of the installation and the checked field. It invalidates the proposed direct restoration step. It proves neither merger nor separation. P =β b(K) is **UNKNOWN**. No change to a fixed-point count is justified.

Question under #150, attempt 1. Can the first nine-round split open two old levels and use an alias of K with a long key proof to merge the actual installed P and b(K)? The calibration and off-key case are controls for this one test. No other variant or parallel verdict was consulted. The first independent sketch is preserved in first.md. Its assumption of fresh protection failed when checked against the constructor. Stop per sealed candidate instructions.

## Counterexample to literal agreement

Read LB/candidate.md lines 130-148, 256-263, 267 and 284-292. In the first front template of V the body under the raw λj begins with an application. Its path, using b for body, 0 for operator, 1 for operand, is

    b00000bbbbb01101bbb

The binders from the inside out are j, _, _, z, y, t, g, f, a. This site is above the translated controller, so the bodies of U₀, W₀ and K are irrelevant. Python prot retains the binder names and replaces m n by (j prot(m)) prot(n). At this application its newly inserted j refers to the nearest binder, raw's j. In contrast, protect Z descends under nine binders and puts V(9+4) there, referring to the decoder's j outside r,s,t,u. The Python half calls prot on the named result of listterm, without first freshening this inner binder. Converting to de Bruijn syntax afterwards preserves the capture.

From the half, the guard variable lies at

    b001bbbbb1b0101010101bbbbb0111011bbb00

The path into the protected V replaces an operator edge by 01, preserves an operand edge, and ends with 00. capture.py finds this application directly in the frame and reads back 0 through half on a small substitution. The surrounding spine is invariant under every substitution of the missing controllers. This is a binding difference, invariant under α-renaming. After j=I the raw-bound variable stays neutral, so there is no corresponding I application to contract in the restoration round. Also, the checker starts from a field whose terminal P it builds itself. A right source using the Python field differs already in that terminal. These are literal failures independent of budgets. I make no inference that the two spellings are β-inequivalent.

## Evidence before stop

Raw paths and exact marking recipe for R4 are in raw.md. Those paths record the first failed implication. No valid same-installation collision certificate, approval, minimum, or common reduct of P and b(K) was obtained. The two-start script at rounds 1 and 9 was a proposed old-to-old comparison. It cannot certify a switch to a print. This is the difference from payments §2 and the fresh templates in padded-minimum §3, which require capture-avoiding protection. The small-frame assertion for literal V passed and the one for B failed (21676 bits directly versus 25888 under fresh guards). That failure led to capture.py. The symbolic length log assumes fresh guards and must not be used as measurements of Python install.

Independent of the spelling error, C_m(K) has join cost exactly m since K is an abstraction. The Lean check below allows arbitrary reductions inside K. The control at p=8, q=18 compares 36 to i+35. At p=9, q=20 the comparison is 40 to i+39. Both numerical tests would pass at 0 and fail at 1. Neither word gets index 0. For the separate off-key Ω the cost is infinite, which does not waive the source check.

For any binary word w with n ≥ 128 the exact assigned index is

    i(w) = int₂(1w) + 30321527901930490590496.

This includes all attempted scripts, valid or otherwise, without expanding an integer with trillions of bits. For shortlex rank r=int₂(1w)−1 the excess over r is the running maximum of zero and floor(w)−r, by the previous+1 rule. At fixed n,p,q the cheapest lexicographic parse uses p+q+3 trees. Each first tree can be 000, leaving all excess bits for the unary index of the last variable. Its prefix 00 beats all other root forms. This needs n≥11+4(p+q). It suffices to check these first words for p≤8. index.py gives the maximum 30321527901930490590497 at n=71,p=8,q=7, rank 4717718768054198861823 and floor 35039246669984689452320. Shape precedes closedness. For n≥128 the floor is below 5^8 n^10 < 2^(n−1), by the initial inequality and the consecutive ratio. So no later excess can be larger.

In the fresh-guard arithmetic only, the proposed p=8, p=9 and off-key words have respectively 31103932260000, 44315133411257 and 2667827912284 bits. For those formal words use the displayed exact integer expression with raw.md. There is no single word simultaneously having both disputed field spellings. I stopped before constructing further variants or pricing any changed installation.

## Checks and boundaries

Pinned HEAD and origin/main 779e9762f19ac47d5ebc4315a6453ad8c396325a. Formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7, no tracked differences in formal. Candidate SHA-256 a81cf79b7abae3bb9042e3ff1f95cc3b8f2c5f15816866d90a30d67a2c1362fe, constructor 8f1d6517393e3dcae43881da5cd5f6b967a760493ebcbcd185c6b0d9839711f6 with final newline. The five published component digests matched, which does not check the later named protection. Local SHA-256 values in SHA256SUMS. Commands in B3, Python 3.12.5, deterministic, no random seeds.

    python3.12 -IB capture.py
    python3.12 -IB index.py
    python3.12 -IBu lengths.py
    python3.12 -IB small.py
    python3.12 ../lean-slot.py < private-test.lean

capture.py PASS reproducing 0 versus 13. index.py PASS. lengths.py completed after dropping an oversized memoization cache. small.py FAIL as expected at the half assertion, preserved for diagnosis. An initial scratch variable collision and operator-path typo were corrected before relying on the checks. Only reviewed hash-locked constructor definitions were used, with install and CLI excluded. No materialized installation or object interpreter execution.

Lean PASS via shared slot, one thread and warnings as errors, importing FrontierResearch.Directed.Delay. B3.snoc, peel, lower and exactPrice concern the literal left spine chain n (suspend n (lam u)). exactPrice proves an n-round path and a lower bound of n on every sum to a common reduct with lam u. Axioms propext and Quot.sound. It assumes an abstraction, no normality. It does not check the controller, capture, or either complete certificate. No builds or repository checks were needed for this read-only diagnostic.

**First unresolved implication and next test.** Before using any accepted link for the external F, prove the controller reconstructs that same syntax. C0/LB should first test a fresh decoder guard name disjoint from raw's j and compare the entire protected frame with protect Z, including both front and back and the old slot, before sealing a new hash. I did not change B. No restriction to selected or observable fixed points was made. All closed β-classes, including divergent indistinguishable ones, remain in scope. No η. No conclusion on Q001.

All B3 paths released to C0 for local handoff to LB and R4. No retained ownership, external writes, messages to other workers, or changes on main.
