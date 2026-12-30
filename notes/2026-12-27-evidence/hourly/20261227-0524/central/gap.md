# Approved addresses are separated by the cost of the written endpoint

H27-0524, same fixed v2 schedule. The [first delivery review](../delivery/report.md) suggested preloading the fields of a later literal packet into a shorter-address input. This cannot happen as suggested in this schedule. Here is a stronger two-sided separation. This argument uses the physical length of the endpoint bit string and both script paths. It needs no assumption of merger except where explicitly stated.

Write τ_v for the length in bits of the final T in the approved record of index v. For every two approvals v<w, regardless of key,

    w−v > 2^(τ_v−2) + 2^(τ_w−1).

Indeed the prefix up through both lists of source trees is self-delimiting. The unary budgets determine their numbers and the trees are all self-delimiting. This includes empty lists. With this prefix fixed there is at most one final T for a valid script. In particular evaluate the marked left arm with the prescribed inside-first choices, or use x if p=0. The plain endpoint has a unique encoding. Its root code is 10 since it is a reduct of F_c(x) and the root is an application with zero operator. It cannot change to a variable or a lambda.

In the block of words with the same total length and same prefix before T_v, all suffixes beginning 11 are later, and none work. There are 2^(τ_v−2) of them. The analogous block for w begins with 2^(τ_w−1) suffixes starting with 0 that all precede the approved one. The two blocks are disjoint. At different lengths shortlex orders the earlier block first, including if the prefixes themselves coincide. At equal length distinct valid records cannot have the same header and sources and self-delimitation precludes nesting of their prefixes. Thus all these other ranks lie strictly between the two approvals. The committed index rule visits every binary word, including failed parses, with strictly increasing indices. Padding can only enlarge the difference. This proves the inequality.

Consequently x_v cannot literally preload w−v old fields even with arbitrary closed keys, or already be an open-field stack of that depth with a closed input. On its left path each such closed protected field application root persists in T_v and is distinct. On its right path the entire input travels once in the old child and there is also the new outer field. In particular τ_v≥2(w−v+1). This contradicts w−v>2^(τ_v−2). The same obstruction applies whenever that many nested permanent application roots are already in the written T_v, irrespective of how they got there. It does not bound the number of fields that a later computation can manufacture. The symbolic identity in switch.py is algebraically correct but cannot be installed at the proposed addresses.

At the final approved front w of [tail](tail.md) put h_w=a(x_w). We have h+i≤h_w+w≤h+i+δ−D. If w<i then

    h_w > h + 2^(τ_w−2) + 2^(τ_i−1).

If w>i then

    h+δ > D + h_w + 2^(τ_i−2) + 2^(τ_w−1).

For w=i the actual remaining length is h+δ−D. If D=δ it is a shortest input reading at another minimum (the very same minimum when w=i). If the initial minimum is chosen with least address, D=δ implies w≥i. No assumption of the latter inequality in the other cases.

[Gap.lean](../../../lean/hourly/20261227-0524/central/Gap.md) checks the numerical implications under the two ordered blocks and the nondecreasing padding offset. The deterministic parser, approval conditions and persistence of old field towers above are ordinary. The original reviewer independently passed the literal preload exclusion. A preloaded word with different spelling remains possible only outside this precise count, for instance if many levels have not yet been exposed on the submitted paths.
