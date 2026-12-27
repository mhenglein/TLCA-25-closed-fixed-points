# D26-2108/A binder checkpoint

Question. Does LA's grouping step preserve the complete closed fixed set when
root-active open bodies are grouped by a shared active pattern? Focus on the
claim that one filled beta-coincidence at two different fillings is enough.

Pinned source. `779e9762f19ac47d5ebc4315a6453ad8c396325a`. LA report SHA-256
`a75f10dab1a5f1715aea987d9640bea3a5ded3c2851444ddb0c89351b759394f`.
Working note SHA-256 `191ff6527fb96574bb685d0f0f4106c3d8d55d276ef1a2686b886bbf5bbc40f9`.

Route. Reconstruct the pattern relation and its transport through a beta
conversion. Test a redex at a hole operator, a hole under a binder that refers
to the binder, repeated holes after copying, and a single closed coincidence.
Check that the grouped composites `D U = beta R` and `U D = beta id` are only
used on fixed tuples, with no eta step.

First falsifier. A reduction under `Omega (lambda x. h x)` with the filling
`h := I` gives `Omega (lambda x. x)` while another filling leaves `h x`.
Any transport that treats the new hole as an ordinary free term captures or
loses `x`. The binder-aware abstraction promised in the note must repair this
with an explicit parameter `q x`.

Current status. No direct mathematical counterexample yet. The grouping is
plausible conditional on a fully stated binder-aware pattern-transport lemma.
The note's paragraph does not prove that lemma for holes copied into different
binder environments, nor does it derive the claimed open factorization from a
single filled coincidence. This is the remaining audit target.
