# H27-0423 checks

Private diagnostics on main 2d6fe3160a8816a06a16f183d0a870122a509a89. Source versions and input digests in [version.log](../../../../../results/dec27/hourly/20261227-0423/central/observations.md#out-19). No seed is randomized. The integer 41158 is the site number from the finite control. Commands here run in this central directory.

    bash ../../20261227-0121/anchor/check-version.sh >version.log
    bash check.sh Frequent.lean Support.lean Depths.lean
    shasum -a 256 stdin.lean
    grep -nE 'sorry|admit([^a-z]|$)|^axiom |warning:|error:' stdin.lean stdin.log
    for f in delayed suffix depth_control
    do
        python3.12 -IB "$f.py" > "$f.recheck"
        cmp "$f.log" "$f.recheck"
    done
    python3.12 -IB ../lowexit/overlong.py >overlong.recheck

PASS. The grep has no hits. The runner concatenates the previous private 03:24 input, Live.lean, Frequent.lean, Support.lean and Depths.lean and passes the result to the common lean-slot.py serialiser. Lean 4.33.1 final stdin digests and optional predecessors are in the manifest. The latest one is 5d70189ff6a7003902dd9f64812d2a4eeca329fcedf55e923ebe3c73c708c0fa. The theorem statements were read back including the binder, alignment, cost, dimension, rank and walk assumptions. Only standard axioms appear. These are local implications. The selected labeled cubes, persistence, no-escape interpretation on actual cuts, stationary charges, v2 enumeration and assembly are NOT verified by these Lean declarations.

Finite controls, Python 3.12.5. All three repeat runs matched exactly. The last replay passed 464 rows. The delayed control uses the variant3 definitions and the already-delivered front. The full quotation controller was not materialized. Keep height conclusions conditional on correct installation. The finite check with 1,020 copies does not establish a general impossibility. See delayed.md and shield.md for ordinary obstructions. The suffix replay checks one finite comparison in two layers. The erasure and lambda counter-controls in depth_control.py test the quantifiers. Review the early failed logs separately. The initial arithmetic bound missed an extra product estimate and a tactic for contradiction was unavailable. The open-depth enumeration first counted the variable itself, a strict ancestor error. The initial letter comparison confused a singleton word with its integer. Corrections and unsuccessful logs retained. The local terminal hook misidentified a short Lean hypothesis name as a Salesforce invocation before executing the first write. The actual proof names the fieldSupport hypothesis in full. No Salesforce work was attempted.

Repository checks and reproduction runner NOT RUN. Private scratch and issue coordination only. No organizational, formal tree or installation changes.
