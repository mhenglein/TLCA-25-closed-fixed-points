# TLCA 25 · Closed fixed points modulo β

Start with the reading guide in [overview.tex](overview.tex). It explains why the general count remains open and directs you to the specialist arguments. The [project catalogue](https://github.com/mhenglein/TLCA-25-closed-fixed-points#working-papers) links to the reading copies, evidence and scope of formal verification. Codex produced the research drafts and Lean code. These are working papers without external peer review.

Each TeX file stands alone, including its definitions and bibliography. No separate figures or BibTeX files are required. Use Tectonic 0.17.0 from this directory. The first run needs access to the standard TeX bundle.

```sh
SOURCE_DATE_EPOCH=1797120000 tectonic -Z deterministic-mode overview.tex
```

Substitute any other source filename to build that paper. To rebuild all the reading copies from this directory and regenerate the archive with Python 3.12, run

```sh
mkdir -p ../output/pdf
for source in *.tex; do
  SOURCE_DATE_EPOCH=1797120000 tectonic -Z deterministic-mode --outdir ../output/pdf "$source" || exit 1
done
python3 package.py
```

The ZIP includes the license, this guide, the archive builder and all TeX files. The full repository contains the Lean proofs, reviews and reproduction checks. A typesetting run verifies only the publication files.
