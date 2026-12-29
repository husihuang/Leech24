# Lattice packing and covering in dimension 24

**Revised English research manuscript, 23 December 2026**

The manuscript proposes a proof of optimality, uniqueness and a quantitative stability bound for the Leech lattice. A companion Lean 4 project includes precise statements in Euclidean coordinates and their proofs. This version omits names and affiliations. The [contribution statement](../README.md#research-contributions-and-ai-use) describes our role and the contributions of GPT Astra and Codex.

## Changes since 22 December

The paragraph following (14) now distinguishes the argument from its positive part for a negative auxiliary lower bound. Table 15 (source label `tab:C3`) counts vectors in sections with a prescribed signed inner product. The caption now states this convention. Both clarifications leave the bounds and numerical entries unchanged. The opening page records the companion Lean development. The verification code and the certificate data are unchanged.

## Read or compile

This directory contains the [104-page PDF](Leech24-Packing-Covering.pdf), editable LaTeX source and prebuilt vector figure. Use `main.tex` as the root, with a current pdfLaTeX distribution and Latin Modern fonts. Run the following command three times from the manuscript directory to resolve references.

```sh
pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape main.tex
```

The bibliography is built in. No shell escape or external bibliography processor is required. A warning that automatic EPS conversion is disabled is harmless. The figure already uses PDF. To redraw it after changing Table 6, the optional [plotting script](figures/plot.py) uses ReportLab and the Latin Modern Type 1 fonts available through `kpsewhich`.

Page 2 gives a reading guide. The main argument ends on page 21. Appendices A through H contain mathematical details and tests of the hypotheses. Appendix I records the computational dependencies, data conventions and limitations.

## Reproduce the computations

Keep the source files and the verification directory together. From the directory containing `main.tex`, use Python 3.10 or newer without optimization flags. No external packages are required by the 26 verification suites.

```sh
cd verification
python3 -B run_all.py --all
```

The driver launches each test in isolation and stops on failure. Expect the final line to begin with `All 26 selected suites passed`. The full reference run is recorded in `verification/verification-log.txt`. Execution times can vary. To check only the four primary suites omit `--all`. The separate selections are explained in Appendix I.

The English edition adapts the manuscript readers in `audit_bridge.py`, `audit_exterior.py`, `audit_intrusion.py`, `audit_rings.py` and `review_model.py` to extract tables or coordinates from the accompanying LaTeX. The comparison routines and numerical inputs are unchanged. In particular, do not separate the verification directory from the source files. Several checks share coefficients or other data, as documented in the paper.

The local SHA-256 manifest covers all files in this directory tree except the manifest itself. The current directory is the base for the relative paths. With GNU coreutils, use `sha256sum -c SHA256SUMS` before editing the source files.
