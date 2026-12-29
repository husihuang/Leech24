# Lattice packing and covering in dimension 24

[Read the manuscript (PDF)](paper/Leech24-Packing-Covering.pdf) · [View the LaTeX source](paper/main.tex) · [Inspect the Lean statements](lean/Leech24/Specification.lean) · [Reproduce the checks](#reproduce-the-checks)

How much must the balls in a lattice packing grow before they cover all of 24-dimensional space? The manuscript proposes a computer-assisted proof that the smallest possible enlargement factor is $\sqrt{2}$, attained only by the Leech lattice up to similarity.

## Main results

**Theorem A · Optimality and uniqueness.** For every full-rank lattice $L$ in $\mathbb{R}^{24}$ with packing radius $r(L)$ and covering radius $R(L)$,

$$
\gamma(L)=\frac{R(L)}{r(L)}\geq \sqrt{2}.
$$

Equality holds exactly when $L$ is a scaled orthogonal image of the Leech lattice $\Lambda$.

**Theorem B · Stability and reconstruction.** Normalize both lattices to have packing radius one. Let $\Delta(L)$ be the minimum of $\lVert P^\top P-I\rVert_F$ over linear maps $P$ with $P\Lambda=L$. Then

$$
\gamma(L)^2\geq 2+\min\{10^{-6},\Delta(L)/12\}.
$$

The inequality is strict unless $L$ is isometric to $\Lambda$. When $\gamma(L)^2\leq 2+10^{-6}$, the nonzero vectors of squared length below five determine a positive definite linear map taking $L$ to an isometric copy of $\Lambda$.

## Where to start

The [23 December 2026 manuscript](paper/Leech24-Packing-Covering.pdf) states both results on pages 1–2. The proof starts with a single class modulo $2L$. Its short representatives give a nearly orthogonal frame. Two estimates of the same Gaussian sum then constrain a finite quotient. The final geometric argument uses deep holes to control the remaining deformation.

| To examine | Start here |
| --- | --- |
| The main argument and numerical certificates | [Reading guide and build instructions](paper/README.md) · [Verification protocol](paper/verification.tex) |
| Definitions of the lattices, radii and distortion | [Specification.lean](lean/Leech24/Specification.lean) |
| Proofs of the two formal statements | [Theorem A](lean/Leech24/SpecificationMetric.lean#L79) · [Theorem B](lean/Leech24/SpecificationProof.lean#L40) |
| Correspondence between the paper and Lean | [23 statements](lean/MANUSCRIPT.md) · [110 formulas and 25 tables](lean/DISPLAYS.md) · [Differences in proof methods](lean/COVERAGE.md) |

## Research contributions and AI use

We asked GPT Astra whether the Leech lattice is, up to similarity, the unique minimizer of the packing–covering ratio in dimension 24. We pursued this question through several rounds of discussion with the model.

GPT Astra found the computer-assisted proof presented here and helped draft the manuscript, develop the computational checks, and formalize the results in Lean 4. We used Lean 4 to verify the formal proofs of Theorems A and B. Codex later helped organize the repository and rerun the computational checks.

## Reproduce the checks

Run the following commands from the repository root in a POSIX shell. Each block leaves the working directory unchanged. The [paper checks](paper/README.md) and the [Lean project](lean/README.md) can be run separately.

**File integrity.** Use GNU coreutils to verify the manuscript, proof sources and recorded logs before editing.

```sh
(cd paper && sha256sum --quiet -c SHA256SUMS)
(cd lean && sha256sum --quiet -c SHA256SUMS)
```

**Manuscript computations.** The 26 suites require Python 3.10 or later with assertions enabled and use only the standard library.

```sh
(cd paper/verification && python3 -B run_all.py --all)
```

**Lean verification.** Use Linux with Git, elan, Lake and Python 3.10 or later. The project pins Lean 4.24.0 and its dependencies. The recorded clean build, axiom audit and kernel replay took about eight hours with prebuilt dependencies. Timings depend on hardware and cache availability.

```sh
(cd lean && lake exe cache get && python3 -B verify.py --replay)
```

The [recorded kernel replay](lean/validation/v1392-clean-replay.log) covers 1,392 project modules plus the root. The [axiom audit](lean/validation/v1392-axioms.log) reports only `propext`, `Classical.choice` and `Quot.sound`. The [computational log](paper/verification/verification-log.txt) records a separate run of the manuscript checks. Some of the numerical checks share inputs, as described in Appendix I. The Lean proofs do not call these Python tests.
