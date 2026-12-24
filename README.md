# Lattice packing and covering in dimension 24

[Read the paper (PDF)](paper/Leech24-Packing-Covering.pdf) · [LaTeX source](paper/main.tex) · [Lean verification](lean/README.md)

The manuscript studies the optimal lattice packing–covering ratio in dimension 24, the equality case for the Leech lattice and quantitative stability. The Lean proofs and their correspondence with the manuscript await independent review.

## Contents

- The [English manuscript](paper/README.md) is the 22 December 2026 version. The directory includes the figures and computational checks. Compile from the paper directory. Two [clarifications](lean/DISPLAYS.md) concern the positive part after (14) on page 10 and the counting convention in Table 15 on page 54.
- The [Lean 4 formalization](lean/README.md) states both results in [Euclidean coordinates](lean/Leech24/Specification.lean). See [optimality and uniqueness](lean/Leech24/SpecificationMetric.lean) and [stability and reconstruction](lean/Leech24/SpecificationProof.lean) for the proofs of these statements.
- The [statement index](lean/MANUSCRIPT.md) and [formula and table index](lean/DISPLAYS.md) connect the text to the formalization. The [coverage notes](lean/COVERAGE.md) describe alternative arguments. The [dependency table](lean/DEPENDENCIES.md) shows the modules reached by each main proof.

## Verification

The [build, axiom audit and kernel replay](lean/validation/v1392-clean-replay.log) cover 1,392 source modules and the root. The recorded run began with an empty project cache and reused the pinned external packages. The only transitive axioms reported were `propext`, `Classical.choice` and `Quot.sound`.

Each directory includes its own SHA256SUMS file. Run the checks from the corresponding directory. To reproduce the full Lean check with the toolchain listed in [lean-toolchain](lean/lean-toolchain), use

```sh
cd lean
sha256sum --quiet -c SHA256SUMS
lake exe cache get
python3 -B verify.py --replay
```
