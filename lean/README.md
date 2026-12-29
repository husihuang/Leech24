# Lattice packing and covering in dimension 24

This Lean 4 project proves that every full lattice in real Euclidean 24-space has covering-to-packing ratio at least √2, with equality precisely for the Leech lattice up to similarity. It also proves a quantitative stability bound and a reconstruction statement using only short vectors.

## Where to start

1. [Specification.lean](Leech24/Specification.lean) states the two results using only mathlib imports. The definitions give a discrete spanning lattice, its radii, the binary polynomial code and the coordinate model of the Leech lattice. The distortion uses a sum over all 576 matrix entries.
2. [SpecificationMetric.lean](Leech24/SpecificationMetric.lean) proves `Leech24.Specification.theorem_A`. [SpecificationProof.lean](Leech24/SpecificationProof.lean) proves `Leech24.Specification.theorem_B`. Both use the definitions above.
3. [MANUSCRIPT.md](MANUSCRIPT.md) links all 23 numbered mathematical statements to the source. [DISPLAYS.md](DISPLAYS.md) indexes 110 tagged formulas and 25 tables. The [23 December revision](../paper/README.md) incorporates both clarifications, following (14) on page 10 and in the caption of Table 15 on page 54.
4. [COVERAGE.md](COVERAGE.md) describes the main steps, alternate arguments and selected certificates.
5. [DEPENDENCIES.md](DEPENDENCIES.md) lists the modules reached by each main proof, following declaration references inside Lean.

This version contains 1,392 project modules plus the root. GPT Astra helped develop the Lean 4 formalization. We used Lean 4 to verify the formal proofs of both main theorems. See [Research contributions and AI use](../README.md#research-contributions-and-ai-use) for the division of work.

## Main theorems

Open [Leech24/Optimality.lean](Leech24/Optimality.lean). The theorem `Leech24.Packing.theorem_A` says that every discrete full lattice in real Euclidean 24-space has covering radius at least √2 times its packing radius. Equality holds precisely for a positive multiple of an orthogonal image of the fixed Leech lattice. Theorem `Leech24.Packing.normalized` gives the characterization at squared minimum 4 and squared covering bound 2.

Open [Leech24/GlobalStability.lean](Leech24/GlobalStability.lean) for `Leech24.Stability.theorem_B`. With packing radius one, it bounds the squared ratio below by 2 + min(10⁻⁶, Δ/12), characterizes equality and recovers the lattice in the range up to 2.000001. The definition of Δ uses an infimum. Attainment is proved in `Attainment.lean`.

To inspect the exact statements and their axiom dependencies after the build, use

```lean
import Leech24
open Leech24
#print Specification.A
#print Specification.B
#print axioms Specification.theorem_A
#print axioms Specification.theorem_B
#check Packing.theorem_A
#print Packing.packingRadius
#print Packing.nearestDistance
#print Packing.coveringRadius
#print axioms Packing.theorem_A
#check Stability.theorem_B
#print axioms Stability.theorem_B
#check Stability.near_gap
#check Stability.near_recovery
#check SpectrumGrid.rigidity
#check SpectrumGrid.equation_F1
#check Design.spherical_11_design
#check Sections.table_C3
#check Frame.equation_B1
#check PhaseTest.first
#check PhaseTest.second
#check PhaseTest.wrong_branch
#check PhaseTest.strict_steps
#check PhaseTest.missing_frequency
#check PhaseTest.separates
#check PhaseTest.phase_diagnostic
```

## Reproduce the check

The toolchain is Lean 4.24.0. The manifest pins mathlib and all package revisions. Use a Linux environment with elan, Lake, Git and Python 3.10 or later. From the directory containing `lakefile.toml`, check the files if desired and then run the verification

```sh
sha256sum --quiet -c SHA256SUMS
lake exe cache get
python3 -B verify.py
```

The checksum command applies to the distributed files before editing. Lake retrieves compiled mathlib dependencies. The Python driver checks reachability from the root, runs the build and invokes the dependency audit. The [recorded clean build, axiom audit and kernel replay](validation/v1392-clean-replay.log) took about eight hours on Linux with an empty project cache and prebuilt dependencies. Runtime depends on hardware and cache availability. The driver defaults to one Lean worker to limit memory usage. If interrupted, run the Python command again. Lake reuses completed work.

Equivalently, after fetching the dependencies the Lean commands are

```sh
export LEAN_NUM_THREADS=1
lake build Leech24
lake env lean Audit.lean
```

The [validation](validation/) directory contains the recorded [build](validation/v1392-build.log) and [audit](validation/v1392-axioms.log) output. The prefix `v1392` refers to the project module count. Smaller version numbers refer to earlier checkpoints. The [earlier clean build](validation/v1200-clean.log) covers the 1,200-module snapshot. Lake job counts include dependencies. The audit counts the root module separately. Its declaration count includes compiler-generated declarations.

The [clean build, audit and kernel replay](validation/v1392-clean-replay.log) were run on this exact set of proof inputs. The verification input digest is `62945589c8f3d1ca50fb96470b8a86983802097e955aa29064055d70d24eb295`. It covers 1,399 files, including the proof sources, the root, the audit, the replay tool, the build configuration and the verification driver. The archive name and hash at the top of the log refer to the original verification archive. The input digest covers the proof inputs in this repository. Documentation and validation logs are outside that digest. To reproduce the input digest, run the following command in this directory

```sh
grep -E '  (Leech24\.lean|Leech24/.*\.lean|Audit\.lean|Replay\.lean|lean-toolchain|lakefile\.toml|lake-manifest\.json|verify\.py)$' SHA256SUMS | sha256sum
```

The replay checked 27,833 declarations, including 22,605 theorem declarations. These account for 22,512 distinct new theorem names and 93 additional proofs checked under fresh names. The audit counted another 63 compiler-generated unsafe recursion helpers that were excluded from the proof environment.

## Additional kernel check

Run `python3 -B verify.py --replay` to include a second kernel check. Alternatively, after building, use

```sh
lake env lean -s 131072 --run Replay.lean Leech24
```

`Replay.lean` reads the project objects in dependency order and starts with an environment containing only their external imports. It uses Lean's `Environment.replay` at trust level zero. The check rejects project axioms. It leaves generated unsafe recursion helpers out of the kernel environment and checks the corresponding safe definitions. When the same equation theorem was generated on different branches, its statement must match and each additional proof is checked with a fresh name. The external libraries and the Lean kernel remain trusted. This pass can take several hours on one worker. It writes a progress line after every twenty modules, and a group of heavy arithmetic certificates can occupy an entire interval.

## Trust and scope

The exact certificate data are Lean source. They require neither a Python oracle nor external files to define a theorem. The audit traverses declarations with the kernel-environment routine used by `#print axioms`, sharing its visited set across project modules. It accepts only `propext`, `Classical.choice` and `Quot.sound`. The separate numerical checks distributed with the English paper play no role in the kernel audit.

The audit checks formal dependencies. The [statement map](MANUSCRIPT.md) explains how the formal statements correspond to the mathematical claims in the paper. Some intermediate results are conditional. For the two main theorems, the hypotheses are explicit in `Specification.A` and `Specification.B`. Neither statement assumes any certificate, classification or geometric reduction.
