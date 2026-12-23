# Leech24

This Lean 4 project accompanies *Lattice packing and covering in dimension 24*. It contains proofs and explicitly stated reductions. The coverage map records the scope of each group of theorems. A successful build certifies the Lean statements under their displayed hypotheses. Theorems A and B on optimality, equality, stability and reconstruction are proved. For differences between the paper and this formalization, see [COVERAGE.md](COVERAGE.md).

## Main theorems

Open [Leech24/Optimality.lean](Leech24/Optimality.lean). The theorem `Leech24.Packing.theorem_A` says that every discrete full lattice in real Euclidean 24-space has covering radius at least √2 times its packing radius. Equality holds precisely for a positive multiple of an orthogonal image of the fixed Leech lattice. Theorem `Leech24.Packing.normalized` gives the characterization at squared minimum 4 and squared covering bound 2.

Open [Leech24/GlobalStability.lean](Leech24/GlobalStability.lean) for `Leech24.Stability.theorem_B`. With packing radius one, it bounds the squared ratio below by 2 + min(10⁻⁶, Δ/12), characterizes equality and recovers the lattice in the range up to 2.000001. The definition of Δ uses an infimum. Attainment is proved in `Attainment.lean`.

To inspect the exact statements and their axiom dependencies after the build, use

```lean
import Leech24
open Leech24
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
#check Mixed.mixed_moment
#check Mixed.witness
#check Ternary.equation_B7
#check Ternary.agreement
#check Ternary.example3
#check Ternary.example7
#check SignedWeights.table_C2
#check Counting.table_D2
#check Counting.table_F3
#check Counting.totals_F8
#check Intrusion.eq_D5
#check Intrusion.mark_test
#check Intrusion.isolate
#check Intrusion.density_intrusion
#check Intrusion.no_tail
#check Stability.near_gram
#check Stability.optimal_order
#check Simplex.eq_F5
#check Simplex.eq_F6
#check ExteriorBounds.sharp25
#check Stability.eq_G8
#check Relaxed.dual_minimum
#check Tiling.Near.equation_G4
#check Relaxed.table1
#check Stability.gap_from_presentation
```

## Reproduce the check

The toolchain is Lean 4.24.0. The manifest pins mathlib and all package revisions. Use a Linux environment with elan, Lake, Git and Python 3.10 or later. In the extracted project directory, run

```sh
lake exe cache get
python3 -B verify.py
```

The first command retrieves compiled mathlib dependencies. The second checks reachability from the root, runs the build and invokes the dependency audit. For a cold project cache, the exact integer certificates can take several hours. The driver defaults to one Lean worker to limit memory usage. If interrupted, run the second command again. Lake reuses completed work.

Equivalently, after fetching the dependencies the Lean commands are

```sh
export LEAN_NUM_THREADS=1
lake build Leech24
lake env lean Audit.lean
```

The `validation` directory contains the recorded build and audit output. Lake job counts include dependencies. The audit counts the root module separately. Its declaration count includes compiler-generated declarations.

## Additional kernel check

Run `python3 -B verify.py --replay` to include a second kernel check. Alternatively, after building, use

```sh
lake env lean -s 131072 --run Replay.lean Leech24
```

`Replay.lean` reads the project objects in dependency order and starts with an environment containing only their external imports. It uses Lean's `Environment.replay` at trust level zero. The check rejects project axioms. It leaves generated unsafe recursion helpers out of the kernel environment and checks the corresponding safe definitions. When the same equation theorem was generated on different branches, its statement must match and each additional proof is checked with a fresh name. The external libraries and the Lean kernel remain trusted. This pass can take several hours on one worker. It writes a progress line after every twenty modules, and a group of heavy arithmetic certificates can occupy an entire interval.

## Trust and scope

The exact certificate data are Lean source. They require neither a Python oracle nor external files to define a theorem. The audit traverses declarations with the kernel-environment routine used by `#print axioms`, sharing its visited set across project modules. It accepts only `propext`, `Classical.choice` and `Quot.sound`. The separate numerical checks distributed with the English paper play no role in the kernel audit.

The axiom check does not test whether the hypotheses of a reduction can all be proved or whether a Lean statement faithfully expresses a manuscript claim. The coverage map and the named theorem statements are the places to check these issues.
