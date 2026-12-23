import Leech24.SeedBook
import Leech24.RowTheta2

/-!
# The first bound at index ten
-/
namespace Leech24.Auxiliary
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Cert Enclose Radial Intermediate Frame Extraction Laguerre
open Real (exp pi)
variable {x t : ℝ} {a b c u : ℚ} {l : List (ℚ × ℚ)} {A : PairData}
  {w : ℕ} {B : Band}

variable {D : Submodule ℤ Space} [DiscreteTopology D] [IsZLattice ℝ D]
  {j : ℕ} {ρ : ℝ} {R : Recipe}

open Short
theorem tab0 : Seed.Valid 10 ⟨183/100,1580/10000⟩ := by
  intro D _ _ ρ h
  exact h.normalized_bound (a := 183/100) (u := 1580/10000) Theta2.regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end
end Leech24.Auxiliary
