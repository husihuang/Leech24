import Leech24.RowLower13
import Leech24.LowerCertificate

/-!
# Lower bound for comparison row 14
-/
namespace Leech24.Cert.Lower13
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Extraction Radial
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000

theorem constants : LowerData plan data tones cost Slope.third 19032 :=
  lower_data (by decide +kernel)

theorem valid_tones : Spectrum.Valid tones := constants.valid

variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]

theorem lower_bound (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2)
    (ha : AngleBound L) (hg : Switch.Gap L (42/1000)) :
    19032/100000 ≤ Spectrum.value tones L / rho L := by
  have hv : Switch.Gap L plan.gap := by
    rw [gap_value]
    norm_num at hg ⊢
    exact hg
  have h := constants.conclusion fit Slope.verified.2.2 hm hc ha hv
  norm_num at h ⊢
  exact h

end
end Leech24.Cert.Lower13
