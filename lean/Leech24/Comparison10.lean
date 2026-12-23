import Leech24.ComparisonRow
import Leech24.LowerBound10
import Leech24.Fits10_18

/-!
# Both estimates for row 11 of Table 6
-/
namespace Leech24.Rows
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Intermediate Extraction Radial Auxiliary Cert
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {s : ℝ} {e : Decomposition L s} {C : BCode} {n ℓ : ℕ}

set_option maxRecDepth 22000 in
set_option maxHeartbeats 2400000 in
theorem part10 (a : Situation e n ℓ C) :
    Solved L (n+ℓ) s ⟨18,18,11,19,16310,15634⟩ := by
  rintro ⟨hm,hM,hl,hu⟩
  norm_num at hm hM hl hu
  refine ⟨Lower10.tones,Lower10.valid_tones,
    Lower10.lower_bound a.min a.cover a.angle
      (narrow a.chosen.small.gap (by linarith only [hl])),?_⟩
  change Spectrum.value Lower10.tones L / rho L ≤ 15634/100000
  have he := a.chosen.small.even
  obtain ⟨ht,hf⟩ := e.data.cap_19 (by linarith only [hu])
  have hj : n+ℓ = 18 := by omega
  have h := hj
  · apply Fits10_18.checked.upper Lower10.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits10_18.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits10_18.H] at hf ⊢
      exact hf

end
end Leech24.Rows
