import Leech24.ComparisonRow
import Leech24.LowerBound11
import Leech24.Fits11_18

/-!
# Both estimates for row 12 of Table 6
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
theorem part11 (a : Situation e n ℓ C) :
    Solved L (n+ℓ) s ⟨18,18,19,30,14747,14184⟩ := by
  rintro ⟨hm,hM,hl,hu⟩
  norm_num at hm hM hl hu
  refine ⟨Lower11.tones,Lower11.valid_tones,
    Lower11.lower_bound a.min a.cover a.angle
      (narrow a.chosen.small.gap (by linarith only [hl])),?_⟩
  change Spectrum.value Lower11.tones L / rho L ≤ 14184/100000
  have he := a.chosen.small.even
  obtain ⟨ht,hf⟩ := e.data.cap_30 (by linarith only [hu])
  have hj : n+ℓ = 18 := by omega
  have h := hj
  · apply Fits11_18.checked.upper Lower11.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits11_18.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits11_18.H] at hf ⊢
      exact hf

end
end Leech24.Rows
