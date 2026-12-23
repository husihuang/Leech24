import Leech24.ComparisonRow
import Leech24.LowerBound8
import Leech24.Fits8_14
import Leech24.Fits8_16

/-!
# Both estimates for row 9 of Table 6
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
theorem part8 (a : Situation e n ℓ C) :
    Solved L (n+ℓ) s ⟨14,16,58,80,34512,22243⟩ := by
  rintro ⟨hm,hM,hl,hu⟩
  norm_num at hm hM hl hu
  refine ⟨Lower8.tones,Lower8.valid_tones,
    Lower8.lower_bound a.min a.cover a.angle
      (narrow a.chosen.small.gap (by linarith only [hl])),?_⟩
  change Spectrum.value Lower8.tones L / rho L ≤ 22243/100000
  have he := a.chosen.small.even
  obtain ⟨ht,hf⟩ := e.data.cap_80 (by linarith only [hu])
  have hj : n+ℓ = 14 ∨ n+ℓ = 16 := by omega
  rcases hj with h|h
  · apply Fits8_14.checked.upper Lower8.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits8_14.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits8_14.H] at hf ⊢
      exact hf
  · apply Fits8_16.checked.upper Lower8.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits8_16.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits8_16.H] at hf ⊢
      exact hf

end
end Leech24.Rows
