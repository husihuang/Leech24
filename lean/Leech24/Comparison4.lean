import Leech24.ComparisonRow
import Leech24.LowerBound4
import Leech24.Fits4_14
import Leech24.Fits4_16

/-!
# Both estimates for row 5 of Table 6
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
theorem part4 (a : Situation e n ℓ C) :
    Solved L (n+ℓ) s ⟨14,16,30,45,22765,17866⟩ := by
  rintro ⟨hm,hM,hl,hu⟩
  norm_num at hm hM hl hu
  refine ⟨Lower4.tones,Lower4.valid_tones,
    Lower4.lower_bound a.min a.cover a.angle
      (narrow a.chosen.small.gap (by linarith only [hl])),?_⟩
  change Spectrum.value Lower4.tones L / rho L ≤ 17866/100000
  have he := a.chosen.small.even
  obtain ⟨ht,hf⟩ := e.data.cap_45 (by linarith only [hu])
  have hj : n+ℓ = 14 ∨ n+ℓ = 16 := by omega
  rcases hj with h|h
  · apply Fits4_14.checked.upper Lower4.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits4_14.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits4_14.H] at hf ⊢
      exact hf
  · apply Fits4_16.checked.upper Lower4.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits4_16.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits4_16.H] at hf ⊢
      exact hf

end
end Leech24.Rows
