import Leech24.ComparisonRow
import Leech24.LowerBound5
import Leech24.Fits5_10
import Leech24.Fits5_12

/-!
# Both estimates for row 6 of Table 6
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
theorem part5 (a : Situation e n ℓ C) :
    Solved L (n+ℓ) s ⟨10,12,45,58,22700,15791⟩ := by
  rintro ⟨hm,hM,hl,hu⟩
  norm_num at hm hM hl hu
  refine ⟨Lower5.tones,Lower5.valid_tones,
    Lower5.lower_bound a.min a.cover a.angle
      (narrow a.chosen.small.gap (by linarith only [hl])),?_⟩
  change Spectrum.value Lower5.tones L / rho L ≤ 15791/100000
  have he := a.chosen.small.even
  obtain ⟨ht,hf⟩ := e.data.cap_58 (by linarith only [hu])
  have hj : n+ℓ = 10 ∨ n+ℓ = 12 := by omega
  rcases hj with h|h
  · apply Fits5_10.checked.upper Lower5.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits5_10.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits5_10.H] at hf ⊢
      exact hf
  · apply Fits5_12.checked.upper Lower5.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits5_12.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits5_12.H] at hf ⊢
      exact hf

end
end Leech24.Rows
