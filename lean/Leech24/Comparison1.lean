import Leech24.ComparisonRow
import Leech24.LowerBound1
import Leech24.Fits1_10
import Leech24.Fits1_12

/-!
# Both estimates for row 2 of Table 6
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
theorem part1 (a : Situation e n ℓ C) :
    Solved L (n+ℓ) s ⟨10,12,0,30,22320,16302⟩ := by
  rintro ⟨hm,hM,hl,hu⟩
  norm_num at hm hM hl hu
  refine ⟨Lower1.tones,Lower1.valid_tones,
    Lower1.lower_bound a.min a.cover a.angle
      (narrow a.chosen.small.gap (by linarith only [hl])),?_⟩
  change Spectrum.value Lower1.tones L / rho L ≤ 16302/100000
  have he := a.chosen.small.even
  obtain ⟨ht,hf⟩ := e.data.cap_30_coarse (by linarith only [hu])
  have hj : n+ℓ = 10 ∨ n+ℓ = 12 := by omega
  rcases hj with h|h
  · apply Fits1_10.checked.upper Lower1.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits1_10.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits1_10.H] at hf ⊢
      exact hf
  · apply Fits1_12.checked.upper Lower1.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits1_12.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits1_12.H] at hf ⊢
      exact hf

end
end Leech24.Rows
