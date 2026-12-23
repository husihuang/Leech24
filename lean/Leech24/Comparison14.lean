import Leech24.ComparisonRow
import Leech24.LowerBound14
import Leech24.Fits14_18

/-!
# Both estimates for row 15 of Table 6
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
theorem part14 (a : Situation e n ℓ C) :
    Solved L (n+ℓ) s ⟨18,18,56,80,25200,19921⟩ := by
  rintro ⟨hm,hM,hl,hu⟩
  norm_num at hm hM hl hu
  refine ⟨Lower14.tones,Lower14.valid_tones,
    Lower14.lower_bound a.min a.cover a.angle
      (narrow a.chosen.small.gap (by linarith only [hl])),?_⟩
  change Spectrum.value Lower14.tones L / rho L ≤ 19921/100000
  have he := a.chosen.small.even
  obtain ⟨ht,hf⟩ := e.data.cap_80 (by linarith only [hu])
  have hj : n+ℓ = 18 := by omega
  have h := hj
  · apply Fits14_18.checked.upper Lower14.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits14_18.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits14_18.H] at hf ⊢
      exact hf

end
end Leech24.Rows
