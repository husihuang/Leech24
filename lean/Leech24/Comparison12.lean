import Leech24.ComparisonRow
import Leech24.LowerBound12
import Leech24.Fits12_18

/-!
# Both estimates for row 13 of Table 6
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
theorem part12 (a : Situation e n ℓ C) :
    Solved L (n+ℓ) s ⟨18,18,30,42,16452,15202⟩ := by
  rintro ⟨hm,hM,hl,hu⟩
  norm_num at hm hM hl hu
  refine ⟨Lower12.tones,Lower12.valid_tones,
    Lower12.lower_bound a.min a.cover a.angle
      (narrow a.chosen.small.gap (by linarith only [hl])),?_⟩
  change Spectrum.value Lower12.tones L / rho L ≤ 15202/100000
  have he := a.chosen.small.even
  obtain ⟨ht,hf⟩ := e.data.cap_42 (by linarith only [hu])
  have hj : n+ℓ = 18 := by omega
  have h := hj
  · apply Fits12_18.checked.upper Lower12.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits12_18.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits12_18.H] at hf ⊢
      exact hf

end
end Leech24.Rows
