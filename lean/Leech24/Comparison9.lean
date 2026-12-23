import Leech24.ComparisonRow
import Leech24.LowerBound9
import Leech24.Fits9_18

/-!
# Both estimates for row 10 of Table 6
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
theorem part9 (a : Situation e n ℓ C) :
    Solved L (n+ℓ) s ⟨18,18,0,11,26729,25680⟩ := by
  rintro ⟨hm,hM,hl,hu⟩
  norm_num at hm hM hl hu
  refine ⟨Lower9.tones,Lower9.valid_tones,
    Lower9.lower_bound a.min a.cover a.angle
      (narrow a.chosen.small.gap (by linarith only [hl])),?_⟩
  change Spectrum.value Lower9.tones L / rho L ≤ 25680/100000
  have he := a.chosen.small.even
  obtain ⟨ht,hf⟩ := e.data.cap_11 (by linarith only [hu])
  have hj : n+ℓ = 18 := by omega
  have h := hj
  · apply Fits9_18.checked.upper Lower9.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits9_18.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits9_18.H] at hf ⊢
      exact hf

end
end Leech24.Rows
