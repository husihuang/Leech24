import Leech24.MarkedRow
import Leech24.LowerBound9
import Leech24.Fits9_18
import Leech24.LowerBound10
import Leech24.Fits10_18
import Leech24.LowerBound11
import Leech24.Fits11_18

/-!
# Relaxed comparison for rows 10 to 12 of Table 6
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Extraction Radial
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]

namespace Lower9

theorem marked_lower (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L (0/1000)) :
    26729/100000 - 0.0012 ≤ Spectrum.value tones L / rho L := by
  have hv : Switch.Gap L plan.gap := by
    rw [gap_value]
    norm_num at hg ⊢
    exact hg
  have h := constants.marked_bound fit Slope.verified.2.2 hm hc hv
    (by unfold Plan.EitherGap; decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

end Lower9

namespace Lower10

theorem marked_lower (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L (11/1000)) :
    16310/100000 - 0.0012 ≤ Spectrum.value tones L / rho L := by
  have hv : Switch.Gap L plan.gap := by
    rw [gap_value]
    norm_num at hg ⊢
    exact hg
  have h := constants.marked_bound fit Slope.verified.2.2 hm hc hv
    (by unfold Plan.EitherGap; decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

end Lower10

namespace Lower11

theorem marked_lower (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L (19/1000)) :
    14747/100000 - 0.0012 ≤ Spectrum.value tones L / rho L := by
  have hv : Switch.Gap L plan.gap := by
    rw [gap_value]
    norm_num at hg ⊢
    exact hg
  have h := constants.marked_bound fit Slope.verified.2.2 hm hc hv
    (by unfold Plan.EitherGap; decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

end Lower11

end
end Leech24.Cert

namespace Leech24.Relaxed.Rows
noncomputable section
open Module
open scoped RealInnerProductSpace Classical
open Frame Intermediate Extraction Radial Auxiliary Cert
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {s : ℝ} {e : Flexible.Bundle L s} {C : BCode} {n ℓ : ℕ}

set_option maxRecDepth 22000 in
set_option maxHeartbeats 2400000 in
theorem part9 (a : Situation e n ℓ C) :
    Solved L (n+ℓ) s ⟨18,18,0,11,26729,25680⟩ := by
  rintro ⟨hm,hM,hl,hu⟩
  norm_num at hm hM hl hu
  refine ⟨Lower9.tones,Lower9.valid_tones,
    Lower9.marked_lower a.min a.cover
      (narrow a.chosen.small.gap (by linarith only [hl])),?_⟩
  change Spectrum.value Lower9.tones L / rho L ≤ 25680/100000
  have he := a.chosen.small.even
  obtain ⟨ht,hf⟩ := e.data.cap_11 (by linarith only [hu])
  have hj : n+ℓ = 18 := by omega
  have h := hj
  · apply Fits9_18.checked.marked_upper Lower9.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits9_18.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits9_18.H] at hf ⊢
      exact hf


set_option maxRecDepth 22000 in
set_option maxHeartbeats 2400000 in
theorem part10 (a : Situation e n ℓ C) :
    Solved L (n+ℓ) s ⟨18,18,11,19,16310,15634⟩ := by
  rintro ⟨hm,hM,hl,hu⟩
  norm_num at hm hM hl hu
  refine ⟨Lower10.tones,Lower10.valid_tones,
    Lower10.marked_lower a.min a.cover
      (narrow a.chosen.small.gap (by linarith only [hl])),?_⟩
  change Spectrum.value Lower10.tones L / rho L ≤ 15634/100000
  have he := a.chosen.small.even
  obtain ⟨ht,hf⟩ := e.data.cap_19 (by linarith only [hu])
  have hj : n+ℓ = 18 := by omega
  have h := hj
  · apply Fits10_18.checked.marked_upper Lower10.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits10_18.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits10_18.H] at hf ⊢
      exact hf


set_option maxRecDepth 22000 in
set_option maxHeartbeats 2400000 in
theorem part11 (a : Situation e n ℓ C) :
    Solved L (n+ℓ) s ⟨18,18,19,30,14747,14184⟩ := by
  rintro ⟨hm,hM,hl,hu⟩
  norm_num at hm hM hl hu
  refine ⟨Lower11.tones,Lower11.valid_tones,
    Lower11.marked_lower a.min a.cover
      (narrow a.chosen.small.gap (by linarith only [hl])),?_⟩
  change Spectrum.value Lower11.tones L / rho L ≤ 14184/100000
  have he := a.chosen.small.even
  obtain ⟨ht,hf⟩ := e.data.cap_30 (by linarith only [hu])
  have hj : n+ℓ = 18 := by omega
  have h := hj
  · apply Fits11_18.checked.marked_upper Lower11.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits11_18.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits11_18.H] at hf ⊢
      exact hf

end
end Leech24.Relaxed.Rows
