import Leech24.MarkedRow
import Leech24.LowerBound6
import Leech24.Fits6_14
import Leech24.Fits6_16
import Leech24.LowerBound7
import Leech24.Fits7_10
import Leech24.Fits7_12
import Leech24.LowerBound8
import Leech24.Fits8_14
import Leech24.Fits8_16

/-!
# Relaxed comparison for rows 7 to 9 of Table 6
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Extraction Radial
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]

namespace Lower6

theorem marked_lower (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L (45/1000)) :
    27487/100000 - 0.0012 ≤ Spectrum.value tones L / rho L := by
  have hv : Switch.Gap L plan.gap := by
    rw [gap_value]
    norm_num at hg ⊢
    exact hg
  have h := constants.marked_bound fit Slope.verified.2.2 hm hc hv
    (by unfold Plan.EitherGap; decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

end Lower6

namespace Lower7

theorem marked_lower (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L (58/1000)) :
    29086/100000 - 0.0012 ≤ Spectrum.value tones L / rho L := by
  have hv : Switch.Gap L plan.gap := by
    rw [gap_value]
    norm_num at hg ⊢
    exact hg
  have h := constants.marked_bound fit Slope.verified.2.2 hm hc hv
    (by unfold Plan.EitherGap; decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

end Lower7

namespace Lower8

theorem marked_lower (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L (58/1000)) :
    34512/100000 - 0.0012 ≤ Spectrum.value tones L / rho L := by
  have hv : Switch.Gap L plan.gap := by
    rw [gap_value]
    norm_num at hg ⊢
    exact hg
  have h := constants.marked_bound fit Slope.verified.2.2 hm hc hv
    (by unfold Plan.EitherGap; decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

end Lower8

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
theorem part6 (a : Situation e n ℓ C) :
    Solved L (n+ℓ) s ⟨14,16,45,58,27487,19415⟩ := by
  rintro ⟨hm,hM,hl,hu⟩
  norm_num at hm hM hl hu
  refine ⟨Lower6.tones,Lower6.valid_tones,
    Lower6.marked_lower a.min a.cover
      (narrow a.chosen.small.gap (by linarith only [hl])),?_⟩
  change Spectrum.value Lower6.tones L / rho L ≤ 19415/100000
  have he := a.chosen.small.even
  obtain ⟨ht,hf⟩ := e.data.cap_58 (by linarith only [hu])
  have hj : n+ℓ = 14 ∨ n+ℓ = 16 := by omega
  rcases hj with h|h
  · apply Fits6_14.checked.marked_upper Lower6.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits6_14.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits6_14.H] at hf ⊢
      exact hf
  · apply Fits6_16.checked.marked_upper Lower6.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits6_16.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits6_16.H] at hf ⊢
      exact hf


set_option maxRecDepth 22000 in
set_option maxHeartbeats 2400000 in
theorem part7 (a : Situation e n ℓ C) :
    Solved L (n+ℓ) s ⟨10,12,58,80,29086,18058⟩ := by
  rintro ⟨hm,hM,hl,hu⟩
  norm_num at hm hM hl hu
  refine ⟨Lower7.tones,Lower7.valid_tones,
    Lower7.marked_lower a.min a.cover
      (narrow a.chosen.small.gap (by linarith only [hl])),?_⟩
  change Spectrum.value Lower7.tones L / rho L ≤ 18058/100000
  have he := a.chosen.small.even
  obtain ⟨ht,hf⟩ := e.data.cap_80 (by linarith only [hu])
  have hj : n+ℓ = 10 ∨ n+ℓ = 12 := by omega
  rcases hj with h|h
  · apply Fits7_10.checked.marked_upper Lower7.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits7_10.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits7_10.H] at hf ⊢
      exact hf
  · apply Fits7_12.checked.marked_upper Lower7.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits7_12.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits7_12.H] at hf ⊢
      exact hf


set_option maxRecDepth 22000 in
set_option maxHeartbeats 2400000 in
theorem part8 (a : Situation e n ℓ C) :
    Solved L (n+ℓ) s ⟨14,16,58,80,34512,22243⟩ := by
  rintro ⟨hm,hM,hl,hu⟩
  norm_num at hm hM hl hu
  refine ⟨Lower8.tones,Lower8.valid_tones,
    Lower8.marked_lower a.min a.cover
      (narrow a.chosen.small.gap (by linarith only [hl])),?_⟩
  change Spectrum.value Lower8.tones L / rho L ≤ 22243/100000
  have he := a.chosen.small.even
  obtain ⟨ht,hf⟩ := e.data.cap_80 (by linarith only [hu])
  have hj : n+ℓ = 14 ∨ n+ℓ = 16 := by omega
  rcases hj with h|h
  · apply Fits8_14.checked.marked_upper Lower8.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits8_14.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits8_14.H] at hf ⊢
      exact hf
  · apply Fits8_16.checked.marked_upper Lower8.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits8_16.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits8_16.H] at hf ⊢
      exact hf

end
end Leech24.Relaxed.Rows
