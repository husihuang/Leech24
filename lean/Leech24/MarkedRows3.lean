import Leech24.MarkedRow
import Leech24.LowerBound3
import Leech24.Fits3_10
import Leech24.Fits3_12
import Leech24.LowerBound4
import Leech24.Fits4_14
import Leech24.Fits4_16
import Leech24.LowerBound5
import Leech24.Fits5_10
import Leech24.Fits5_12

/-!
# Relaxed comparison for rows 4 to 6 of Table 6
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Extraction Radial
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]

namespace Lower3

theorem marked_lower (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L (30/1000)) :
    21835/100000 - 0.0012 ≤ Spectrum.value tones L / rho L := by
  have hv : Switch.Gap L plan.gap := by
    rw [gap_value]
    norm_num at hg ⊢
    exact hg
  have h := constants.marked_bound fit Slope.verified.2.2 hm hc hv
    (by unfold Plan.EitherGap; decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

end Lower3

namespace Lower4

theorem marked_lower (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L (30/1000)) :
    22765/100000 - 0.0012 ≤ Spectrum.value tones L / rho L := by
  have hv : Switch.Gap L plan.gap := by
    rw [gap_value]
    norm_num at hg ⊢
    exact hg
  have h := constants.marked_bound fit Slope.verified.2.2 hm hc hv
    (by unfold Plan.EitherGap; decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

end Lower4

namespace Lower5

theorem marked_lower (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L (45/1000)) :
    22700/100000 - 0.0012 ≤ Spectrum.value tones L / rho L := by
  have hv : Switch.Gap L plan.gap := by
    rw [gap_value]
    norm_num at hg ⊢
    exact hg
  have h := constants.marked_bound fit Slope.verified.2.2 hm hc hv
    (by unfold Plan.EitherGap; decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

end Lower5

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
theorem part3 (a : Situation e n ℓ C) :
    Solved L (n+ℓ) s ⟨10,12,30,45,21835,16796⟩ := by
  rintro ⟨hm,hM,hl,hu⟩
  norm_num at hm hM hl hu
  refine ⟨Lower3.tones,Lower3.valid_tones,
    Lower3.marked_lower a.min a.cover
      (narrow a.chosen.small.gap (by linarith only [hl])),?_⟩
  change Spectrum.value Lower3.tones L / rho L ≤ 16796/100000
  have he := a.chosen.small.even
  obtain ⟨ht,hf⟩ := e.data.cap_45 (by linarith only [hu])
  have hj : n+ℓ = 10 ∨ n+ℓ = 12 := by omega
  rcases hj with h|h
  · apply Fits3_10.checked.marked_upper Lower3.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits3_10.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits3_10.H] at hf ⊢
      exact hf
  · apply Fits3_12.checked.marked_upper Lower3.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits3_12.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits3_12.H] at hf ⊢
      exact hf


set_option maxRecDepth 22000 in
set_option maxHeartbeats 2400000 in
theorem part4 (a : Situation e n ℓ C) :
    Solved L (n+ℓ) s ⟨14,16,30,45,22765,17866⟩ := by
  rintro ⟨hm,hM,hl,hu⟩
  norm_num at hm hM hl hu
  refine ⟨Lower4.tones,Lower4.valid_tones,
    Lower4.marked_lower a.min a.cover
      (narrow a.chosen.small.gap (by linarith only [hl])),?_⟩
  change Spectrum.value Lower4.tones L / rho L ≤ 17866/100000
  have he := a.chosen.small.even
  obtain ⟨ht,hf⟩ := e.data.cap_45 (by linarith only [hu])
  have hj : n+ℓ = 14 ∨ n+ℓ = 16 := by omega
  rcases hj with h|h
  · apply Fits4_14.checked.marked_upper Lower4.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits4_14.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits4_14.H] at hf ⊢
      exact hf
  · apply Fits4_16.checked.marked_upper Lower4.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits4_16.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits4_16.H] at hf ⊢
      exact hf


set_option maxRecDepth 22000 in
set_option maxHeartbeats 2400000 in
theorem part5 (a : Situation e n ℓ C) :
    Solved L (n+ℓ) s ⟨10,12,45,58,22700,15791⟩ := by
  rintro ⟨hm,hM,hl,hu⟩
  norm_num at hm hM hl hu
  refine ⟨Lower5.tones,Lower5.valid_tones,
    Lower5.marked_lower a.min a.cover
      (narrow a.chosen.small.gap (by linarith only [hl])),?_⟩
  change Spectrum.value Lower5.tones L / rho L ≤ 15791/100000
  have he := a.chosen.small.even
  obtain ⟨ht,hf⟩ := e.data.cap_58 (by linarith only [hu])
  have hj : n+ℓ = 10 ∨ n+ℓ = 12 := by omega
  rcases hj with h|h
  · apply Fits5_10.checked.marked_upper Lower5.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits5_10.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits5_10.H] at hf ⊢
      exact hf
  · apply Fits5_12.checked.marked_upper Lower5.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits5_12.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits5_12.H] at hf ⊢
      exact hf

end
end Leech24.Relaxed.Rows
