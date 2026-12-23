import Leech24.MarkedRow
import Leech24.LowerBound0
import Leech24.RowTheta0
import Leech24.RowTheta1
import Leech24.LowerBound1
import Leech24.Fits1_10
import Leech24.Fits1_12
import Leech24.LowerBound2
import Leech24.Fits2_14
import Leech24.Fits2_16

/-!
# Relaxed comparison for rows 1 to 3 of Table 6
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Extraction Radial
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]

namespace Lower0

theorem marked_lower (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L (0/1000)) :
    14193/100000 - 0.0012 ≤ Spectrum.value tones L / rho L := by
  have hv : Switch.Gap L plan.gap := by
    rw [gap_value]
    norm_num at hg ⊢
    exact hg
  have h := constants.marked_bound fit Slope.verified.1 hm hc hv
    (by unfold Plan.EitherGap; decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

end Lower0

namespace Lower1

theorem marked_lower (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L (0/1000)) :
    22320/100000 - 0.0012 ≤ Spectrum.value tones L / rho L := by
  have hv : Switch.Gap L plan.gap := by
    rw [gap_value]
    norm_num at hg ⊢
    exact hg
  have h := constants.marked_bound fit Slope.verified.2.1 hm hc hv
    (by unfold Plan.EitherGap; decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

end Lower1

namespace Lower2

theorem marked_lower (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L (0/1000)) :
    33366/100000 - 0.0012 ≤ Spectrum.value tones L / rho L := by
  have hv : Switch.Gap L plan.gap := by
    rw [gap_value]
    norm_num at hg ⊢
    exact hg
  have h := constants.marked_bound fit Slope.verified.2.1 hm hc hv
    (by unfold Plan.EitherGap; decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

end Lower2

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
theorem part0 (a : Situation e n ℓ C) :
    Solved L (n+ℓ) s ⟨0,8,0,80,14193,13600⟩ := by
  rintro ⟨hm,hM,hl,hu⟩
  norm_num at hm hM hl hu
  refine ⟨Lower0.tones,Lower0.valid_tones,
    Lower0.marked_lower a.min a.cover
      (narrow a.chosen.small.gap (by linarith only [hl])),?_⟩
  change Spectrum.value Lower0.tones L / rho L ≤ 13600/100000
  have he := a.chosen.small.even
  have hj : n+ℓ = 0 ∨ n+ℓ = 2 ∨ n+ℓ = 4 ∨ n+ℓ = 6 ∨ n+ℓ = 8 := by omega
  rcases hj with h|h|h|h|h
  · exact (Isotropic.marked_upper a.chosen (a.atIndex h) h Lower0.valid_tones Theta0.extended
      (by decide +kernel)).le
  · exact (Isotropic.marked_upper a.chosen (a.atIndex h) h Lower0.valid_tones Theta0.extended
      (by decide +kernel)).le
  · exact (Isotropic.marked_upper a.chosen (a.atIndex h) h Lower0.valid_tones Theta0.extended
      (by decide +kernel)).le
  · exact (Isotropic.marked_upper a.chosen (a.atIndex h) h Lower0.valid_tones (Theta1.regions.extend (by decide +kernel))
      (by decide +kernel)).le
  · exact (Isotropic.marked_upper a.chosen (a.atIndex h) h Lower0.valid_tones (Theta1.regions.extend (by decide +kernel))
      (by decide +kernel)).le


set_option maxRecDepth 22000 in
set_option maxHeartbeats 2400000 in
theorem part1 (a : Situation e n ℓ C) :
    Solved L (n+ℓ) s ⟨10,12,0,30,22320,16302⟩ := by
  rintro ⟨hm,hM,hl,hu⟩
  norm_num at hm hM hl hu
  refine ⟨Lower1.tones,Lower1.valid_tones,
    Lower1.marked_lower a.min a.cover
      (narrow a.chosen.small.gap (by linarith only [hl])),?_⟩
  change Spectrum.value Lower1.tones L / rho L ≤ 16302/100000
  have he := a.chosen.small.even
  obtain ⟨ht,hf⟩ := e.data.cap_30_coarse (by linarith only [hu])
  have hj : n+ℓ = 10 ∨ n+ℓ = 12 := by omega
  rcases hj with h|h
  · apply Fits1_10.checked.marked_upper Lower1.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits1_10.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits1_10.H] at hf ⊢
      exact hf
  · apply Fits1_12.checked.marked_upper Lower1.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits1_12.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits1_12.H] at hf ⊢
      exact hf


set_option maxRecDepth 22000 in
set_option maxHeartbeats 2400000 in
theorem part2 (a : Situation e n ℓ C) :
    Solved L (n+ℓ) s ⟨14,16,0,30,33366,28747⟩ := by
  rintro ⟨hm,hM,hl,hu⟩
  norm_num at hm hM hl hu
  refine ⟨Lower2.tones,Lower2.valid_tones,
    Lower2.marked_lower a.min a.cover
      (narrow a.chosen.small.gap (by linarith only [hl])),?_⟩
  change Spectrum.value Lower2.tones L / rho L ≤ 28747/100000
  have he := a.chosen.small.even
  obtain ⟨ht,hf⟩ := e.data.cap_30_coarse (by linarith only [hu])
  have hj : n+ℓ = 14 ∨ n+ℓ = 16 := by omega
  rcases hj with h|h
  · apply Fits2_14.checked.marked_upper Lower2.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits2_14.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits2_14.H] at hf ⊢
      exact hf
  · apply Fits2_16.checked.marked_upper Lower2.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits2_16.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits2_16.H] at hf ⊢
      exact hf

end
end Leech24.Relaxed.Rows
