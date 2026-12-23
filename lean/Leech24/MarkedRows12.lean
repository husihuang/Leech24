import Leech24.MarkedRow
import Leech24.LowerBound12
import Leech24.Fits12_18
import Leech24.LowerBound13
import Leech24.Fits13_18
import Leech24.LowerBound14
import Leech24.Fits14_18

/-!
# Relaxed comparison for rows 13 to 15 of Table 6
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Extraction Radial
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]

namespace Lower12

theorem marked_lower (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L (30/1000)) :
    16452/100000 - 0.0012 ≤ Spectrum.value tones L / rho L := by
  have hv : Switch.Gap L plan.gap := by
    rw [gap_value]
    norm_num at hg ⊢
    exact hg
  have h := constants.marked_bound fit Slope.verified.2.2 hm hc hv
    (by unfold Plan.EitherGap; decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

end Lower12

namespace Lower13

theorem marked_lower (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L (42/1000)) :
    19032/100000 - 0.0012 ≤ Spectrum.value tones L / rho L := by
  have hv : Switch.Gap L plan.gap := by
    rw [gap_value]
    norm_num at hg ⊢
    exact hg
  have h := constants.marked_bound fit Slope.verified.2.2 hm hc hv
    (by unfold Plan.EitherGap; decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

end Lower13

namespace Lower14

theorem marked_lower (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L (56/1000)) :
    25200/100000 - 0.0012 ≤ Spectrum.value tones L / rho L := by
  have hv : Switch.Gap L plan.gap := by
    rw [gap_value]
    norm_num at hg ⊢
    exact hg
  have h := constants.marked_bound fit Slope.verified.2.2 hm hc hv
    (by unfold Plan.EitherGap; decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

end Lower14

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
theorem part12 (a : Situation e n ℓ C) :
    Solved L (n+ℓ) s ⟨18,18,30,42,16452,15202⟩ := by
  rintro ⟨hm,hM,hl,hu⟩
  norm_num at hm hM hl hu
  refine ⟨Lower12.tones,Lower12.valid_tones,
    Lower12.marked_lower a.min a.cover
      (narrow a.chosen.small.gap (by linarith only [hl])),?_⟩
  change Spectrum.value Lower12.tones L / rho L ≤ 15202/100000
  have he := a.chosen.small.even
  obtain ⟨ht,hf⟩ := e.data.cap_42 (by linarith only [hu])
  have hj : n+ℓ = 18 := by omega
  have h := hj
  · apply Fits12_18.checked.marked_upper Lower12.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits12_18.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits12_18.H] at hf ⊢
      exact hf


set_option maxRecDepth 22000 in
set_option maxHeartbeats 2400000 in
theorem part13 (a : Situation e n ℓ C) :
    Solved L (n+ℓ) s ⟨18,18,42,56,19032,16379⟩ := by
  rintro ⟨hm,hM,hl,hu⟩
  norm_num at hm hM hl hu
  refine ⟨Lower13.tones,Lower13.valid_tones,
    Lower13.marked_lower a.min a.cover
      (narrow a.chosen.small.gap (by linarith only [hl])),?_⟩
  change Spectrum.value Lower13.tones L / rho L ≤ 16379/100000
  have he := a.chosen.small.even
  obtain ⟨ht,hf⟩ := e.data.cap_56 (by linarith only [hu])
  have hj : n+ℓ = 18 := by omega
  have h := hj
  · apply Fits13_18.checked.marked_upper Lower13.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits13_18.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits13_18.H] at hf ⊢
      exact hf


set_option maxRecDepth 22000 in
set_option maxHeartbeats 2400000 in
theorem part14 (a : Situation e n ℓ C) :
    Solved L (n+ℓ) s ⟨18,18,56,80,25200,19921⟩ := by
  rintro ⟨hm,hM,hl,hu⟩
  norm_num at hm hM hl hu
  refine ⟨Lower14.tones,Lower14.valid_tones,
    Lower14.marked_lower a.min a.cover
      (narrow a.chosen.small.gap (by linarith only [hl])),?_⟩
  change Spectrum.value Lower14.tones L / rho L ≤ 19921/100000
  have he := a.chosen.small.even
  obtain ⟨ht,hf⟩ := e.data.cap_80 (by linarith only [hu])
  have hj : n+ℓ = 18 := by omega
  have h := hj
  · apply Fits14_18.checked.marked_upper Lower14.valid_tones a.chosen (a.atIndex h) h a.book
    · rw [e.map_eq,e.data.traceH]
      norm_num [Fits14_18.T] at ht ⊢
      linarith only [ht]
    · norm_num [Fits14_18.H] at hf ⊢
      exact hf

end
end Leech24.Relaxed.Rows
