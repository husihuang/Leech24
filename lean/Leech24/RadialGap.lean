import Leech24.DetBounds
import Leech24.Quadruple

/-!
# The actual shell gap and the hypotheses on the reciprocal covolume
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
variable {L : Submodule ℤ Space} {s ρ : ℝ}

theorem shell_gap [DiscreteTopology L] (hm : MinSq (L : Set Space) 4)
    (hc : CoversSq (L : Set Space) 2) :
    ∃ s : ℝ, 0 ≤ s ∧ Switch.Gap L (8*s) ∧ ∃ w ∈ L, q w = 8*(1-s) := by
  have hf := Voronoi.short_finite L
  obtain ⟨w,hw,ha⟩ := hf.toFinset.exists_max_image q
    ⟨0,hf.mem_toFinset.mpr ⟨L.zero_mem,by norm_num⟩⟩
  obtain ⟨hw,hq⟩ := hf.mem_toFinset.mp hw
  let s := 1-q w/8
  refine ⟨s,by unfold s; linarith,?_,w,hw,by unfold s; ring⟩
  intro x hx
  unfold Switch.δ s
  rcases le_or_gt (q x) 8 with hs|hs
  · have hi := ha x (hf.mem_toFinset.mpr ⟨hx,hs⟩)
    left; linarith
  right
  obtain ⟨u,hu,he,ht⟩ := parity_representative hc hx
  have hh : q u ≤ 8 := by linarith
  have hi := ha u (hf.mem_toFinset.mpr ⟨hu,hh⟩)
  have hn : x ≠ u := by rintro rfl; linarith
  have ho : x ≠ -u := by intro h; rw [h,q_neg] at hs; linarith
  linarith only [parity_bound hm hu he hn ho,hi]

theorem narrow {u : ℝ} (hg : Switch.Gap L s) (h : u ≤ s) : Switch.Gap L u := by
  intro x hx
  rcases hg x hx with ha|ha
  · exact Or.inl (by linarith only [ha,h])
  exact Or.inr (h.trans ha)

/-- The bounds used by the geometric reduction, before evaluating the radial certificates. -/
structure DensityData (L : Submodule ℤ Space) (ρ : ℝ) : Prop where
  lower : 85/100 < ρ
  upper : ρ ≤ 1010000/1000000
  at20 : Switch.Gap L (20/1000) → ρ ≤ 957061/1000000
  at30 : Switch.Gap L (30/1000) → ρ ≤ 936536/1000000
  at40 : Switch.Gap L (40/1000) → ρ ≤ 916775/1000000
  at50 : Switch.Gap L (50/1000) → ρ ≤ 897740/1000000
  at60 : Switch.Gap L (60/1000) → ρ ≤ 879394/1000000
  at70 : Switch.Gap L (70/1000) → ρ ≤ 861705/1000000
  at80 : Switch.Gap L (80/1000) → ρ ≤ 844640/1000000

theorem DensityData.frame [DiscreteTopology L] (h : DensityData L ρ)
    (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2) :
    ∃ s : ℝ, 0 ≤ s ∧ s < 1/100 ∧ Switch.Gap L (8*s) ∧ Nonempty (Decomposition L s) := by
  obtain ⟨s,hs,hg,w,hw,hq⟩ := shell_gap hm hc
  have hu : s < 1/100 := by
    by_contra! ha
    linarith only [h.lower,h.at80 (narrow hg (by linarith only [ha]))]
  exact ⟨s,hs,hu,hg,frame_lemma hm hc hw hq hs hu.le⟩

end
end Leech24.Extraction
