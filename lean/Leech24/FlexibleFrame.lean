import Leech24.FlexibleBundle

/-!
# Extraction at the relaxed covering radius without a gap assumption
-/
namespace Leech24.Extraction.Flexible
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}
variable {L : Submodule ℤ Space} {ρ : ℝ}

theorem low_gap [DiscreteTopology L] (hm : MinSq (L : Set Space) 4)
    (hn : ¬∃ w ∈ L, Relaxed.High L w) :
    ∃ s : ℝ, 1/100000 ≤ s ∧ Switch.Gap L (8*s) ∧ ∃ w ∈ L, q w = 8*(1-s) := by
  have low (v : Space) (hv : v ∈ L) : ∃ u ∈ L, SameClass L v u ∧ q u < 7.99992 := by
    by_contra! he
    exact hn ⟨v,hv,fun u hu => he u hu.1 hu.2⟩
  have hf := Voronoi.short_finite L
  obtain ⟨w,hw,ha⟩ := hf.toFinset.exists_max_image q
    ⟨0,hf.mem_toFinset.mpr ⟨L.zero_mem,by norm_num⟩⟩
  obtain ⟨hw,hq⟩ := hf.mem_toFinset.mp hw
  have hw' : q w < 7.99992 := by
    obtain ⟨u,hu,he,ht⟩ := low w hw
    rcases short_unique hm hw he.symm (by linarith only [ht]) hq with h|h
    · rwa [h] at ht
    rwa [h,q_neg] at ht
  let s := 1-q w/8
  refine ⟨s,by unfold s; linarith only [hw'],?_,w,hw,by unfold s; ring⟩
  intro x hx
  unfold Switch.δ s
  rcases le_or_gt (q x) 8 with hs|hs
  · have hi := ha x (hf.mem_toFinset.mpr ⟨hx,hs⟩)
    left; linarith only [hi]
  right
  obtain ⟨u,hu,he,ht⟩ := low x hx
  have hh : q u ≤ 8 := by linarith only [ht]
  have hi := ha u (hf.mem_toFinset.mpr ⟨hu,hh⟩)
  have hx' : x ≠ u := by rintro rfl; linarith
  have ho : x ≠ -u := by intro h; rw [h,q_neg] at hs; linarith
  linarith only [parity_bound hm hu he hx' ho,hi]

theorem frame [DiscreteTopology L] (h : DensityData L ρ)
    (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001) :
    ∃ s : ℝ, Switch.Gap L (8*s) ∧ Nonempty (Bundle L s) := by
  by_cases hn : ∃ w ∈ L, Relaxed.High L w
  · obtain ⟨w,hw,hi⟩ := hn
    obtain ⟨f,t,a,hf⟩ := high_columns hm hc hw hi
    refine ⟨0,?_,⟨f,t,a.bounds,a.bounds.exact_grid hf hm⟩⟩
    intro x _
    rw [mul_zero,neg_zero]; exact le_total _ _
  obtain ⟨s,hs,hg,w,hw,hq⟩ := low_gap hm hn
  have hu : s < 1/100 := by
    by_contra! ha
    linarith only [h.lower,h.at80 (narrow hg (by linarith only [ha]))]
  obtain ⟨f,t,a,hf⟩ := prepare hm hc hw hq hs hu.le
  exact ⟨s,hg,⟨f,t,a.bounds,a.bounds.exact_grid hf hm⟩⟩

end
end Leech24.Extraction.Flexible
