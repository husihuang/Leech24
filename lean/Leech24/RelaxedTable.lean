import Leech24.ThinDensity

/-!
# Table 1 for the relaxed radius and the strict upper bound on the gap
-/
namespace Leech24.Relaxed
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Radial Extraction Cert
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]

theorem table1_20 (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L (20/1000)) : rho L < 957061/1000000 := by
  have hv : Switch.Gap L Density2.plan.gap := by
    rw [Density2.gap_value]
    norm_num at hg ⊢
    exact hg
  have h := Density2.row.thin_density hm hc hv (by rw [Density2.gap_value]; norm_num)
  norm_num [Density2.bound] at h ⊢
  exact h

theorem table1_30 (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L (30/1000)) : rho L < 936536/1000000 := by
  have hv : Switch.Gap L Density3.plan.gap := by
    rw [Density3.gap_value]
    norm_num at hg ⊢
    exact hg
  have h := Density3.row.thin_density hm hc hv (by rw [Density3.gap_value]; norm_num)
  norm_num [Density3.bound] at h ⊢
  exact h

theorem table1_40 (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L (40/1000)) : rho L < 916775/1000000 := by
  have hv : Switch.Gap L Density4.plan.gap := by
    rw [Density4.gap_value]
    norm_num at hg ⊢
    exact hg
  have h := Density4.row.thin_density hm hc hv (by rw [Density4.gap_value]; norm_num)
  norm_num [Density4.bound] at h ⊢
  exact h

theorem table1_50 (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L (50/1000)) : rho L < 897740/1000000 := by
  have hv : Switch.Gap L Density5.plan.gap := by
    rw [Density5.gap_value]
    norm_num at hg ⊢
    exact hg
  have h := Density5.row.thin_density hm hc hv (by rw [Density5.gap_value]; norm_num)
  norm_num [Density5.bound] at h ⊢
  exact h

theorem table1_60 (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L (60/1000)) : rho L < 879394/1000000 := by
  have hv : Switch.Gap L Density6.plan.gap := by
    rw [Density6.gap_value]
    norm_num at hg ⊢
    exact hg
  have h := Density6.row.thin_density hm hc hv (by rw [Density6.gap_value]; norm_num)
  norm_num [Density6.bound] at h ⊢
  exact h

theorem table1_70 (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L (70/1000)) : rho L < 861705/1000000 := by
  have hv : Switch.Gap L Density7.plan.gap := by
    rw [Density7.gap_value]
    norm_num at hg ⊢
    exact hg
  have h := Density7.row.thin_density hm hc hv (by rw [Density7.gap_value]; norm_num)
  norm_num [Density7.bound] at h ⊢
  exact h

theorem table1_80 (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001)
    (hg : Switch.Gap L (80/1000)) : rho L < 844640/1000000 := by
  have hv : Switch.Gap L Density8.plan.gap := by
    rw [Density8.gap_value]
    norm_num at hg ⊢
    exact hg
  have h := Density8.row.thin_density hm hc hv (by rw [Density8.gap_value]; norm_num)
  norm_num [Density8.bound] at h ⊢
  exact h

theorem table1 (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001) : DensityData L (rho L) := by
  obtain ⟨hl,hu⟩ := Lifted.density hm hc
  refine ⟨by linarith only [hl],?_,fun h => (table1_20 hm hc h).le,
    fun h => (table1_30 hm hc h).le,
    fun h => (table1_40 hm hc h).le,
    fun h => (table1_50 hm hc h).le,
    fun h => (table1_60 hm hc h).le,
    fun h => (table1_70 hm hc h).le,
    fun h => (table1_80 hm hc h).le⟩
  linarith only [hu]

end
end Leech24.Relaxed
