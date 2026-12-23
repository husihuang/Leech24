import Leech24.TrimmedWeight
import Leech24.NearUpper
import Leech24.EquationG4

/-!
# Density and a uniform allowance for the angular perturbation
-/
namespace Leech24.Lifted
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open MeasureTheory Frame Angle Radial Real Extraction
variable {L : Submodule ℤ Space} {s z : ℝ}

variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem log_allowance : 12*τ*log fac ≤ 0.000729 := by
  have hh := log_le_sub_one_of_pos fac_pos
  unfold fac τ at *
  linarith

theorem thin_angle (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001) :
    ZLattice.covolume L * (1 - τ*log (1.282678 / ZLattice.covolume L) - 0.000729) ≤
      1.001 * (mass L + 0.000004) := by
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left log_allowance _)
    (ZLattice.covolume_pos L volume).le)
  exact (Tiling.Near.equation_G4 hm hc).le.trans
    (mul_le_mul_of_nonneg_left (edge_compare hm) (by norm_num))

theorem floor {D B : ℝ} (hd : 0 < D)
    (ha : D*(1 - τ*log (1.282678/D) - 0.000729) ≤ 1.001 * (B + 0.000004))
    (hf : B ≤ 2.385693 - 2.006623/D) : 0.85 < D⁻¹ := by
  have hu : D < 20/17 := by
    unfold τ at ha
    have hr := reciprocal_tangent hd
    norm_num at hr
    by_contra! he
    linarith only [he,hf,ha,hr,angle_tangent hd]
  rw [← one_div,lt_div_iff₀ hd]; linarith

theorem density (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001) :
    0.85 < rho L ∧ rho L < 1.005699 := by
  refine ⟨floor (ZLattice.covolume_pos L volume) (thin_angle hm hc) ?_,near_upper hm hc⟩
  simpa only [rho,div_eq_inv_mul] using (trim_total L).trans (near_upper_edge hm hc)

theorem allowance {r B : ℝ} (hl : 0.85 < r) (hu : r < 1.005699)
    (ha : (1-τ*log (1.282678*r)-0.000729)/r ≤ 1.001 * (B+0.000004)) :
    (1-τ*log (1.282678*r))/r - 0.002*r ≤ B := by
  have hr : 0 < r := by linarith
  have hh := one_sub_inv_le_log_of_pos (show 0 < 1.282678*r by positivity)
  have hx : (1.282678*r)⁻¹ ≤ 0.93 := by
    rw [← one_div,div_le_iff₀ (by positivity)]
    linarith
  have hw : 1-τ*log (1.282678*r) ≤ 0.7 := by unfold τ; linarith only [hh,hx]
  rw [div_le_iff₀ hr] at ha
  rw [sub_le_iff_le_add,div_le_iff₀ hr]
  linarith only [ha,hw,hu,pow_le_pow_left₀ (by norm_num) hl.le 2]

theorem mass_lower (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2.000001) :
    (1-τ*log (1.282678*rho L))/rho L - 0.002*rho L ≤ mass L := by
  obtain ⟨ha,hb⟩ := density hm hc
  apply allowance ha hb
  have hh := thin_angle hm hc
  rw [div_eq_mul_inv,← rho,← inv_inv (ZLattice.covolume L volume),← rho,
    inv_mul_eq_div] at hh
  exact hh

end
end Leech24.Lifted
