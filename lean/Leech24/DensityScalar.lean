import Leech24.AngleGlobal

/-!
# Rational tangent comparison for the reciprocal covolume
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Real

theorem log_d0 : log (1.282678/1.17582) ≤ 0.086985 := by
  have hh := LogBounds.quad_lower (x := 1.282678/1.17582-1) (by norm_num)
  rw [add_sub_cancel] at hh
  unfold LogBounds.quadWeight at hh
  linarith

theorem angle_tangent {D : ℝ} (hd : 0 < D) :
    D*log (1.282678/D) ≤ D*0.086985+1.17582-D := by
  have hl := log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ) < 1.17582) hd)
  have hh := mul_le_mul_of_nonneg_left hl hd.le
  rw [mul_sub,mul_div_cancel₀ _ hd.ne',mul_one] at hh
  have he : log (1.282678/D) = log (1.282678/1.17582)+log (1.17582/D) := by
    rw [log_div (by norm_num) hd.ne',log_div (by norm_num) (by norm_num),
      log_div (by norm_num) hd.ne']
    ring
  rw [he]
  linarith only [hh,mul_le_mul_of_nonneg_left log_d0 hd.le]

theorem reciprocal_tangent {D : ℝ} (hd : 0 < D) :
    2.006623*(2*1.17582-D)/1.17582^2 ≤ 2.006623/D := by
  rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 1.17582^2) hd]
  nlinarith [sq_nonneg (D-1.17582)]

theorem density_floor {D B : ℝ} (hd : 0 < D)
    (ha : D*(1-τ*log (1.282678/D)) ≤ B) (hf : B ≤ 2.385693 - 2.006623/D) :
    D < 1.17582 ∧ 0.85045 < D⁻¹ := by
  have hu : D < 1.17582 := by
    unfold τ at ha
    have hr := reciprocal_tangent hd
    norm_num at hr
    by_contra! he
    linarith [angle_tangent hd]
  exact ⟨hu,by rw [← one_div,lt_div_iff₀ hd]; linarith⟩

theorem density_impossible {D B : ℝ} (hd : 0 < D)
    (ha : D*(1-τ*log (1.282678/D)) ≤ B) (hf : B ≤ 2.385693 - 2.006623/D)
    (hg : D⁻¹ ≤ 0.844640) : False :=
  (not_le.mpr (density_floor hd ha hf).2) (by linarith)

end
end Leech24.Angle
