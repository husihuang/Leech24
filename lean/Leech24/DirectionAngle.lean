import Leech24.EightDirections
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The spherical covering angle of the normalized norm-eight shell
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Frame.Shell Real

def CoversDirections (α : ℝ) : Prop :=
  ∀ v : Space, q v = 1 → ∃ u ∈ Standard.Λ, q u = 8 ∧
    arccos ⟪v,(√8)⁻¹ • u⟫ ≤ α

theorem quadrant : arccos ((√8)⁻¹ * 2) = π/4 := by
  have hs : √8 = 2*√2 := by
    have he : (2*√2)^2 = 8 := by rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
    rw [← he,sqrt_sq (by positivity)]
  have ht : (√8)⁻¹ * 2 = cos (π/4) := by
    rw [hs,cos_pi_div_four]
    field_simp
    nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [ht,arccos_cos (by positivity) (by linarith only [pi_pos])]

theorem covering_angle : IsLeast {α | CoversDirections α} (π/4) := by
  constructor
  · intro v hv
    obtain ⟨u,hu,hq,hh⟩ := directions hv
    refine ⟨u,hu,hq,?_⟩
    rw [real_inner_smul_right,← quadrant]
    exact arccos_le_arccos (mul_le_mul_of_nonneg_left hh (by positivity))
  intro α ha
  let v := (1/2:ℝ) • rootVec
  have hv : q v = 1 := by unfold v; rw [q_smul,standard_root.2];norm_num
  have he : (2:ℝ) • v ∈ shell4 := by
    rw [show v = (1/2:ℝ) • rootVec from rfl,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul]
    exact mem_sphere.mpr standard_root
  obtain ⟨u,hu,hq,hh⟩ := ha v hv
  rw [real_inner_smul_right] at hh
  rw [← quadrant]
  exact (arccos_le_arccos (mul_le_mul_of_nonneg_left ((directions_eq hv).mpr he u hu hq)
    (by positivity : 0 ≤ (√8)⁻¹))).trans hh

end
end Leech24.Rigidity
