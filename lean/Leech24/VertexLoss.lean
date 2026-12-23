import Leech24.VertexWeights

/-!
# Controlling the two mixed contributions after taking means
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Diagram
open Vertex
variable (P : Diagram)

theorem unweighted_row (i : Node) :
    -0.351 * P.h i ^ 2 ≤ (Λ-13/25)*P.S i ^ 2 - C*(P.S i*P.h i) := by
  unfold Λ C
  linarith [sq_nonneg ((279/425)*P.S i - (12/25)*P.h i),sq_nonneg (P.h i)]

theorem weighted_row (i : Node) :
    -(K*C^2) * P.h i ^ 2 ≤
      (Λ-13/25)*(P.weight i * P.S i ^ 2) - C*(P.S i*P.h i) := by
  by_cases h : 0 ≤ P.h i
  · have hs := mul_le_mul_of_nonneg_right (P.S_upper i) h
    have hw := mul_nonneg (P.weight_pos i).le (sq_nonneg (P.S i))
    unfold C K at hs
    unfold Λ C K
    linarith
  · have hw : 1-θ ≤ P.weight i := by
      unfold weight θ centered
      linarith [P.D_le]
    have ht := mul_le_mul_of_nonneg_right hw (sq_nonneg (P.S i))
    unfold θ at ht
    unfold Λ C K
    linarith [sq_nonneg (P.S i - P.h i),sq_nonneg (P.S i),sq_nonneg (P.h i)]

theorem plain_loss {μ : ℝ} (hμ : Good μ) :
    -0.0131*P.H₂ ≤ ξ μ * av (fun i => (Λ-13/25)*P.S i^2 - C*P.RY i) := by
  have h := av_mono P.unweighted_row
  rw [av_mul,av_sub,av_mul,av_mul] at h
  rw [av_sub,av_mul,av_mul,P.av_RY]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (ξ_pos hμ).le)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ P.H₂_nonneg
  unfold ξ
  linarith [hμ.1]

theorem weighted_loss {μ : ℝ} (hμ : Good μ) :
    -0.0401*P.H₂ ≤ ξ μ * ((Λ-13/25)*av (fun i => P.weight i * P.S i^2) -
      C*av (fun i => P.weight i * P.RY i)) := by
  have h := av_mono P.weighted_row
  rw [av_mul,av_sub,av_mul,av_mul] at h
  have h₁ : -(K*C^2 + 1.69*θ*C)*P.H₂ ≤
      (Λ-13/25)*av (fun i => P.weight i * P.S i^2) -
      C*av (fun i => P.weight i * P.RY i) := by
    change -(K*C^2)*P.H₂ ≤ _ at h
    have hr := P.weight_RY
    unfold C θ at *
    linarith only [hr,h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (ξ_pos hμ).le)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ P.H₂_nonneg
  unfold ξ K θ C
  linarith [hμ.1]

theorem linear_exact (μ : ℝ) :
    C*(1-μ+ξ μ) - (25/2)*C*ξ μ = 0.48 := by
  unfold C ξ
  ring

theorem variance_gain {μ : ℝ} (hμ : Good μ) :
    0.1401*(P.H₂-P.D^2) ≤ (θ*C*(1-μ+ξ μ) - 0.82*θ^2)*(P.H₂-P.D^2) := by
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr P.D_sq)
  unfold θ C ξ
  linarith [hμ.2]

end Diagram

end
end Leech24.Angle
