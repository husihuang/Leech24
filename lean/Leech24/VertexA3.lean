import Leech24.VertexGram

/-!
# The vertex inequality (A3) from second moments and a positive ratio
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Diagram
open Vertex
variable (P : Diagram)

open Real MeasureTheory
def vProd (i : Node) := ∏ j ∈ others i, P.vScale i j

theorem vProd_pos (i : Node) : 0 < P.vProd i :=
  Finset.prod_pos fun _ hj => P.vScale_pos (Ne.symm (mem_others.mp hj))

theorem vProd_log (i : Node) : log (P.vProd i) =
    ∑ j ∈ others i, -log (1+z (P.x i j)) := by
  rw [vProd,log_prod _ _ (fun _ hj => (P.vScale_pos (Ne.symm (mem_others.mp hj))).ne')]
  exact Finset.sum_congr rfl fun j hj => by rw [P.vScale_eq (Ne.symm (mem_others.mp hj)),log_inv]

theorem vertexRaw_eq (μ : ℝ) (i : Node) :
    P.vertexRaw μ i = log (P.vProd i) +
      12 * (1-second (others i) (μ/24) (ξ μ/24) (P.vGram i)) := by
  have he j (hj : j ∈ others i) : first μ (P.x i j) =
      -log (1+z (P.x i j)) + (1-(1-μ)*Λ)*P.Y i j + μ*(Λ-1)*P.Y i j^2 := by
    rw [P.Y_off (Ne.symm (mem_others.mp hj)),first]
  rw [vertexRaw,Finset.sum_congr rfl he,Finset.sum_add_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← P.vProd_log,
    second,P.vGram_diag,P.vGram_sum]
  simp only [sum_others,P.Y_diag,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,sub_zero,S,sqSum]
  unfold ξ
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

theorem vertex_A3 {μ : ℝ} {i : Node} (M : Moments ν (others i) (μ/24) (ξ μ/24))
    (hz : ∀ᵐ t ∂ν, 0 < M.ratio (P.vGram i) t)
    (hi : Integrable (fun t => P.vProd i * M.ratio (P.vGram i) t ^ (-12:ℝ)) ν)
    {A : ℝ} (ha : 0 < A)
    (he : A = ∫ t, P.vProd i * M.ratio (P.vGram i) t ^ (-12:ℝ) ∂ν) :
    P.vertexRaw μ i ≤ log A := by
  have hb := tangent_integral (d := log (P.vProd i)-log A) ha one_pos
    (by norm_num : (0:ℝ) ≤ 12) hz
    (Y := fun t => P.vProd i * M.ratio (P.vGram i) t ^ (-12:ℝ))
    (by filter_upwards [hz] with t ht using mul_pos (P.vProd_pos i) (rpow_pos_of_pos ht _))
    (M.integrable _) hi (by
      filter_upwards [hz] with t ht
      rw [log_mul (P.vProd_pos i).ne' (rpow_pos_of_pos ht _).ne',log_rpow ht,log_one]
      linarith)
  rw [M.mean,← he] at hb
  rw [P.vertexRaw_eq]
  apply le_of_mul_le_mul_left _ ha
  linarith

end Diagram

end
end Leech24.Angle
