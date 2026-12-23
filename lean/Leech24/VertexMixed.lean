import Leech24.VertexArrays

/-!
# The mixed terms at one fixed vertex

Both restrictions j ≠ i and k ≠ i are kept on the b-terms. For the
quadratic term only, the vanishing diagonal of Y allows a full sum.
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Diagram
open Vertex
variable (P : Diagram)

def crossB (i : Node) :=
  ∑ j ∈ others i, ∑ k ∈ others i, P.B j k * (1-P.Y i j) * (1-P.Y i k)

theorem omitted_B (i : Node) :
    ∑ j ∈ others i, ∑ k ∈ others i, P.B j k = -25*C*P.D - 2*C*P.h i := by
  simp_rw [sum_others,P.sum_B,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [show ∑ j, P.B j i = C * P.h i by
    rw [← P.sum_B]; exact Finset.sum_congr rfl fun j _ => P.B_symm _ _]
  rw [P.B_diag]
  unfold D av
  ring

theorem mixed_B (i : Node) :
    ∑ j ∈ others i, ∑ k ∈ others i, P.Y i j * P.B j k =
      C*P.RY i - P.BY i := by
  simp_rw [← Finset.mul_sum, sum_others,P.sum_B,P.Y_diag,zero_mul,sub_zero]
  rw [RY,BY,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [P.B_symm j i]
  ring

theorem mixed_B' (i : Node) :
    ∑ j ∈ others i, ∑ k ∈ others i, P.Y i k * P.B j k =
      C*P.RY i - P.BY i := by
  rw [Finset.sum_comm,← P.mixed_B i]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [P.B_symm k j]

theorem form_B (y : Nodes) :
    form P.B y y = C * form P.x y y - 1/25 * ((∑ i, y i)^2 - sqSum y) := by
  have he : ∀ j k, y j*y k*P.B j k =
      C*(y j*y k*P.x j k) - 1/25 * (y j*y k - if k = j then y j^2 else 0) := by
    intro j k
    by_cases h : j = k
    · subst k; simp [sq,P.diag]
    · rw [P.B_off h,if_neg (Ne.symm h),β,shift,C]
      ring
  have hs : ∑ j, ∑ k, y j*y k = (∑ j, y j)^2 := by
    rw [sq,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  unfold form
  simp_rw [he,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,sqSum]
  rw [← hs]

theorem quadratic_B (i : Node) :
    ∑ j ∈ others i, ∑ k ∈ others i, P.Y i j * P.Y i k * P.B j k =
      C * form P.x (P.Y i) (P.Y i) - 1/25*(P.S i^2 - sqSum (P.Y i)) := by
  rw [S,← P.form_B,form]
  simp only [sum_others,P.Y_diag,mul_zero,zero_mul,Finset.sum_const_zero,sub_zero]

theorem crossB_eq (i : Node) :
    P.crossB i = (-25*C*P.D - 2*C*P.h i) - 2*(C*P.RY i - P.BY i)
      + (C * form P.x (P.Y i) (P.Y i) - 1/25*(P.S i^2 - sqSum (P.Y i))) := by
  have he j k : P.B j k * (1-P.Y i j) * (1-P.Y i k) =
      P.B j k - P.Y i j * P.B j k - P.Y i k * P.B j k +
        P.Y i j * P.Y i k * P.B j k := by ring
  unfold crossB
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    P.omitted_B,P.mixed_B,P.mixed_B',P.quadratic_B]
  ring

end Diagram

end
end Leech24.Angle
