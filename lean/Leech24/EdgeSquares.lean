import Leech24.EdgeData

/-!
# The first remainder R₁ and the weighted centering term in (H5)
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


theorem ea_symm_ends (f : Edges) (hs : ∀ i j, f i j = f j i) (g : Nodes) :
    ea (fun i j => f i j * (g i + g j)) = 2 * ea (fun i j => f i j * g i) := by
  let L : Edges := fun i j => f i j * g i
  have he : (fun i j => f i j * (g i + g j)) = fun i j => L i j + L j i := by
    funext i j
    simp only [L,mul_add]
    rw [hs i j]
  rw [he,ea_add,ea_swap L,two_mul]

namespace Diagram
variable (P : Diagram)

def R₁ := a/12 * (4.9*P.H₂ - P.H₃ - P.hXh) + u₀/12 * P.H₂
def centerLoss (i j : Node) := P.U i j * (P.H i j - 2*P.δ i j)^2
def localLoss (i j : Node) := 4*P.U i j*P.δ i j^2 - 8*a*P.h i*P.δ i j^2

theorem R₁_nonneg : 0 ≤ P.R₁ := by
  have ht : 0 ≤ 4.9*P.H₂ - P.H₃ - P.hXh := by linarith [P.H₃_le,P.hXh_le]
  exact add_nonneg (mul_nonneg (by norm_num [a]) ht)
    (mul_nonneg (by norm_num [u₀,m,a]) P.H₂_nonneg)

theorem x_product : ea (fun i j => P.x i j * (P.h i * P.h j)) = P.hXh / 24 := by
  unfold ea av hXh form
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [row_off,P.diag,zero_mul,sub_zero]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem U_product : ea (fun i j => P.U i j * (P.h i * P.h j)) =
    u₀ * ((25*P.D^2-P.H₂)/24) + a*P.hXh/24 := by
  have he : (fun i j => P.U i j * (P.h i * P.h j)) =
      fun i j => u₀*(P.h i * P.h j) + a*(P.x i j * (P.h i * P.h j)) := by
    funext i j; rw [P.U_lin]; ring
  rw [he,ea_add,ea_mul,ea_mul,ea_product,P.av_h,P.x_product]
  simp only [H₂,sq]
  ring

theorem U_H_sq : ea (fun i j => P.U i j * P.H i j^2) =
    (2*m+2*a*4.9/24)*P.H₂ + 25*u₀/12*P.D^2 - P.R₁ := by
  have he : (fun i j => P.U i j * P.H i j^2) =
      fun i j => P.U i j * (P.h i^2 + P.h j^2) + 2*(P.U i j*(P.h i * P.h j)) := by
    funext i j; unfold H; ring
  rw [he,ea_add,ea_mul,ea_symm_ends P.U P.U_symm (fun i => P.h i^2),P.row_U_sq,P.U_product]
  unfold R₁
  ring

theorem centerLoss_mean : ea P.centerLoss =
    (5*m/3+2*a*4.9/24)*P.H₂ + (25*u₀/12)*P.D^2 + ea P.localLoss - P.R₁ := by
  let f : Edges := fun i j => P.δ i j ^ 2
  have hf i j : f i j = f j i := by unfold f; rw [P.δ_symm]
  have he : P.centerLoss =
      fun i j => P.U i j * P.H i j^2 - (4*m)*(P.δ i j * P.H i j)
        + 4*P.U i j*P.δ i j^2 - (4*a)*(f i j*(P.h i+P.h j)) := by
    funext i j
    unfold centerLoss f
    rw [P.U_eq]
    unfold H
    ring
  have hloc : P.localLoss = fun i j => 4*P.U i j*P.δ i j^2 - (8*a)*(f i j*P.h i) := by
    funext i j; unfold localLoss f; ring
  rw [he,hloc,ea_sub,ea_add,ea_sub,ea_mul (4*m),ea_mul (4*a),ea_symm_ends f hf P.h,
    ea_sub,ea_mul (8*a),P.U_H_sq,P.δ_H]
  ring

end Diagram

end
end Leech24.Angle
